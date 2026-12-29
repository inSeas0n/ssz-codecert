#![forbid(unsafe_code)]
//! Live `#![forbid(unsafe_code)]` Rust Differential Parity & BugInjection Witness Support
//! for `SszMerkleCodeCert`, linked directly against read-only `third_party/{ethereum_ssz,tree_hash,ssz_types}`.

use alloy_primitives::B256;
use ethereum_hashing::hash32_concat;
use serde::Deserialize;
use std::path::PathBuf;
use tree_hash::Hash256;

#[derive(Debug, Deserialize)]
pub struct GoldenCorpus {
    pub schema_version: String,
    pub project: String,
    pub total_vectors: usize,
    pub accept_vectors: usize,
    pub reject_vectors: usize,
    pub vectors: Vec<GoldenVector>,
}

#[derive(Debug, Deserialize)]
pub struct GoldenVector {
    pub id: String,
    pub domain: String,
    pub mode: usize,
    pub arg1: usize,
    pub arg2: usize,
    pub arg3: usize,
    pub nums: Vec<usize>,
    pub expected_accept: bool,
    pub lean_accept: bool,
    pub note: String,
}

pub fn golden_json_path() -> PathBuf {
    if let Ok(override_path) = std::env::var("SSZ_CODECERT_GOLDEN_JSON") {
        if !override_path.is_empty() {
            return PathBuf::from(override_path);
        }
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("artifacts")
        .join("golden_vectors.json")
}

/// Deterministic 32-byte canonical chunk leaf matching Lean `MerkleNode.chunk tag`.
pub fn canonical_chunk(tag: usize) -> Hash256 {
    let mut b = [0u8; 32];
    b[0..8].copy_from_slice(&(tag as u64).to_le_bytes());
    B256::from(b)
}

/// Exact `floor(log2(g))` for `g >= 1`, `None` for `g == 0`.
pub fn gindex_depth(g: usize) -> Option<usize> {
    if g == 0 {
        None
    } else {
        Some((usize::BITS - 1 - g.leading_zeros()) as usize)
    }
}

/// Compute the subtree root for `2^height` canonical leaves starting at `offset`
/// using live `tree_hash::merkle_root`.
pub fn live_subtree_root(height: usize, offset: usize) -> Hash256 {
    let count = 1usize << height;
    let mut buf = Vec::with_capacity(count * 32);
    for i in 0..count {
        buf.extend_from_slice(canonical_chunk(offset + i).as_slice());
    }
    tree_hash::merkle_root(&buf, count)
}

/// Extract a canonical bottom-up Merkle sibling branch of length `branch_depth`
/// for leaf position `leaf_pos` using live `tree_hash::merkle_root` subtrees.
pub fn extract_live_branch(branch_depth: usize, leaf_pos: usize) -> Vec<(Hash256, bool)> {
    let mut branch = Vec::with_capacity(branch_depth);
    let mut node_idx = leaf_pos;
    for sub_h in 0..branch_depth {
        let is_right = (node_idx % 2) == 1;
        let sib_node_idx = if is_right { node_idx - 1 } else { node_idx + 1 };
        let sib_offset = sib_node_idx * (1usize << sub_h);
        let sib_root = live_subtree_root(sub_h, sib_offset);
        branch.push((sib_root, is_right));
        node_idx /= 2;
    }
    branch
}

/// Canonical Ethereum Consensus SSZ generalized-index Merkle branch verifier using
/// `ethereum_hashing::hash32_concat` (identical SHA-256 primitive used by `tree_hash`).
pub fn verify_live_merkle_branch(
    leaf: Hash256,
    gindex: usize,
    branch: &[(Hash256, bool)],
    expected_root: Hash256,
) -> bool {
    let Some(depth) = gindex_depth(gindex) else {
        return false;
    };
    if branch.len() != depth {
        return false;
    }
    let mut cur = leaf;
    let mut g = gindex;
    for &(sib, is_right) in branch {
        let expected_is_right = (g % 2) == 1;
        if is_right != expected_is_right {
            return false;
        }
        let parent = if is_right {
            hash32_concat(sib.as_slice(), cur.as_slice())
        } else {
            hash32_concat(cur.as_slice(), sib.as_slice())
        };
        cur = Hash256::from(parent);
        g /= 2;
    }
    g == 1 && cur == expected_root
}

/// Build an SSZ container byte buffer of exact length `total_len` with `fixed_prefix` leading
/// zero bytes followed by little-endian 4-byte offsets from `offsets`, and deterministic
/// non-zero payload bytes in the tail.
pub fn build_ssz_wire_bytes(fixed_prefix: usize, total_len: usize, offsets: &[usize]) -> Vec<u8> {
    let mut buf = vec![0xABu8; total_len];
    for b in buf.iter_mut().take(fixed_prefix.min(total_len)) {
        *b = 0;
    }
    for (idx, &off) in offsets.iter().enumerate() {
        let pos = fixed_prefix + idx * ssz::BYTES_PER_LENGTH_OFFSET;
        let le = (off as u32).to_le_bytes();
        for (j, &byte) in le.iter().enumerate() {
            if pos + j < total_len {
                buf[pos + j] = byte;
            }
        }
    }
    buf
}

/// Pearson correlation coefficient over binary accept/reject outcome vectors.
pub fn pearson_r_bool(xs: &[bool], ys: &[bool]) -> f64 {
    assert_eq!(xs.len(), ys.len());
    let n = xs.len() as f64;
    let mx = xs.iter().filter(|&&b| b).count() as f64 / n;
    let my = ys.iter().filter(|&&b| b).count() as f64 / n;
    let mut num = 0.0;
    let mut dx2 = 0.0;
    let mut dy2 = 0.0;
    for (&a, &b) in xs.iter().zip(ys.iter()) {
        let da = (if a { 1.0 } else { 0.0 }) - mx;
        let db = (if b { 1.0 } else { 0.0 }) - my;
        num += da * db;
        dx2 += da * da;
        dy2 += db * db;
    }
    if dx2 == 0.0 || dy2 == 0.0 {
        return 0.0;
    }
    num / (dx2 * dy2).sqrt()
}
