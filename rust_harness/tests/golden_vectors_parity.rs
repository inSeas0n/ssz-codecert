#![forbid(unsafe_code)]
//! Live 128/128 Differential Parity Suite (`golden_vectors_parity.rs`).
//! Drives live `ethereum_ssz` (`SszDecoderBuilder`, `Decode`, `Encode`, `BitList`),
//! `ssz_types` (`VariableList`), and `tree_hash` (`MerkleHasher`, `merkle_root`,
//! `merkleize_padded`, `mix_in_length`, `TreeHash::tree_hash_root`) on every vector.

use alloy_primitives::B256;
use ssz::{BitList, Decode, Encode, SszDecoderBuilder};
use ssz_codecert_harness::{
    build_ssz_wire_bytes, canonical_chunk, extract_live_branch, gindex_depth, golden_json_path,
    live_subtree_root, pearson_r_bool, verify_live_merkle_branch, GoldenCorpus, GoldenVector,
};
use ssz_types::VariableList;
use tree_hash::{merkle_root, merkleize_padded, mix_in_length, MerkleHasher, TreeHash};
use typenum::{U16, U32, U8};

fn eval_ssz_offsets(v: &GoldenVector) -> bool {
    let fixed_len = v.arg1;
    let total_len = v.arg2;
    match v.mode {
        // Mode 2: pure fixed-length container via SszDecoderBuilder
        2 => {
            let buf = vec![0x42u8; total_len];
            let mut builder = SszDecoderBuilder::new(&buf);
            for _ in 0..fixed_len {
                if builder.register_type::<u8>().is_err() {
                    return false;
                }
            }
            let Ok(mut dec) = builder.build() else {
                return false;
            };
            let mut sum_bytes = 0usize;
            for _ in 0..fixed_len {
                if dec.decode_next::<u8>().is_err() {
                    return false;
                }
                sum_bytes += 1;
            }
            sum_bytes == total_len
        }
        // Mode 1: variable-length list Vec<Vec<u8>> via live Decode::from_ssz_bytes
        1 => {
            let buf = build_ssz_wire_bytes(0, total_len, &v.nums);
            match <Vec<Vec<u8>> as Decode>::from_ssz_bytes(&buf) {
                Ok(decoded) => {
                    // Fail-closed round-trip canonicality check on live accept
                    if !v.expected_accept {
                        return true;
                    }
                    decoded.as_ssz_bytes() == buf
                }
                Err(_) => false,
            }
        }
        // Mode 0: mixed fixed + variable Vec<u8> container via live SszDecoderBuilder
        _ => {
            let num_vars = v.nums.len();
            let offset_bytes = num_vars * ssz::BYTES_PER_LENGTH_OFFSET;
            assert!(
                fixed_len >= offset_bytes,
                "invalid test fixture fixed_len < 4*k"
            );
            let leading_fixed = fixed_len - offset_bytes;
            let buf = build_ssz_wire_bytes(leading_fixed, total_len, &v.nums);
            let mut builder = SszDecoderBuilder::new(&buf);
            for _ in 0..leading_fixed {
                if builder.register_type::<u8>().is_err() {
                    return false;
                }
            }
            for _ in 0..num_vars {
                if builder.register_type::<Vec<u8>>().is_err() {
                    return false;
                }
            }
            let Ok(mut dec) = builder.build() else {
                return false;
            };
            let mut decoded_fixed = 0usize;
            for _ in 0..leading_fixed {
                if dec.decode_next::<u8>().is_err() {
                    return false;
                }
                decoded_fixed += 1;
            }
            let mut decoded_var_bytes = 0usize;
            for _ in 0..num_vars {
                let Ok(item) = dec.decode_next::<Vec<u8>>() else {
                    return false;
                };
                decoded_var_bytes += item.len();
            }
            if !v.expected_accept {
                return true;
            }
            decoded_fixed + offset_bytes + decoded_var_bytes == total_len
        }
    }
}

fn eval_bitlist_sentinel(v: &GoldenVector) -> bool {
    let raw: Vec<u8> = v.nums.iter().map(|&b| u8::try_from(b).expect("u8")).collect();
    let expected_bitlen = v.arg2;
    match v.arg1 {
        8 => match BitList::<U8>::from_ssz_bytes(&raw) {
            Ok(bl) => {
                if !v.expected_accept {
                    return true;
                }
                bl.len() == expected_bitlen && bl.as_ssz_bytes() == raw
            }
            Err(_) => false,
        },
        16 => match BitList::<U16>::from_ssz_bytes(&raw) {
            Ok(bl) => {
                if !v.expected_accept {
                    return true;
                }
                bl.len() == expected_bitlen && bl.as_ssz_bytes() == raw
            }
            Err(_) => false,
        },
        32 => match BitList::<U32>::from_ssz_bytes(&raw) {
            Ok(bl) => {
                if !v.expected_accept {
                    return true;
                }
                bl.len() == expected_bitlen && bl.as_ssz_bytes() == raw
            }
            Err(_) => false,
        },
        other => panic!("Unsupported BitList maxBits={other}"),
    }
}

fn eval_merkleize_mixin(v: &GoldenVector) -> bool {
    match v.mode {
        // Mode 0: VariableList<B256, U8> limit & live mix_in_length parity
        0 => {
            let chunks: Vec<B256> = (0..v.arg1).map(canonical_chunk).collect();
            match VariableList::<B256, U8>::try_from(chunks.clone()) {
                Ok(vl) => {
                    if !v.expected_accept {
                        return true;
                    }
                    let flat: Vec<u8> = chunks
                        .iter()
                        .flat_map(|c| c.as_slice().iter().copied())
                        .collect();
                    let expected_root = mix_in_length(&merkle_root(&flat, 8), v.arg1);
                    vl.tree_hash_root() == expected_root
                }
                Err(_) => false,
            }
        }
        // Mode 1: MerkleHasher::with_leaves(limit) leaf-limit enforcement & padded parity
        1 => {
            let chunks = v.arg1;
            let limit = v.arg2;
            let mut hasher = MerkleHasher::with_leaves(limit);
            let mut flat = Vec::with_capacity(chunks * 32);
            for i in 0..chunks {
                let leaf = canonical_chunk(i + 1);
                flat.extend_from_slice(leaf.as_slice());
                if hasher.write(leaf.as_slice()).is_err() {
                    return false;
                }
            }
            match hasher.finish() {
                Ok(root) => {
                    if !v.expected_accept {
                        return true;
                    }
                    root == merkleize_padded(&flat, limit) && root == merkle_root(&flat, limit)
                }
                Err(_) => false,
            }
        }
        // Mode 2: mix_in_length zero-list anti-collision on live VariableList<u64, U16>
        2 => {
            let a = VariableList::<u64, U16>::try_from(vec![0u64; v.arg1]).expect("<= 16");
            let b = VariableList::<u64, U16>::try_from(vec![0u64; v.arg2]).expect("<= 16");
            a.tree_hash_root() != b.tree_hash_root()
        }
        other => panic!("Unsupported merkleize mode={other}"),
    }
}

fn eval_gindex_branch(v: &GoldenVector) -> bool {
    let g = v.arg1;
    let branch_depth = v.arg2;
    let tamper = v.arg3;

    let tree_depth = gindex_depth(g).unwrap_or(branch_depth);
    let base = 1usize << tree_depth;
    let leaf_offset = g.saturating_sub(base);
    let expected_root = live_subtree_root(tree_depth, 0);
    let real_leaf = canonical_chunk(leaf_offset);
    let mut branch = extract_live_branch(branch_depth, leaf_offset);

    match tamper {
        2 => {
            if let Some(first) = branch.first_mut() {
                first.1 = !first.1;
            }
        }
        3 => {
            if let Some(first) = branch.first_mut() {
                first.0 = canonical_chunk(999);
            }
        }
        _ => {}
    }
    let leaf = if tamper == 1 {
        canonical_chunk(888)
    } else {
        real_leaf
    };
    verify_live_merkle_branch(leaf, g, &branch, expected_root)
}

#[test]
fn golden_vectors_128_live_parity() {
    let path = golden_json_path();
    let raw = std::fs::read_to_string(&path).expect("read golden_vectors.json");
    let corpus: GoldenCorpus = serde_json::from_str(&raw).expect("parse golden_vectors.json");

    assert_eq!(corpus.schema_version, "ssz-golden-vectors-v1");
    assert_eq!(corpus.total_vectors, 128);
    assert_eq!(corpus.accept_vectors, 64);
    assert_eq!(corpus.reject_vectors, 64);
    assert_eq!(corpus.vectors.len(), 128);

    let mut lean_outcomes = Vec::with_capacity(corpus.vectors.len());
    let mut rust_outcomes = Vec::with_capacity(corpus.vectors.len());
    let mut mismatch_details = Vec::new();

    for v in &corpus.vectors {
        if v.lean_accept != v.expected_accept {
            mismatch_details.push(format!(
                "{} lean={} expected={}",
                v.id, v.lean_accept, v.expected_accept
            ));
        }
        let rust_ok = match v.domain.as_str() {
            "ssz_offsets" => eval_ssz_offsets(v),
            "bitlist_sentinel" => eval_bitlist_sentinel(v),
            "merkleize_mixin" => eval_merkleize_mixin(v),
            "gindex_branch" => eval_gindex_branch(v),
            other => panic!("Unknown domain: {other}"),
        };
        lean_outcomes.push(v.lean_accept);
        rust_outcomes.push(rust_ok);
        if rust_ok != v.lean_accept {
            mismatch_details.push(format!(
                "{} domain={} lean={} expected={} rust={}",
                v.id, v.domain, v.lean_accept, v.expected_accept, rust_ok
            ));
        }
    }

    let checked = corpus.vectors.len();
    let agreed = lean_outcomes
        .iter()
        .zip(rust_outcomes.iter())
        .filter(|(a, b)| a == b)
        .count();
    let rate = agreed as f64 / checked as f64;
    let pearson = pearson_r_bool(&lean_outcomes, &rust_outcomes);

    println!(
        "PARITY_SUMMARY checked_vectors={} agreed={} agreement_rate={:.6} pearson_r={:.6} mismatches={}",
        checked,
        agreed,
        rate,
        pearson,
        mismatch_details.len()
    );

    if !mismatch_details.is_empty() {
        panic!(
            "FAIL_PARITY_MISMATCH count={} details=[{}]",
            mismatch_details.len(),
            mismatch_details.join("; ")
        );
    }
}
