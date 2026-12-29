#![forbid(unsafe_code)]
//! Live BugInjection Witness Suite (`bug_injection_witnesses.rs`) for `M01..M04`.
//! On clean pinned upstream crates all 4 tests PASS (`rc = 0`).
//! Under each isolated TempDir mutant patch, the corresponding test fails at runtime with
//! its canonical `WITNESS_M0*` token (using `std::panic::catch_unwind` to guard against
//! slice-index panics on mutated offset decoders).

use ssz::{BitList, Decode, DecodeError, SszDecoderBuilder};
use ssz_codecert_harness::{build_ssz_wire_bytes, canonical_chunk};
use ssz_types::VariableList;
use std::panic::AssertUnwindSafe;
use tree_hash::{merkleize_standard, MerkleHasher, TreeHash};
use typenum::{U16, U8};

#[test]
fn witness_m01_ssz_non_monotonic_or_gap_offset() {
    // Hunk 1 (gap-skipping first offset: fixed_len=12, total_len=32, offsets=[16, 20, 24])
    let gap_buf = build_ssz_wire_bytes(0, 32, &[16, 20, 24]);
    let gap_res = std::panic::catch_unwind(AssertUnwindSafe(|| {
        let mut b = SszDecoderBuilder::new(&gap_buf);
        b.register_type::<Vec<u8>>()?;
        b.register_type::<Vec<u8>>()?;
        b.register_type::<Vec<u8>>()?;
        b.build().map(|_| ())
    }));
    match gap_res {
        Ok(Err(DecodeError::OffsetSkipsVariableBytes(16))) => {}
        other => panic!(
            "WITNESS_M01_SSZ_NON_MONOTONIC_OR_GAP_OFFSET_ACCEPTED: gap first_offset=16 != fixed_len=12 produced {:?}",
            other
        ),
    }

    // Hunk 2 (non-monotonic decreasing offsets: [12, 24, 20] on Vec<Vec<u8>>)
    let dec_buf = build_ssz_wire_bytes(0, 32, &[12, 24, 20]);
    let dec_res = std::panic::catch_unwind(AssertUnwindSafe(|| {
        <Vec<Vec<u8>> as Decode>::from_ssz_bytes(&dec_buf)
    }));
    match dec_res {
        Ok(Err(DecodeError::OffsetsAreDecreasing(20))) => {}
        other => panic!(
            "WITNESS_M01_SSZ_NON_MONOTONIC_OR_GAP_OFFSET_ACCEPTED: decreasing offsets [12,24,20] produced {:?}",
            other
        ),
    }
}

#[test]
fn witness_m02_bitlist_trailing_zero_sentinel() {
    // Non-canonical trailing 0x00 byte after sentinel 0x01
    let res_trailing = std::panic::catch_unwind(AssertUnwindSafe(|| {
        BitList::<U16>::from_ssz_bytes(&[0x01, 0x00])
    }));
    match res_trailing {
        Ok(Err(_)) => {}
        other => panic!(
            "WITNESS_M02_BITLIST_TRAILING_ZERO_SENTINEL_ACCEPTED: [0x01, 0x00] produced {:?}",
            other
        ),
    }

    // Empty byte slice must also be rejected
    let res_empty = std::panic::catch_unwind(AssertUnwindSafe(|| BitList::<U16>::from_ssz_bytes(&[])));
    match res_empty {
        Ok(Err(_)) => {}
        other => panic!(
            "WITNESS_M02_BITLIST_TRAILING_ZERO_SENTINEL_ACCEPTED: empty slice produced {:?}",
            other
        ),
    }
}

#[test]
fn witness_m03_tree_hash_skip_mix_in_length() {
    // [0u64] (len 1) vs [0u64, 0u64] (len 2) share identical zero-chunk data root;
    // only mix_in_length separates their tree_hash_root!
    let list_one = VariableList::<u64, U8>::try_from(vec![0u64]).expect("len 1 <= 8");
    let list_two = VariableList::<u64, U8>::try_from(vec![0u64, 0u64]).expect("len 2 <= 8");

    let root_one = list_one.tree_hash_root();
    let root_two = list_two.tree_hash_root();

    if root_one == root_two {
        panic!(
            "WITNESS_M03_TREE_HASH_SKIP_MIX_IN_LENGTH_COLLISION: [0] and [0, 0] collided to {:?}",
            root_one
        );
    }

    // Also verify empty list [] differs from [0u64]
    let list_empty = VariableList::<u64, U8>::try_from(vec![]).expect("len 0 <= 8");
    if list_empty.tree_hash_root() == root_one {
        panic!(
            "WITNESS_M03_TREE_HASH_SKIP_MIX_IN_LENGTH_COLLISION: [] and [0] collided to {:?}",
            root_one
        );
    }
}

#[test]
fn witness_m04_gindex_depth_or_leaf_limit() {
    // Part 1: MerkleHasher::with_leaves(2) MUST reject a 3rd 32-byte chunk (MaximumLeavesExceeded)
    let overflow_res = std::panic::catch_unwind(AssertUnwindSafe(|| {
        let mut h = MerkleHasher::with_leaves(2);
        h.write(canonical_chunk(1).as_slice())?;
        h.write(canonical_chunk(2).as_slice())?;
        h.write(canonical_chunk(3).as_slice())?;
        h.finish()
    }));
    match overflow_res {
        Ok(Err(tree_hash::Error::MaximumLeavesExceeded { max_leaves: 2 })) => {}
        other => panic!(
            "WITNESS_M04_GINDEX_DEPTH_OR_LEAF_LIMIT_VIOLATED: with_leaves(2) accepted 3rd leaf or returned wrong error: {:?}",
            other
        ),
    }

    // Part 2: MerkleHasher::with_leaves(4) MUST compute the exact depth-2 Merkle root matching merkleize_standard
    let mut flat = Vec::with_capacity(4 * 32);
    for i in 0..4 {
        flat.extend_from_slice(canonical_chunk(i + 1).as_slice());
    }
    let expected = merkleize_standard(&flat);
    let mut hasher = MerkleHasher::with_leaves(4);
    hasher.write(&flat).expect("4 leaves fit in depth-2 tree");
    let actual = hasher.finish().expect("finish 4-leaf tree");
    if actual != expected {
        panic!(
            "WITNESS_M04_GINDEX_DEPTH_OR_LEAF_LIMIT_VIOLATED: depth-shifted root {:?} != canonical {:?}",
            actual, expected
        );
    }
}
