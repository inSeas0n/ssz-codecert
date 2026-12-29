# M04: `MerkleHasher::with_leaves` Generalized-Index Depth Shift & Leaf-Limit Overflow Mutant

- **Law**: `W92I-12` (`GeneralizedIndexBranchSoundSpec` & `MerkleizePow2AndMixInLenSpec`)
- **Upstream Surface**: `sigp/tree_hash` — `tree_hash/src/merkle_hasher.rs` (`MerkleHasher::with_leaves`)
- **Unified Diff**: `mutants/m04_gindex_allow_zero_or_wrong_depth.diff`
- **Failure Mode**: Shifts tree layer depth by `+ 1` (`+ 2` instead of `+ 1`), shifting every generalized-index leaf down by one level (producing wrong Merkle roots) and doubling the leaf capacity so `MerkleHasher::with_leaves(2)` silently accepts 3 chunks instead of returning `Error::MaximumLeavesExceeded`.
- **Canonical Witness Token**: `WITNESS_M04_GINDEX_DEPTH_OR_LEAF_LIMIT_VIOLATED`
