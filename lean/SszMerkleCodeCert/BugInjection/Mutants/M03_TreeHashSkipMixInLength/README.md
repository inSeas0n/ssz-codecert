# M03: `VariableList::tree_hash_root` Missing `mix_in_length` Collision Mutant

- **Law**: `W92I-11` (`MerkleizePow2AndMixInLenSpec`)
- **Upstream Surface**: `sigp/ssz_types` — `src/variable_list.rs` (`impl TreeHash for VariableList<T, N>`)
- **Unified Diff**: `mutants/m03_tree_hash_skip_mix_in_length.diff`
- **Failure Mode**: Omits `tree_hash::mix_in_length(&root, self.len())`, returning raw `vec_tree_hash_root` so `[0]` (len 1) and `[0, 0]` (len 2) hash to an identical `tree_hash_root` (second-preimage collision!).
- **Canonical Witness Token**: `WITNESS_M03_TREE_HASH_SKIP_MIX_IN_LENGTH_COLLISION`
