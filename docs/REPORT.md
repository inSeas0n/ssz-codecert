# SszMerkleCodeCert v1.0.0 — Formal Verification & Live Safe-Rust Parity Report

## 1. Executive Summary

`SszMerkleCodeCert` formally verifies four consensus-critical Ethereum SimpleSerialize (SSZ) and Merkleization security invariants in Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorryAx`, `0 Classical.choice`, `0 Quot.sound`) and binds those proofs to Sigma Prime's production Rust SSZ stack used in the Lighthouse Ethereum consensus client:

- **`sigp/ethereum_ssz`** (`v0.10.4`, commit `974f78f421fbf70cba4e8f84e0fa28c23ad54f34`, Apache-2.0): `ssz::Decode`, `ssz::Encode`, `ssz::SszDecoderBuilder`, `ssz::decode_list_of_variable_length_items`, `ssz::BitList`, `ssz::BitVector`, `ssz::UnionSelector`.
- **`sigp/tree_hash`** (`v0.12.1`, commit `e5ea1875edddf12438506c3751cbb313f9c52d08`, Apache-2.0): `tree_hash::TreeHash`, `tree_hash::merkle_root`, `tree_hash::merkleize_padded`, `tree_hash::merkleize_standard`, `tree_hash::mix_in_length`, `tree_hash::MerkleHasher`.
- **`sigp/ssz_types`** (`v0.14.1`, commit `b721193399d065fd863e9e05c06d39a9b9a9b105`, Apache-2.0): `ssz_types::VariableList`, `ssz_types::FixedVector`, `TreeHash` length-mixing implementations.

Across all `23` SHA-256-pinned upstream source files, **zero (`0`) unpatched live upstream vulnerabilities** were found. All `93` public Lean theorems (`69` zero-axiom `[]`, `24` `[propext]`) compile cleanly under `-DwarningAsError=true -Dwarn.sorry=true`, all `128/128` balanced accept/reject golden vectors agree bit-for-bit with live safe Rust (`agreement_rate = 1.0`, `pearson_r = 1.0`), and all `4/4` isolated `TemporaryDirectory()` mutant reintroductions (`M01`–`M04`) are caught at runtime with their canonical `WITNESS_M0*` tokens (`live_repo_unchanged = true`).

## 2. Phase 0 Z3 SMT Pre-Lock (`W92I-09`–`W92I-12`)

Before Lean formalization, all four core arithmetic invariants were pre-locked in Z3 `5.4.1` (`artifacts/wave92i_z3_receipts.json`, parent Wave 92I receipt SHA-256 `7a3066104aefd19c9bb6d1992e12728324db6c1198f277f049d27d7eac2bf099`) with `0` AST `Implies` wrappers, `4/4` `PROVED_UNSAT` laws, `4/4` `sat` precondition non-vacuity checks, and `4/4` `NECESSARY_SAT` guard ablations:

| Law ID | Theory | Formalized Invariant | Ablation Counterexample |
| :--- | :--- | :--- | :--- |
| `W92I-09` | `QF_LIA` | `off_0 == fixed_len`, monotonic `off_i <= off_{i+1} <= total_len`, zero unparsed gaps | `fixed_len=12, off0=16, off1=24, off2=20, total_len=32` |
| `W92I-10` | `QF_LIA` | `Bitlist[N]` non-empty nonzero sentinel byte (`last_byte != 0`) and `bit_len <= N` | `byte_len=2, last_byte=0, max_bits=16` |
| `W92I-11` | `QF_LIA` | `merkleize(chunks, limit)` `chunks <= limit`, minimal `2^k` capacity, `mix_in_length` separation | `data_root_1=42, list_len_1=1, list_len_2=2` |
| `W92I-12` | `QF_LIA` | Generalized-index `g >= 1` exact `floor(log2(g))` branch depth & strict `parent = g / 2 < g` | `g=0, parent=0` |

## 3. Lean 4.37.0 Architecture & Proved Theorems

All definitions referenced in theorem statements live strictly under `lean/SszMerkleCodeCert/Spec/` (`Proofs/*.lean` contains zero local definitions). The Tier-1 normative contract file `lean/SszMerkleCodeCert/Spec/SecuritySpec.lean` (`75` LOC = `1.63%` ex-vendor) imports solely vendored `ConstellationCoreSingle.lean` (`v3.0.0`, SHA-256 `0913be806d54483676e3aad9579486d5737421653eecd404dbee34c8b7ff178e`).

### Headline Theorems (`lean/VerifyAxioms.lean` & `lean/Challenge.lean`)

| Theorem | Module | Axioms | Verified Property |
| :--- | :--- | :--- | :--- |
| `SszMerkleCodeCert.Proofs.sszCanonicalOffsets_sound` | `SszOffsetsProofs` | `[propext]` | Full Tier-1 `SszCanonicalOffsetsSpec` soundness & liveness |
| `SszMerkleCodeCert.Proofs.sszPartitionSpan_exact_of_valid` | `SszOffsetsProofs` | `[propext]` | Arbitrary-length zero-gap partition sums to `totalLen` |
| `SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_skip_variable` | `SszOffsetsProofs` | `[]` | Rejects `off_0 > fixedLen` (`OffsetSkipsVariableBytes`) |
| `SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_decreasing` | `SszOffsetsProofs` | `[]` | Rejects `prev > offset` (`OffsetsAreDecreasing`) |
| `SszMerkleCodeCert.Proofs.sszBitlistSentinelCanonical_sound` | `BitlistProofs` | `[]` | Full Tier-1 `SszBitlistSentinelCanonicalSpec` soundness & liveness |
| `SszMerkleCodeCert.Proofs.checkBitlist_rejects_trailing_zero` | `BitlistProofs` | `[]` | Rejects every `prefixBytes ++ [0]` non-canonical sentinel |
| `SszMerkleCodeCert.Proofs.bitlistEncodedByteLen_eq_div_add_one` | `BitlistProofs` | `[propext]` | Proves `bitlistEncodedByteLen L = L / 8 + 1` matching `bitfield.rs` |
| `SszMerkleCodeCert.Proofs.merkleizePow2AndMixInLen_sound` | `MerkleizeProofs` | `[propext]` | Full Tier-1 `MerkleizePow2AndMixInLenSpec` soundness & liveness |
| `SszMerkleCodeCert.Proofs.nextPow2_bounds_and_isPow2` | `MerkleizeProofs` | `[propext]` | Universal `1 <= nextPow2 n`, `n <= nextPow2 n`, `isPow2 (nextPow2 n)` |
| `SszMerkleCodeCert.Proofs.nextPow2_minimal` | `MerkleizeProofs` | `[]` | Tight power-of-2 padding: `n >= 2 -> nextPow2 n < 2 * n` |
| `SszMerkleCodeCert.Proofs.mixInLength_anti_collision` | `MerkleizeProofs` | `[]` | Universal injectivity of `mix_in_length` across distinct lengths |
| `SszMerkleCodeCert.Proofs.variableListRoot_separates_zero_lists` | `MerkleizeProofs` | `[]` | `[0]` (len `1`) and `[0, 0]` (len `2`) produce distinct roots |
| `SszMerkleCodeCert.Proofs.generalizedIndexBranchSound_sound` | `GindexProofs` | `[propext]` | Full Tier-1 `GeneralizedIndexBranchSoundSpec` soundness & liveness |
| `SszMerkleCodeCert.Proofs.floorLog2_exact` | `GindexProofs` | `[propext]` | Universal bracket `2 ^ floorLog2 g <= g < 2 ^ (floorLog2 g + 1)` |
| `SszMerkleCodeCert.Proofs.gindexDescentSys_reachable_ge_one` | `GindexProofs` | `[propext]` | `ConstellationCore.Protocol.Reachable` invariant (`g >= 1` never reaches `0`) |
| `SszMerkleCodeCert.Proofs.merkleHasherLeafCapacity_eq_nextPow2` | `GindexProofs` | `[propext]` | `MerkleHasher::with_leaves(n)` capacity equals `nextPow2 n` |
| `SszMerkleCodeCert.Proofs.ssz_merkle_end_to_end_security_sound` | `CompositionalProofs` | `[propext]` | Compositional crown binding all four Tier-1 specifications |
| `SszMerkleCodeCert.Proofs.ssz_merkle_nonvacuity_full_spec_inhabited` | `CompositionalProofs` | `[propext]` | Full-spec ESC-05 non-vacuity inhabitant |
| `SszMerkleCodeCert.Proofs.golden_vectors_total_128` | `CompositionalProofs` | `[propext]` | Exact cardinality `128` (`64` accept, `64` reject, `100%` Lean match) |
| `SszMerkleCodeCert.BugInjection.all_bug_slots_pass` | `BugInjection.All` | `[]` | All `4/4` live-evaluated mutant slots pass `ConstellationCore.BugCert.allSlotsPass` |

### Six Failing Negative Controls (`lean/neg/neg_01..06_*.lean`)

All six lowercase negative controls invoke actual Tier-2 predicates and fail under `lake env lean -DwarningAsError=true -Dwarn.sorry=true` with genuine Lean kernel semantic refutations (`proved that the proposition ... is false`):

1. `neg_01_ssz_gap_first_offset_accepted.lean` — refutes `checkSszOffsets 12 32 [16, 20, 24] = true`
2. `neg_02_ssz_decreasing_offset_accepted.lean` — refutes `checkSszOffsets 12 32 [12, 24, 20] = true`
3. `neg_03_bitlist_trailing_zero_accepted.lean` — refutes `checkBitlist 16 [1, 0] = true`
4. `neg_04_bitlist_exceeds_max_accepted.lean` — refutes `checkBitlist 8 [0, 2] = true`
5. `neg_05_mixin_length_collision_allowed.lean` — refutes `merkleNodeEq (variableListRoot witnessZeroChunkRoot 1) (variableListRoot witnessZeroChunkRoot 2) = true`
6. `neg_06_gindex_zero_accepted.lean` — refutes `verifyMerkleBranch (MerkleNode.chunk 0) 0 [] (MerkleNode.chunk 0) = true`

## 4. Live Safe-Rust Parity (`128/128`) & Isolated TempDir Mutant Reintroduction (`4/4`)

`rust_harness/` (`#![forbid(unsafe_code)]`, `0` `unsafe` blocks) links directly via Cargo path dependencies and `[patch.crates-io]` to the read-only `third_party/{ethereum_ssz,tree_hash,ssz_types}` checkouts (`0` `build.rs` source extractions; Domains 1–3 [`96/128` vectors] and all `4/4` mutant witnesses invoke live public `sigp/*` APIs directly, while Domain 4 [`GIX-01..32`] verifies live `tree_hash::merkle_root` subtrees and `ethereum_hashing::hash32_concat` through the harness's `#![forbid(unsafe_code)]` reference verifier `verify_live_merkle_branch` in `rust_harness/src/lib.rs`, as `sigp/tree_hash` keeps `get_depth`/`get_parent` private and exports no public Merkle branch verifier; see `docs/TRUSTED_BASE.md` §5–§6):

- **128/128 Differential Parity (`golden_vectors_parity.rs`)**: `32` `ssz_offsets` (`OFF-01..32`), `32` `bitlist_sentinel` (`BIT-01..32`), `32` `merkleize_mixin` (`MRK-01..32`), and `32` `gindex_branch` (`GIX-01..32`), strictly balanced `64` accept + `64` reject (`agreement_rate = 1.000000`, `pearson_r = 1.000000`, `mismatches = 0`). `tests/test_diffo_golden_parity.py` additionally flips **both** `lean_accept` and `expected_accept` on live accept (`OFF-01`) and reject (`BIT-21`) rows to prove the harness fails closed (`FAIL_PARITY_MISMATCH`) against mutated expectations.
- **4/4 Isolated `TemporaryDirectory()` Mutants (`bug_injection_witnesses.rs` & `mutants/m01..m04.diff`)**:
  - `M01` (`mutants/m01_ssz_allow_non_monotonic_or_gap_offset.diff` on `third_party/ethereum_ssz`): weakens `OffsetSkipsVariableBytes` and `OffsetsAreDecreasing` in `ssz/src/decode.rs`. Disproved in `SszMerkleCodeCert.BugInjection.M01_SszNonMonotonicOrGapOffset.disproof_buggy_violates_spec` (`[]`); caught live with `WITNESS_M01_SSZ_NON_MONOTONIC_OR_GAP_OFFSET_ACCEPTED`.
  - `M02` (`mutants/m02_bitlist_allow_trailing_zero_sentinel.diff` on `third_party/ethereum_ssz`): removes `len / 8 + 1 != bytes_len` in `ssz/src/bitfield.rs`. Disproved in `SszMerkleCodeCert.BugInjection.M02_BitlistTrailingZeroSentinel.disproof_buggy_violates_spec` (`[]`); caught live with `WITNESS_M02_BITLIST_TRAILING_ZERO_SENTINEL_ACCEPTED`.
  - `M03` (`mutants/m03_tree_hash_skip_mix_in_length.diff` on `third_party/ssz_types`): omits `tree_hash::mix_in_length(&root, self.len())` in `src/variable_list.rs`. Disproved in `SszMerkleCodeCert.BugInjection.M03_TreeHashSkipMixInLength.disproof_buggy_violates_spec` (`[]`); caught live with `WITNESS_M03_TREE_HASH_SKIP_MIX_IN_LENGTH_COLLISION`.
  - `M04` (`mutants/m04_gindex_allow_zero_or_wrong_depth.diff` on `third_party/tree_hash`): shifts `MerkleHasher::with_leaves` depth by `+ 1` (`+ 2` instead of `+ 1`) in `tree_hash/src/merkle_hasher.rs`. Disproved in `SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth.disproof_buggy_violates_spec` (`[]`) and `SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth.disproof_buggy_hasher_violates_merkleize_spec` (`[]`); caught live with `WITNESS_M04_GINDEX_DEPTH_OR_LEAF_LIMIT_VIOLATED`.

## 5. References

1. Ethereum Foundation Consensus Spec Contributors. *Ethereum Consensus Specifications: SimpleSerialize (SSZ) and Merkle Proofs*. GitHub repository: <https://github.com/ethereum/consensus-specs>.
2. Sigma Prime Pty Ltd. *`ethereum_ssz` (v0.10.4), `tree_hash` (v0.12.1), and `ssz_types` (v0.14.1)*. GitHub repositories: <https://github.com/sigp/ethereum_ssz>, <https://github.com/sigp/tree_hash>, <https://github.com/sigp/ssz_types>.
3. Vitalik Buterin, Diego Hernandez, Thor Kamphefner, Khiem Pham, Zhi Qiao, Danny Ryan, Juhyeok Sin, Ying Wang, and Yan X Zhang. *Combining GHOST and Casper*. arXiv:2003.03052 (2020). <https://arxiv.org/abs/2003.03052>.
4. Ralph C. Merkle. *A Digital Signature Based on a Conventional Encryption Function*. Advances in Cryptology — CRYPTO '87, Lecture Notes in Computer Science, vol. 293, pp. 369–378, Springer (1987).
5. Patrick Hayden. *Robust Passive Quantum Memory in Three Dimensions, Part I: Thermal and Zero-Temperature Perturbative Stability*. arXiv:2611.21749 (2026). <https://arxiv.org/abs/2611.21749> (accompanying Palomar Lean 4 repository: <https://github.com/pmhayden/passive-quantum-memory>).
