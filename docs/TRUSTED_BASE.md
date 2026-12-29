# Trusted Computing Base (TCB) & Modeling Boundaries

`SszMerkleCodeCert` enforces an **Anti-Goodhart Dual-TCB** accounting architecture in which the normative human-audited Tier-1 specification (`lean/SszMerkleCodeCert/Spec/SecuritySpec.lean`) and its transitive project-owned import closure are strictly capped at `<= 5.0%` of project-owned LOC, **excluding** vendored canonical proof libraries (`lean/Vendor/ConstellationCoreSingle.lean`).

## 1. Anti-Goodhart 4-Strata Project-Owned TCB (Ex-Vendor = 100.00%)

Computed post-freeze by `python -B scripts/trust_audit.py boundary --write artifacts/trust_boundary_report.json` (`files_scanned = 39`, `lean_holes_total = 0`, `lean_axioms_total = 0`, `rust_unsafe_total = 0`, `python_ast_violations = {}`):

| Stratum | Scope | Code LOC | Share of Project-Owned | Human-Audit Status |
| :--- | :--- | ---: | ---: | :--- |
| **Stratum 1** | Tier-1 Normative Security Spec (`lean/SszMerkleCodeCert/Spec/SecuritySpec.lean`) | `75` | **`1.63%`** (`1.6329%`) | **Human-Audited Spec (`<= 5.0%` Gate PASS)** |
| **Stratum 2** | Tier-2 Executable Formal Models (`Spec/{SszOffsets,BitlistModel,MerkleizeModel,GindexModel,VectorSchema}.lean`) | `503` | `10.95%` | Machine-Checked + Live 128/128 Rust Parity |
| **Stratum 3** | Disjoint Lean Proofs, BugInjection Witnesses/Disproofs, Drivers | `1,531` | `33.33%` | Kernel-Checked (`69 []`, `24 [propext]`, `0` Choice/Quot) |
| **Stratum 4** | Safe Host (`#![forbid(unsafe_code)]` Rust Harness + Python Auditors/Tests) | `2,484` | `54.08%` | `#![forbid(unsafe_code)]` + AST-Scanned (`0` unsafe, `0` ESC-02) |
| **Total (4-Strata)** | **Project-Owned Codebase (Ex-Vendor)** | **`4,593`** | **`100.00%`** | **`strata_4_sum_matches = true`** |

- **Dynamic BFS Tier-1 Transitive Import Closure (Ex-Vendor)**: `lean/SszMerkleCodeCert/Spec/SecuritySpec.lean` imports **only** `Vendor.ConstellationCoreSingle` (zero project-owned Tier-2 imports). Consequently, `tier1_transitive_closure_loc = 75` LOC (`1.63% <= 5.0%`), verified by hard-negative `reject_tier1_transitive_import_closure_breach` in `scripts/trust_audit.py self-test`.
- **Anti-Goodhart Vendor Exclusion Proof**: `scripts/trust_audit.py self-test` locks `anti_goodhart_vendor_excluded`, proving a `5,000`-LOC vendored library cannot mask a `> 5.0%` project-owned Tier-1 breach.

## 2. Transparent 5-Strata Full-Repository Breakdown

| Stratum | Scope | Code LOC | Share of Full Repo |
| :--- | :--- | ---: | ---: |
| **Strata 1–4** | Project-Owned Codebase (Tier-1 + Tier-2 + Proofs + Safe Host) | `4,593` | `16.95%` |
| **Stratum 5** | Vendored `lean/Vendor/ConstellationCoreSingle.lean` (`v3.0.0`, `feat/v3.0.0-verirefine-grand-unification@f0c9789`, SHA-256 pinned) | `22,500` | `83.05%` |
| **Total (5-Strata)** | **Full Repository (`strata_5_sum_matches = true`)** | **`27,093`** | **`100.00%`** |

Full-repo Tier-1 ratio is `75 / 27,093 = 0.28%` (`0.2768%`).

## 3. Exact Per-File Tier-1 & Tier-2 LOC Table

| File | Stratum | Code LOC |
| :--- | :--- | ---: |
| `lean/SszMerkleCodeCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Normative Spec) | `75` |
| `lean/SszMerkleCodeCert/Spec/SszOffsets.lean` | Stratum 2 (Tier-2 Model) | `74` |
| `lean/SszMerkleCodeCert/Spec/BitlistModel.lean` | Stratum 2 (Tier-2 Model) | `51` |
| `lean/SszMerkleCodeCert/Spec/MerkleizeModel.lean` | Stratum 2 (Tier-2 Model) | `71` |
| `lean/SszMerkleCodeCert/Spec/GindexModel.lean` | Stratum 2 (Tier-2 Model) | `57` |
| `lean/SszMerkleCodeCert/Spec/VectorSchema.lean` | Stratum 2 (Tier-2 Model) | `250` |

## 4. Reconciliation: `scripts/trust_audit.py` vs. `rc trust-audit boundary`

| Metric | `scripts/trust_audit.py` | `rc trust-audit boundary` | Delta & Cause |
| :--- | ---: | ---: | :--- |
| Files Scanned | `39` | `39` | `0` (exact match) |
| Total Code LOC | `27,093` | `27,020` | `+73` LOC (Python multiline docstring counting in `scripts/trust_audit.py` vs. `rc` docstring stripping) |
| Lean Holes / `sorry` | `0` | `0` | `0` |
| Rust `unsafe` / Boundary Items | `0` | `0` (`beta_audit = 0.0`) | `0` |

## 5. Direct Crate Linkage Disclosure

- **Direct Public Crate Linkage (`0` `build.rs` source extractions) & Domain 4 Branch-Verifier Boundary**: `rust_harness/Cargo.toml` links directly to `../third_party/ethereum_ssz/ssz`, `../third_party/ethereum_ssz/ssz_derive`, `../third_party/tree_hash/tree_hash`, `../third_party/tree_hash/tree_hash_derive`, and `../third_party/ssz_types` via path dependencies plus `[patch.crates-io]`. Domains 1–3 (`96/128` golden parity vectors) and all `4/4` isolated `TemporaryDirectory()` mutant witnesses (`M01`–`M04`, with `M04` exercising private `get_depth` transitively through live public `MerkleHasher::with_leaves`) invoke live public `sigp/*` APIs directly under `#![forbid(unsafe_code)]`. For Domain 4 (`GIX-01..32`), because `sigp/tree_hash` keeps `get_depth`/`get_parent` private and exports no public Merkle branch verifier, `rust_harness/src/lib.rs` provides the `#![forbid(unsafe_code)]` reference verifier `verify_live_merkle_branch` (calling `ethereum_hashing::hash32_concat` directly against live `tree_hash::merkle_root` subtrees).
- **Full-Stack Cargo Clean Across Patched Crates**: `scripts/run_cve_reintro.py` uses an out-of-repo shared `%TEMP%/ssz_codecert_reintro_target` directory with `CARGO_BUILD_JOBS=4` and executes `cargo clean --offline --locked -p ethereum_ssz -p ethereum_ssz_derive -p tree_hash -p tree_hash_derive -p ssz_types -p ssz-codecert-harness` before every clean baseline and isolated mutant run so external crates stay warm-cached while mutated upstream crates always recompile fresh.

## 6. Modeling Boundaries & Explicit Assumptions

1. **Cryptographic Hash Idealization**: In Lean `4.37.0`, `MerkleNode` models SHA-256 node compression and `mix_in_length` as a free collision-resistant algebraic datatype (`MerkleNode.hashPair`, `MerkleNode.mixInLen`) whose constructor injectivity holds constructively with zero axioms. Concrete SHA-256 execution (`ethereum_hashing 0.8.0` / `ring 0.17`) is verified bit-for-bit against live `tree_hash::merkle_root`, `merkleize_padded`, `merkleize_standard`, `MerkleHasher`, `mix_in_length`, and `VariableList::tree_hash_root` across all `128/128` Rust parity vectors and `4/4` mutant reintroductions.
2. **Bounded 64-Bit Rust `usize` vs. Unbounded Lean `Nat`**: Lean models offsets, chunk counts, bit lengths, and generalized indices over arbitrary `Nat` (avoiding wraparound), while upstream Rust uses `usize` and `u32` little-endian offsets (`BYTES_PER_LENGTH_OFFSET = 4`, `MAX_LENGTH_VALUE = 2^32 - 1`). Concrete boundary behavior (including `0`, `1..4`, power-of-2 edges, and overflow limits) is validated against the live Rust crates.
3. **Standard Binary Merkleization vs. EIP-7916 Progressive Merkleization**: Our formal proofs target the core Ethereum Consensus SSZ binary Merkleization (`merkleize(chunks, limit)`, `mix_in_length`, `Bitlist[N]`, canonical container/list offsets, and generalized-index binary Merkle branches). EIP-7916 `ProgressiveBitList` and `ProgressiveMerkleHasher` are pinned read-only in `artifacts/upstream_pin.json` and remain outside the current Tier-1 scope.
4. **Upstream `ssz_types` Fast-Path `unsafe` Scope**: Our harness crate (`rust_harness/`) enforces `#![forbid(unsafe_code)]` with `0` `unsafe` blocks. Inside upstream `third_party/ssz_types` (excluded from project-owned LOC), `u8_bytes_to_vec` / `FixedVector::from_ssz_bytes` uses a `TypeId::of::<T>() == TypeId::of::<u8>()`-guarded `core::mem::transmute::<Vec<u8>, Vec<T>>` fast-path; our formal proof scope covers SSZ serialization/merkleization invariants rather than Rust memory-model verification of upstream `transmute`.
5. **Palomar Kernel #6 & #7 Boundaries & Tier-1 vs. Tier-2 Proof Granularity**: All definitions referenced in theorem statements live strictly inside `lean/SszMerkleCodeCert/Spec/*.lean` (`Proofs/*.lean` is 100% definition-free), and `rc trust-audit qed-leaf` confirms `0` `partial`/`unsafe`/`extern`/`implemented_by`/initializer execution-boundary escapes across all `26` compiled `.olean` modules (`93/93` comparator theorems found, `PASS_KERNEL7_QED_LEAF`). Stronger universal completeness theorems (arbitrary-length `sszPartitionSpan_exact_of_valid`, `nextPow2_is_pow2_witness`, `mixInLength_injective_root`, and `gindexDescentSys_reachable_ge_one`) are proved alongside the compact Tier-1 specification predicates in `Proofs/*.lean`.
6. **Domain 4 Harness Reference Verifier Boundary**: As disclosed in §5, `GIX-01..32` validates generalized-index Merkle branches using `rust_harness/src/lib.rs::verify_live_merkle_branch` over live `tree_hash::merkle_root` subtrees and `ethereum_hashing::hash32_concat` because `sigp/tree_hash` does not expose a public branch-verification API.
