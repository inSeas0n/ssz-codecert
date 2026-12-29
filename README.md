<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="SszMerkleCodeCert Formal Verification Banner" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification](https://jordanendres.com/systems) · [Constellation Core](https://github.com/inSeas0n/constellation-core) · [Agent Index](llms.txt) · [Security](SECURITY.md)
<!-- fleet:constellation:end -->

# SszMerkleCodeCert

> **Pure-`Init` Lean 4.37.0 formal verification, live `#![forbid(unsafe_code)]` Rust differential parity (`128/128`), and isolated `TemporaryDirectory()` mutant reintroduction (`4/4`) for Sigma Prime's Ethereum Consensus SSZ & Merkleization stack (`sigp/ethereum_ssz` `v0.10.4` @ `974f78f4`, `sigp/tree_hash` `v0.12.1` @ `e5ea1875`, `sigp/ssz_types` `v0.14.1` @ `b7211933`).**

## Verification At-a-Glance

| Metric | Verified Result | Artifact / Gate |
| :--- | :--- | :--- |
| **Upstream Target Stack** | `sigp/ethereum_ssz` `v0.10.4` (`974f78f4`) · `sigp/tree_hash` `v0.12.1` (`e5ea1875`) · `sigp/ssz_types` `v0.14.1` (`b7211933`), Apache-2.0 (`23` core Rust/Cargo files SHA-256 pinned) | `artifacts/upstream_pin.json` |
| **Live Upstream Audit** | **`0` unpatched live upstream vulnerabilities** across all four verified surfaces (`W92I-09`–`W92I-12`) | `SECURITY.md` |
| **Phase 0 Z3 SMT Pre-Lock** | `4/4` UNSAT (`W92I-09`–`W92I-12`) · `4/4` SAT anti-vacuity · `4/4` guard ablation SAT · `0` AST `Implies` | `artifacts/wave92i_z3_receipts.json` |
| **Lean 4.37.0 Theorems** | **`93` public theorems** (`69` `[]`, `24` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`) | `lean/VerifyAxioms.lean` |
| **Palomar `Challenge.lean`** | **`84` flagship theorems** mirrored 1:1 with `84` anonymous `example` blocks + `#guard_msgs` | `lean/Challenge.lean` |
| **Negative Controls** | **`6/6`** lowercase `lean/neg/neg_01..06_*.lean` semantic kernel refutations | `lean/neg/` |
| **Live Safe-Rust Parity** | **`128/128`** (`64` accept / `64` reject; `agreement_rate = 1.0`, `pearson_r = 1.0`, `#![forbid(unsafe_code)]`) | `artifacts/golden_vectors.json` |
| **Isolated TempDir `cve-reintro`** | **`4/4 PASS_BUG_CAUGHT`** (`M01`–`M04`; `live_repo_unchanged = true`, `0` compile errors) | `artifacts/rc_cve_reintro_receipt.json` |
| **Palomar Kernels & Reuse** | Kernel #6 strict `Spec/` closure · Kernel #7 `PASS_KERNEL7_QED_LEAF` (`0` findings) · `PIN_VERIFIED` (`ConstellationCore` `v3.0.0`) | `comparator.json` |
| **Anti-Goodhart Dual-TCB** | Tier-1 `75` LOC = **`1.63%` ex-vendor** (`<= 5.0%`; transitive closure `75` LOC = `1.63%`) | `docs/TRUSTED_BASE.md` |

## Anti-Goodhart Dual-TCB Breakdown

### 4-Strata Project-Owned TCB (Ex-Vendor = `4,593` LOC = `100.00%`)

| Stratum | Scope | Code LOC | Share |
| :--- | :--- | ---: | ---: |
| **Stratum 1** | Tier-1 Normative Spec (`lean/SszMerkleCodeCert/Spec/SecuritySpec.lean`) | `75` | **`1.63%`** |
| **Stratum 2** | Tier-2 Executable Models (`Spec/{SszOffsets,BitlistModel,MerkleizeModel,GindexModel,VectorSchema}.lean`) | `503` | `10.95%` |
| **Stratum 3** | Disjoint Lean Proofs, BugInjection Witnesses/Disproofs, Drivers | `1,531` | `33.33%` |
| **Stratum 4** | Safe Host (`#![forbid(unsafe_code)]` Rust Harness + Python Verifiers/Tests) | `2,484` | `54.08%` |

### 5-Strata Full-Repository Breakdown (`27,093` LOC = `100.00%`)

- **Strata 1–4 (Project-Owned)**: `4,593` LOC (`16.95%`)
- **Stratum 5 (Vendored `ConstellationCoreSingle.lean` `v3.0.0`, `feat/v3.0.0-verirefine-grand-unification@f0c9789`)**: `22,500` LOC (`83.05%`)
- Full-repo Tier-1 share: `75 / 27,093 = 0.28%` (non-binding; `<= 5.0%` gate is enforced strictly ex-vendor).

## Headline Proved Theorems

- `SszMerkleCodeCert.Proofs.sszCanonicalOffsets_sound` (`[propext]`) — canonical SSZ variable-length offset validation (`off_0 == fixed_len`, monotonicity, upper bound, exact zero-gap span).
- `SszMerkleCodeCert.Proofs.sszPartitionSpan_exact_of_valid` (`[propext]`) — universal arbitrary-length zero-gap partition theorem summing to `totalLen`.
- `SszMerkleCodeCert.Proofs.sszBitlistSentinelCanonical_sound` (`[]`) — `Bitlist[N]` non-empty nonzero sentinel byte canonicality and `L <= N` ceiling.
- `SszMerkleCodeCert.Proofs.merkleizePow2AndMixInLen_sound` (`[propext]`) — `merkleize(chunks, limit)` chunk ceiling, minimal power-of-2 padding, and injective `mix_in_length` anti-collision binding (`[0]` vs `[0, 0]`).
- `SszMerkleCodeCert.Proofs.generalizedIndexBranchSound_sound` (`[propext]`) — `g >= 1` exact `floor(log2(g))` depth, strict parent descent `g / 2 < g`, reachability safety (`g >= 1`), and branch verification soundness.
- `SszMerkleCodeCert.Proofs.merkleHasherLeafCapacity_eq_nextPow2` (`[propext]`) — `MerkleHasher::with_leaves(n)` capacity equals `nextPow2 n` universally.
- `SszMerkleCodeCert.Proofs.ssz_merkle_end_to_end_security_sound` (`[propext]`) — compositional end-to-end crown binding all four security specifications.
- `SszMerkleCodeCert.Proofs.ssz_merkle_nonvacuity_full_spec_inhabited` (`[propext]`) — full-spec ESC-05 non-vacuity inhabitant.

## Reproducible Verification

```bash
# Run from the repository root (ssz-codecert/)
python -B scripts/pin_upstream.py --verify
(cd lean && lake build && lake env lean -DwarningAsError=true -Dwarn.sorry=true VerifyAxioms.lean && lake env lean -DwarningAsError=true -Dwarn.sorry=true Challenge.lean)
cargo test --manifest-path rust_harness/Cargo.toml --offline --locked --release -- --nocapture --test-threads=1
python -B scripts/trust_audit.py self-test
python -B scripts/run_cve_reintro.py --all
python -B scripts/verify_all.py --strict
pytest tests/ -v -p no:cacheprovider
```

## Documentation, Affiliation Disclaimer & License

- Full verification report & citations: [`docs/REPORT.md`](docs/REPORT.md)
- Dual-TCB & modeling boundaries: [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md)
- Security policy & upstream audit status: [`SECURITY.md`](SECURITY.md)
- Machine-readable Palomar metadata: [`formalization.yaml`](formalization.yaml) · [`comparator.json`](comparator.json) · [`llms.txt`](llms.txt)
- Licensed under the [MIT License](LICENSE) (upstream Sigma Prime crates are Apache-2.0).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., Sigma Prime Pty Ltd, or the Ethereum Foundation. All trademarks belong to their respective owners.
