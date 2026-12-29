# SszMerkleCodeCert Agent Guidelines

## Hard Invariants
- **Pure-`Init` Lean `4.37.0`**: `0` Mathlib, `0 sorryAx`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound` (`<= {propext}`). Keep 100% of statement-referenced defs in `lean/SszMerkleCodeCert/Spec/*.lean` (`Proofs/*.lean` strictly theorems only -> Kernel #6 `PASS_TRUSTED_CLOSURE`).
- **Anti-Goodhart Dual-TCB**: Keep `Spec/SecuritySpec.lean` (and its transitive project-owned import closure) `<= 5.0%` ex-vendor (`75` LOC = `1.63%`), excluding vendored `ConstellationCoreSingle.lean` (`v3.0.0`).
- **Safe Rust & LF Hygiene**: All `rust_harness/` `.rs` files require `#![forbid(unsafe_code)]` with `0` `unsafe`; keep 100% LF endings (`0` CR bytes) and zero workstation/temp paths in committed artifacts.
- **Read-Only Upstream & Local Hygiene**: Never mutate `third_party/{ethereum_ssz,tree_hash,ssz_types}` in place; execute mutant diffs strictly inside disposable `TemporaryDirectory()` copies via `scripts/run_cve_reintro.py` or `rc trust-audit cve-reintro`.

## Verification Commands
Run from repository root (`ssz-codecert/`):
```bash
python -B scripts/pin_upstream.py --verify
(cd lean && lake build && lake env lean -DwarningAsError=true -Dwarn.sorry=true VerifyAxioms.lean && lake env lean -DwarningAsError=true -Dwarn.sorry=true Challenge.lean)
cargo test --manifest-path rust_harness/Cargo.toml --offline --locked --release -- --nocapture --test-threads=1
python -B scripts/trust_audit.py self-test && python -B scripts/trust_audit.py boundary
python -B scripts/run_cve_reintro.py --all
python -B scripts/verify_all.py --strict
pytest tests/ -v -p no:cacheprovider && ruff check --no-cache scripts tests
```
