#!/usr/bin/env python3
"""Isolated TemporaryDirectory() Mutant Reintroduction Runner for SszMerkleCodeCert.

Provides:
  1. `classify_reintro_result(rc, combined, expected_token)` — production fail-closed
     classifier imported directly by `scripts/trust_audit.py --self-test`.
  2. `--verify-case <ID>` mode invoked by `rc trust-audit cve-reintro` inside disposable
     TempDir copies using out-of-repo `%TEMP%/ssz_codecert_reintro_target`,
     `CARGO_BUILD_JOBS=4`, and full-stack `cargo clean --offline --locked -p ethereum_ssz
     -p tree_hash -p ssz_types -p ssz-codecert-harness`.
  3. `--all` standalone verification mode verifying clean baseline + all 4 isolated mutants
     while asserting `live_repo_unchanged == true`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SPEC_PATH = REPO_ROOT / "artifacts" / "cve_reintro_spec.json"
SHARED_TARGET_DIR = Path(tempfile.gettempdir()) / "ssz_codecert_reintro_target"

CLEAN_PACKAGES = [
    "ethereum_ssz",
    "ethereum_ssz_derive",
    "tree_hash",
    "tree_hash_derive",
    "ssz_types",
    "ssz-codecert-harness",
]

COMPILE_ERROR_MARKERS = (
    "could not compile",
    "error[E",
    "COMPILE_ERROR_NOT_WITNESS",
    "failed to run custom build command",
)


def classify_reintro_result(
    rc: int, combined: str, expected_token: str
) -> tuple[str, bool]:
    """Fail-closed classification of a single mutant witness execution."""
    if rc == 0:
        return ("FAIL_SILENT_PASS_MIRAGE", False)
    if any(marker in combined for marker in COMPILE_ERROR_MARKERS):
        return ("FAIL_COMPILE_ERROR_NOT_WITNESS", False)
    if "test result: FAILED" in combined and expected_token in combined:
        return ("PASS_BUG_CAUGHT", True)
    return ("FAIL_MISSING_WITNESS_TOKEN", False)


def _cargo_env(case_id: str, repo_dir: Path) -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    env["RUSTC_WRAPPER"] = ""
    env["CARGO_BUILD_RUSTC_WRAPPER"] = ""
    env["CARGO_NET_OFFLINE"] = "true"
    env["CARGO_BUILD_JOBS"] = "4"
    env["CARGO_TARGET_DIR"] = str(SHARED_TARGET_DIR)
    env["SSZ_CODECERT_REBUILD_NONCE"] = f"{case_id}:{repo_dir.resolve()}"
    return env


def run_rust_witness(
    repo_dir: Path, case_id: str, rust_test: str | None = None
) -> tuple[int, str]:
    manifest = repo_dir / "rust_harness" / "Cargo.toml"
    env = _cargo_env(case_id, repo_dir)
    SHARED_TARGET_DIR.mkdir(parents=True, exist_ok=True)

    # Full-stack clean across all patched upstream crates + harness before every run
    clean_cmd = [
        "cargo",
        "clean",
        "--offline",
        "--locked",
        "--manifest-path",
        str(manifest),
    ]
    for pkg in CLEAN_PACKAGES:
        clean_cmd.extend(["-p", pkg])

    clean_proc = subprocess.run(
        clean_cmd,
        cwd=str(repo_dir),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if clean_proc.returncode != 0:
        return (
            clean_proc.returncode,
            f"COMPILE_ERROR_NOT_WITNESS: cargo clean failed:\n{clean_proc.stdout}\n{clean_proc.stderr}",
        )

    cmd = [
        "cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        str(manifest),
        "--test",
        "bug_injection_witnesses",
    ]
    if rust_test:
        cmd.append(rust_test)
    cmd.extend(["--", "--nocapture", "--test-threads=1"])
    if rust_test:
        cmd.append("--exact")

    proc = subprocess.run(
        cmd,
        cwd=str(repo_dir),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    return (proc.returncode, (proc.stdout or "") + "\n" + (proc.stderr or ""))


def tree_fingerprint(root: Path) -> str:
    skip = {".git", ".lake", "target", "__pycache__", ".pytest_cache", ".ruff_cache", ".venv"}
    h = hashlib.sha256()
    for p in sorted(root.rglob("*")):
        if any(part in skip for part in p.relative_to(root).parts):
            continue
        if p.is_file():
            rel = p.relative_to(root).as_posix()
            st = p.stat()
            h.update(f"{rel}:{st.st_size}:{st.st_mtime_ns}\n".encode())
    return h.hexdigest()


def run_all_isolated(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    spec = json.loads((repo_root / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    cases = spec["cases"]
    ignore = shutil.ignore_patterns(".git", ".lake", "target", "__pycache__", ".pytest_cache", ".ruff_cache", ".venv")

    fp_before = tree_fingerprint(repo_root)

    # 1. Execute clean baseline in a fresh disposable TemporaryDirectory
    with tempfile.TemporaryDirectory(prefix="ssz_codecert_clean_") as td:
        clean_copy = Path(td) / "repo"
        shutil.copytree(repo_root, clean_copy, ignore=ignore)
        clean_rc, clean_out = run_rust_witness(clean_copy, "CLEAN_BASELINE", None)
        clean_ok = clean_rc == 0 and "test result: ok." in clean_out

    # 2. Execute each patched mutant case in its own isolated TemporaryDirectory
    case_results: list[dict[str, Any]] = []
    caught = 0
    for c in cases:
        bug_id = c["id"]
        patch_rel = c["patch"]
        patch_cwd_rel = c["patch_cwd"]
        token = c["expected_witness_token"]
        rust_test = c["rust_test"]

        with tempfile.TemporaryDirectory(prefix=f"ssz_codecert_{bug_id}_") as td:
            copy_dir = Path(td) / "repo"
            shutil.copytree(repo_root, copy_dir, ignore=ignore)
            patch_abs = copy_dir / patch_rel
            apply_dir = copy_dir / patch_cwd_rel
            ap = subprocess.run(
                ["git", "apply", str(patch_abs)],
                cwd=str(apply_dir),
                capture_output=True,
                text=True,
                check=False,
            )
            if ap.returncode != 0:
                case_results.append(
                    {
                        "id": bug_id,
                        "verdict": "FAIL_PATCH_APPLY",
                        "caught": False,
                        "expected_witness_token": token,
                    }
                )
                continue

            rc, combined = run_rust_witness(copy_dir, bug_id, rust_test)
            verdict, ok = classify_reintro_result(rc, combined, token)
            if ok:
                caught += 1
            case_results.append(
                {
                    "id": bug_id,
                    "verdict": verdict,
                    "caught": ok,
                    "expected_witness_token": token,
                    "rust_test": rust_test,
                }
            )

    fp_after = tree_fingerprint(repo_root)
    live_unchanged = fp_before == fp_after
    all_ok = clean_ok and caught == len(cases) and live_unchanged
    return {
        "schema_version": "ssz-cve-reintro-v1",
        "clean_baseline_ok": clean_ok,
        "total_cases": len(cases),
        "caught_cases": caught,
        "live_repo_unchanged": live_unchanged,
        "ok": all_ok,
        "cases": case_results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Isolated TempDir CVE-reintro verifier for SszMerkleCodeCert")
    parser.add_argument("--verify-case", default="", help="Single mutant ID executed inside TempDir by rc trust-audit")
    parser.add_argument("--repo", default=".", help="TempDir repo root for --verify-case")
    parser.add_argument("--token", default="", help="Expected canonical WITNESS_* token")
    parser.add_argument("--test", dest="rust_test", default="", help="Rust witness test function name")
    parser.add_argument("--all", action="store_true", help="Run clean baseline + all 4 TempDir mutants")
    parser.add_argument("--write", default="", help="Optional JSON output path for --all")
    args = parser.parse_args(argv)

    if args.verify_case:
        repo_dir = Path(args.repo).resolve()
        rc, combined = run_rust_witness(repo_dir, args.verify_case, args.rust_test or None)
        verdict, _caught = classify_reintro_result(rc, combined, args.token)
        if verdict == "PASS_BUG_CAUGHT":
            print(combined)
            return 1
        if verdict == "FAIL_SILENT_PASS_MIRAGE":
            print("SILENT_PASS_MIRAGE: mutated target unexpectedly exited rc=0")
            return 0
        sanitized = combined.replace(args.token, "<REDACTED_ON_NON_WITNESS_FAILURE>") if args.token else combined
        print(f"{verdict}\n{sanitized}")
        return 2

    if args.all:
        report = run_all_isolated(REPO_ROOT)
        payload = json.dumps(report, indent=2) + "\n"
        if args.write:
            out = Path(args.write)
            if not out.is_absolute():
                out = REPO_ROOT / out
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(payload, encoding="utf-8", newline="\n")
        print(payload, end="")
        return 0 if report["ok"] else 1

    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
