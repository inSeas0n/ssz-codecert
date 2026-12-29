#!/usr/bin/env python3
"""Clone-safe end-to-end deterministic verification harness for SszMerkleCodeCert.

Supports:
  - Default read-only verification (`--write ""` writes zero files to the repo).
  - `--strict`: verifies Challenge.lean, upstream pin, and disk-receipt parity against
    artifacts/trust_boundary_report.json & comparator.json.
  - `--require-no-remotes`: opt-in local check (never fails GitHub clones/CI).
  - `--check-sha256`: fail-closed SHA256SUMS.txt verification.
  - Zero volatile `elapsed_sec` fields in emitted JSON (bit-exact replayable).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from trust_audit import audit_boundary, run_self_tests

SEMANTIC_NEG_MARKERS = (
    "proved that the proposition",
    "Tactic 'rfl' failed",
    "Tactic `rfl` failed",
    "type mismatch",
    "unsolved goals",
)
FORBIDDEN_NEG_ERRORS = (
    "unknown module prefix",
    "expected token",
    "invalid -D",
    "file not found",
)


def _clean_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    env["RUSTC_WRAPPER"] = ""
    env["CARGO_BUILD_RUSTC_WRAPPER"] = ""
    env["CARGO_BUILD_JOBS"] = "4"
    return env


def _verify_lean_axioms(lean_file: Path) -> dict[str, Any]:
    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", str(lean_file)],
        cwd=str(REPO_ROOT / "lean"),
        env=_clean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    ok = proc.returncode == 0
    text = lean_file.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
    info_lines = [ln.strip() for ln in text.splitlines() if ln.strip().startswith("/-- info:")]
    zero_ax = 0
    propext_only = 0
    disallowed = 0
    for ln in info_lines:
        if "does not depend on any axioms" in ln:
            zero_ax += 1
        elif "depends on axioms: [propext]" in ln:
            propext_only += 1
        else:
            disallowed += 1
    return {
        "file": lean_file.relative_to(REPO_ROOT).as_posix(),
        "returncode": proc.returncode,
        "audited_count": len(info_lines),
        "zero_axiom_count": zero_ax,
        "propext_only_count": propext_only,
        "disallowed_count": disallowed,
        "ok": ok and disallowed == 0 and len(info_lines) > 0,
    }


def _verify_neg_controls() -> dict[str, Any]:
    neg_dir = REPO_ROOT / "lean" / "neg"
    files = sorted(neg_dir.glob("neg_*.lean"))
    cases: list[dict[str, Any]] = []
    for f in files:
        proc = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", str(f)],
            cwd=str(REPO_ROOT / "lean"),
            env=_clean_env(),
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        has_semantic = any(m in combined for m in SEMANTIC_NEG_MARKERS)
        has_forbidden = any(e in combined for e in FORBIDDEN_NEG_ERRORS)
        ok = proc.returncode != 0 and has_semantic and not has_forbidden
        cases.append(
            {
                "file": f.name,
                "returncode": proc.returncode,
                "semantic_refutation": has_semantic,
                "ok": ok,
            }
        )
    return {
        "total": len(cases),
        "passed": sum(1 for c in cases if c["ok"]),
        "ok": len(cases) >= 6 and all(c["ok"] for c in cases),
        "cases": cases,
    }


def _verify_golden_emit_parity() -> dict[str, Any]:
    out = subprocess.check_output(
        ["lake", "exe", "emit_golden_vectors", "--stdout"],
        cwd=str(REPO_ROOT / "lean"),
        env=_clean_env(),
    )
    disk = (REPO_ROOT / "artifacts" / "golden_vectors.json").read_bytes()
    has_cr = b"\r" in out or b"\r" in disk
    single_lf = out.endswith(b"\n") and not out.endswith(b"\n\n")
    exact_match = out == disk
    parsed = json.loads(out.decode("utf-8"))
    return {
        "exact_lf_byte_match": exact_match and not has_cr and single_lf,
        "total_vectors": parsed["total_vectors"],
        "accept_vectors": parsed["accept_vectors"],
        "reject_vectors": parsed["reject_vectors"],
        "ok": exact_match and not has_cr and single_lf and parsed["total_vectors"] == 128,
    }


def _verify_rust_harness() -> dict[str, Any]:
    manifest = REPO_ROOT / "rust_harness" / "Cargo.toml"
    proc = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(manifest),
            "--",
            "--nocapture",
            "--test-threads=1",
        ],
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    passed_total = sum(
        int(m) for m in re.findall(r"test result: ok\. (\d+) passed; 0 failed", combined)
    )
    failed_present = "test result: FAILED" in combined
    parity_match = re.search(
        r"PARITY_SUMMARY checked_vectors=(\d+) agreed=(\d+) agreement_rate=([0-9.]+) pearson_r=([0-9.]+) mismatches=(\d+)",
        combined,
    )
    checked = int(parity_match.group(1)) if parity_match else 0
    agreed = int(parity_match.group(2)) if parity_match else 0
    pearson = float(parity_match.group(4)) if parity_match else 0.0
    mismatches = int(parity_match.group(5)) if parity_match else -1
    ok = (
        proc.returncode == 0
        and not failed_present
        and passed_total >= 5
        and checked == 128
        and agreed == 128
        and mismatches == 0
        and abs(pearson - 1.0) < 1e-9
    )
    return {
        "returncode": proc.returncode,
        "tests_passed_total": passed_total,
        "checked_vectors": checked,
        "agreed_vectors": agreed,
        "pearson_r": pearson,
        "mismatches": mismatches,
        "zero_day_embargo_triggered": bool(mismatches != 0) or not ok,
        "ok": ok,
    }


def _verify_sha256sums() -> dict[str, Any]:
    sha_path = REPO_ROOT / "SHA256SUMS.txt"
    if not sha_path.is_file():
        return {"ok": False, "error": "SHA256SUMS.txt missing", "verified": 0}
    mismatches: list[str] = []
    verified = 0
    for ln in sha_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8").splitlines():
        if not ln.strip():
            continue
        parts = ln.split("  ", 1)
        if len(parts) != 2:
            mismatches.append(f"malformed:{ln}")
            continue
        exp, rel = parts[0].strip(), parts[1].strip()
        fp = REPO_ROOT / rel
        if not fp.is_file():
            mismatches.append(f"missing:{rel}")
            continue
        got = hashlib.sha256(fp.read_bytes()).hexdigest()
        if got != exp:
            mismatches.append(f"digest:{rel}")
        else:
            verified += 1
    return {"ok": len(mismatches) == 0 and verified > 0, "verified": verified, "mismatches": mismatches}


def verify_all(strict: bool, require_no_remotes: bool, check_sha256: bool) -> dict[str, Any]:
    errors: list[str] = []

    verify_axioms = _verify_lean_axioms(REPO_ROOT / "lean" / "VerifyAxioms.lean")
    if not verify_axioms["ok"]:
        errors.append("VerifyAxioms.lean failed")

    challenge = _verify_lean_axioms(REPO_ROOT / "lean" / "Challenge.lean")
    if strict and not challenge["ok"]:
        errors.append("Challenge.lean failed")

    neg_controls = _verify_neg_controls()
    if not neg_controls["ok"]:
        errors.append("Lean negative controls failed")

    golden = _verify_golden_emit_parity()
    if not golden["ok"]:
        errors.append("Golden vector emission LF parity failed")

    selftest = run_self_tests()
    if not (selftest["ok"] and selftest["passed"] == selftest["total"] and selftest["total"] >= 14):
        errors.append("trust_audit --self-test failed")

    tcb = audit_boundary(REPO_ROOT)
    if not tcb["ok"]:
        errors.append("Dual-TCB trust boundary check failed")

    tcb_disk_parity = True
    tcb_art = REPO_ROOT / "artifacts" / "trust_boundary_report.json"
    if strict and tcb_art.is_file():
        disk_tcb = json.loads(tcb_art.read_text(encoding="utf-8"))
        for k in ("tier1_spec_loc", "project_owned_loc", "full_repo_loc"):
            if disk_tcb.get(k) != tcb.get(k):
                tcb_disk_parity = False
                errors.append(f"trust_boundary_report.json drift on {k}")

    comp_parity = True
    comp_root = REPO_ROOT / "comparator.json"
    comp_mirror = REPO_ROOT / "comparator" / "ssz.json"
    if (
        strict
        and comp_root.is_file()
        and comp_mirror.is_file()
        and comp_root.read_bytes() != comp_mirror.read_bytes()
    ):
        comp_parity = False
        errors.append("comparator.json != comparator/ssz.json")

    upstream_present = (
        (REPO_ROOT / "third_party" / "ethereum_ssz").is_dir()
        and (REPO_ROOT / "third_party" / "tree_hash").is_dir()
        and (REPO_ROOT / "third_party" / "ssz_types").is_dir()
    )
    pin_ok = True
    rust_res: dict[str, Any] = {"skipped": True}

    if upstream_present:
        pin_proc = subprocess.run(
            [sys.executable, str(REPO_ROOT / "scripts" / "pin_upstream.py"), "--verify"],
            cwd=str(REPO_ROOT),
            env=_clean_env(),
            capture_output=True,
            text=True,
            check=False,
        )
        pin_ok = pin_proc.returncode == 0
        if not pin_ok:
            errors.append("upstream pin verification failed")
        rust_res = _verify_rust_harness()
        if not rust_res.get("ok"):
            errors.append("live Rust parity/witness harness failed")
    elif strict:
        pin_ok = False
        errors.append("third_party upstream checkouts missing under --strict")

    remotes_ok = True
    if require_no_remotes and (REPO_ROOT / ".git").exists():
        rem = subprocess.check_output(["git", "-C", str(REPO_ROOT), "remote"], text=True).strip()
        if rem:
            remotes_ok = False
            errors.append(f"git remotes present under --require-no-remotes: {rem}")

    sha_res: dict[str, Any] = {"skipped": True}
    if check_sha256:
        sha_res = _verify_sha256sums()
        if not sha_res["ok"]:
            errors.append("SHA256SUMS.txt verification failed")

    return {
        "schema_version": "ssz-verify-all-v1",
        "strict": strict,
        "upstream_present": upstream_present,
        "upstream_pin_ok": pin_ok,
        "verify_axioms": verify_axioms,
        "challenge": challenge,
        "neg_controls": neg_controls,
        "golden_vectors": golden,
        "trust_audit_self_test": {
            "total": selftest["total"],
            "passed": selftest["passed"],
            "ok": selftest["ok"],
        },
        "dual_tcb": {
            "tier1_spec_loc": tcb["tier1_spec_loc"],
            "tier1_transitive_closure_loc": tcb["tier1_transitive_closure_loc"],
            "tier2_model_loc": tcb["tier2_model_loc"],
            "disjoint_proof_lean_loc": tcb["disjoint_proof_lean_loc"],
            "safe_host_loc": tcb["safe_host_loc"],
            "project_owned_loc": tcb["project_owned_loc"],
            "vendored_canon_loc": tcb["vendored_canon_loc"],
            "full_repo_loc": tcb["full_repo_loc"],
            "tier1_ratio_ex_vendor_pct": tcb["tier1_ratio_ex_vendor_pct"],
            "tier1_closure_ratio_ex_vendor_pct": tcb["tier1_closure_ratio_ex_vendor_pct"],
            "ok": tcb["ok"],
            "disk_receipt_parity": tcb_disk_parity,
        },
        "comparator_parity": comp_parity,
        "rust_harness": rust_res,
        "remotes_ok": remotes_ok,
        "sha256sums": sha_res,
        "errors": errors,
        "ok": len(errors) == 0,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="SszMerkleCodeCert end-to-end verifier")
    parser.add_argument("--strict", action="store_true", help="Require Challenge, pin, and disk receipt parity")
    parser.add_argument("--require-no-remotes", action="store_true", help="Fail if git remotes are configured")
    parser.add_argument("--check-sha256", action="store_true", help="Fail-closed SHA256SUMS.txt verification")
    parser.add_argument("--write", default="", help="Optional output JSON path (default read-only)")
    args = parser.parse_args(argv)

    report = verify_all(args.strict, args.require_no_remotes, args.check_sha256)
    payload = json.dumps(report, indent=2) + "\n"
    if args.write:
        out = Path(args.write)
        if not out.is_absolute():
            out = REPO_ROOT / out
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
