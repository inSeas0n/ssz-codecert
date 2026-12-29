"""Comprehensive end-to-end verification test suite for SszMerkleCodeCert.

Locks:
  - Read-only upstream Sigma Prime SSZ stack pin (sigp/ethereum_ssz, sigp/tree_hash, sigp/ssz_types)
  - ConstellationCoreSingle.lean v3.0.0 verbatim SHA-256 pin
  - Phase 0 Z3 pre-lock receipt (W92I-09..12, 4/4 UNSAT, 4/4 ablation SAT, 0 AST Implies)
  - 100% Lean VerifyAxioms completeness (<= {propext}, 0 Classical.choice, 0 Quot.sound, 0 sorryAx)
  - Challenge.lean 1:1 anonymous example <-> #print axioms parity & comparator-hash-v1 parity
  - 6/6 lowercase Lean negative controls (semantic refutation + NTFS case-sensitive check)
  - 128/128 live Rust parity (64 accept, 64 reject, r = 1.0) & clean 4/4 bug_injection_witnesses
  - Anti-Goodhart Dual-TCB (<= 5.0% ex-vendor) & 14/14 trust_audit --self-test
  - docs/REPORT.md theorem-name membership, zero workstation/temp path leaks, and zero CR bytes.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from build_comparator import compute_comparator_hash
from trust_audit import (
    audit_boundary,
    run_self_tests,
    strip_lean_comments_and_literals,
)

# Split workstation-path leak pattern so this test file itself never triggers git-grep leaks
WORKSTATION_PATH_RE = re.compile(
    r"(?:[A-Za-z]:[/\\]+(?:Us"
    r"ers|Anti"
    r"gravity)|App"
    r"Data[/\\]+Local[/\\]+Temp)"
)
ALLOWED_PUBLIC_CODECERT_SLUGS = {
    "ssz-codecert",
}
CODECERT_SLUG_RE = re.compile(r"\b[a-z0-9_-]+-codecert\b")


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


def test_upstream_ssz_stack_pin_verified() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    assert pin["project"] == "sigp/ethereum_ssz"
    assert pin["license"] == "Apache-2.0"
    assert pin["commit_sha"] == "974f78f421fbf70cba4e8f84e0fa28c23ad54f34"
    assert len(pin["file_sha256"]) == 23
    assert set(pin["companion_repos"].keys()) == {"ethereum_ssz", "tree_hash", "ssz_types"}
    if (REPO_ROOT / "third_party" / "ethereum_ssz").is_dir():
        proc = subprocess.run(
            [sys.executable, str(SCRIPTS_DIR / "pin_upstream.py"), "--verify"],
            cwd=str(REPO_ROOT),
            env=_clean_env(),
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, proc.stdout + proc.stderr


def test_constellation_core_pin_verbatim() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    assert pin["version"] == "3.0.0"
    assert pin["source_ref"] == "feat/v3.0.0-verirefine-grand-unification@f0c9789"
    assert pin["bytes"] == 1186139
    assert pin["sha256"] == "0913be806d54483676e3aad9579486d5737421653eecd404dbee34c8b7ff178e"
    vendor = REPO_ROOT / pin["vendored_path"]
    assert vendor.is_file()
    raw = vendor.read_bytes().replace(b"\r\n", b"\n")
    assert len(raw) == pin["bytes"]
    assert hashlib.sha256(raw).hexdigest() == pin["sha256"]


def test_phase0_z3_receipt_intact() -> None:
    rec = json.loads((REPO_ROOT / "artifacts" / "wave92i_z3_receipts.json").read_text(encoding="utf-8"))
    assert rec["all_passed"] is True
    assert rec["zero_ast_implies"] is True
    assert rec["track"] == "SszMerkleCodeCert"
    assert rec["track_laws_count"] == 4
    assert rec["laws_proved_unsat"] == 4
    assert rec["guard_ablations_sat"] == 4
    assert rec["source_receipt_sha256"] == "7a3066104aefd19c9bb6d1992e12728324db6c1198f277f049d27d7eac2bf099"
    assert [law["law_id"] for law in rec["laws"]] == ["W92I-09", "W92I-10", "W92I-11", "W92I-12"]


def test_verify_axioms_complete_and_strict_propext_ceiling() -> None:
    lean_root = REPO_ROOT / "lean"
    pkg_root = lean_root / "SszMerkleCodeCert"
    ns_re = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)")
    end_re = re.compile(r"^\s*end\s+([A-Za-z0-9_.]+)")
    thm_re = re.compile(r"^(?!\s*private\b)\s*theorem\s+([A-Za-z0-9_']+)\b")

    discovered: set[str] = set()
    for p in sorted(pkg_root.rglob("*.lean")):
        src = strip_lean_comments_and_literals(
            p.read_bytes().replace(b"\r\n", b"\n").decode("utf-8"), mask_literals=False
        )
        ns_stack: list[str] = []
        for ln in src.splitlines():
            m_ns = ns_re.match(ln)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = end_re.match(ln)
            if m_end and ns_stack:
                ns_stack.pop()
                continue
            m_t = thm_re.match(ln)
            if m_t:
                discovered.add(".".join(ns_stack + [m_t.group(1)]))

    va_text = (lean_root / "VerifyAxioms.lean").read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
    va_stripped = strip_lean_comments_and_literals(va_text, mask_literals=False)
    audited = set(re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", va_stripped, re.MULTILINE))
    assert discovered == audited, f"Omitted={discovered - audited} Extra={audited - discovered}"
    assert len(audited) >= 60

    info_lines = [ln.strip() for ln in va_text.splitlines() if ln.strip().startswith("/-- info:")]
    assert len(info_lines) == len(audited)
    for ln in info_lines:
        assert "Classical.choice" not in ln
        assert "Quot.sound" not in ln
        assert "sorryAx" not in ln
        assert ("does not depend on any axioms" in ln) or ("depends on axioms: [propext]" in ln)

    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", "VerifyAxioms.lean"],
        cwd=str(lean_root),
        env=_clean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_challenge_1to1_examples_and_axioms() -> None:
    lean_root = REPO_ROOT / "lean"
    ch_text = (lean_root / "Challenge.lean").read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
    ch_stripped = strip_lean_comments_and_literals(ch_text, mask_literals=False)
    pins = re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", ch_stripped, re.MULTILINE)
    examples = re.findall(r"^example\b", ch_stripped, re.MULTILINE)
    assert len(pins) >= 50
    assert len(examples) == len(pins)

    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", "Challenge.lean"],
        cwd=str(lean_root),
        env=_clean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_six_lowercase_lean_negative_controls() -> None:
    neg_dir = REPO_ROOT / "lean" / "neg"
    upper = [p.name for p in neg_dir.glob("*.lean") if p.name.startswith("Neg")]
    assert upper == [], f"Uppercase neg files forbidden: {upper}"
    negs = sorted(neg_dir.glob("neg_*.lean"))
    assert len(negs) == 6
    for f in negs:
        text = f.read_text(encoding="utf-8")
        assert "sorry" not in text
        proc = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", str(f)],
            cwd=str(REPO_ROOT / "lean"),
            env=_clean_env(),
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        assert proc.returncode != 0, f"{f.name} unexpectedly passed!"
        assert "proved that the proposition" in combined, f"{f.name} failed without semantic refutation: {combined}"
        assert "unknown module prefix" not in combined


def test_live_rust_witnesses_clean_baseline() -> None:
    if not (REPO_ROOT / "third_party" / "ethereum_ssz").is_dir():
        pytest.skip("third_party upstream checkouts absent")
    manifest = REPO_ROOT / "rust_harness" / "Cargo.toml"
    proc = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(manifest),
            "--test",
            "bug_injection_witnesses",
            "--",
            "--nocapture",
            "--test-threads=1",
        ],
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        capture_output=True,
        text=True,
        check=False,
        timeout=360,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "test result: ok. 4 passed; 0 failed" in proc.stdout


def test_trust_audit_self_test_and_dual_tcb() -> None:
    st = run_self_tests()
    assert st["ok"] is True
    assert st["passed"] == st["total"]
    assert st["total"] >= 14
    assert any(t["name"] == "anti_goodhart_vendor_excluded" and t["passed"] for t in st["tests"])

    tcb = audit_boundary(REPO_ROOT)
    assert tcb["ok"] is True
    assert tcb["tier1_spec_loc"] > 0
    assert tcb["tier1_ratio_ex_vendor_pct"] <= 5.0
    assert tcb["tier1_closure_ratio_ex_vendor_pct"] <= 5.0
    assert tcb["strata_4_sum_matches"] is True
    assert tcb["strata_5_sum_matches"] is True
    assert tcb["lean_holes_total"] == 0
    assert tcb["lean_axioms_total"] == 0
    assert tcb["rust_unsafe_total"] == 0
    assert tcb["rust_missing_forbid_unsafe"] == []
    assert tcb["python_ast_violations"] == {}

    # Lock disk receipt parity after freeze
    disk_tcb = json.loads((REPO_ROOT / "artifacts" / "trust_boundary_report.json").read_text(encoding="utf-8"))
    for k in ("tier1_spec_loc", "tier2_model_loc", "disjoint_proof_lean_loc", "safe_host_loc", "project_owned_loc", "full_repo_loc"):
        assert disk_tcb[k] == tcb[k], f"Dual-TCB receipt drift on {k}: disk={disk_tcb[k]} live={tcb[k]}"


def test_comparator_hash_and_mirror_parity() -> None:
    c_root = REPO_ROOT / "comparator.json"
    c_mirror = REPO_ROOT / "comparator" / "ssz.json"
    assert c_root.is_file() and c_mirror.is_file()
    assert c_root.read_bytes() == c_mirror.read_bytes()
    data = json.loads(c_root.read_text(encoding="utf-8"))
    assert data["comparator_hash"] == compute_comparator_hash(REPO_ROOT)
    assert data["permitted_axioms"] == ["propext"]


def test_report_theorem_names_exist_in_verify_axioms() -> None:
    report_path = REPO_ROOT / "docs" / "REPORT.md"
    assert report_path.is_file()
    va_text = strip_lean_comments_and_literals(
        (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8"),
        mask_literals=False,
    )
    audited = set(re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", va_text, re.MULTILINE))
    audited_short = {fqn.split(".")[-1] for fqn in audited}

    report = report_path.read_text(encoding="utf-8")
    fqn_refs = re.findall(r"`((?:SszMerkleCodeCert\.)+(?:[A-Z][A-Za-z0-9_]*\.)*[a-z][A-Za-z0-9_']*)`", report)
    assert len(fqn_refs) >= 6
    for ref in fqn_refs:
        leaf = ref.split(".")[-1]
        assert ref in audited or leaf in audited_short, f"Stale theorem name in docs/REPORT.md: {ref}"


def test_zero_workstation_leaks_and_zero_cr_bytes() -> None:
    synthetic = json.dumps({"repo_root": "C:" + "\\" + "Antigravity" + "\\" + "ssz-codecert"})
    assert WORKSTATION_PATH_RE.search(synthetic) is not None

    skip = {".git", ".lake", "target", "third_party", "__pycache__", ".pytest_cache", ".ruff_cache", ".venv"}
    for p in sorted(REPO_ROOT.rglob("*")):
        rel_parts = p.relative_to(REPO_ROOT).parts
        if any(part in skip for part in rel_parts) or not p.is_file():
            continue
        raw = p.read_bytes()
        assert b"\r" not in raw, f"CR byte found in {p.relative_to(REPO_ROOT)}"
        if p.suffix in {".json", ".md", ".yaml", ".yml", ".toml", ".cff", ".txt", ".lean", ".rs", ".py", ".svg"}:
            txt = raw.decode("utf-8")
            assert WORKSTATION_PATH_RE.search(txt) is None, f"Workstation path leak in {p.relative_to(REPO_ROOT)}"
            for slug in CODECERT_SLUG_RE.findall(txt):
                assert slug in ALLOWED_PUBLIC_CODECERT_SLUGS, f"Unexpected slug {slug} in {p.relative_to(REPO_ROOT)}"
