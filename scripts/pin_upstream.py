#!/usr/bin/env python3
"""Read-only upstream pin and LF-canonical SHA-256 verifier for Sigma Prime's Ethereum SSZ stack.

Pins the three mutually linked Apache-2.0 Sigma Prime Lighthouse crates:
  - sigp/ethereum_ssz (ssz + ssz_derive)
  - sigp/tree_hash (tree_hash + tree_hash_derive)
  - sigp/ssz_types (VariableList, FixedVector, BitList/BitVector re-exports)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
PIN_PATH = REPO_ROOT / "artifacts" / "upstream_pin.json"

UPSTREAM_REPOS: dict[str, dict[str, Any]] = {
    "ethereum_ssz": {
        "project": "sigp/ethereum_ssz",
        "upstream_url": "https://github.com/sigp/ethereum_ssz.git",
        "branch": "main",
        "license": "Apache-2.0",
        "cargo_toml": "Cargo.toml",
        "files": [
            "Cargo.toml",
            "ssz/Cargo.toml",
            "ssz/src/lib.rs",
            "ssz/src/decode.rs",
            "ssz/src/decode/impls.rs",
            "ssz/src/decode/try_from_iter.rs",
            "ssz/src/encode.rs",
            "ssz/src/encode/impls.rs",
            "ssz/src/bitfield.rs",
            "ssz/src/bitfield/progressive.rs",
            "ssz/src/union_selector.rs",
        ],
    },
    "tree_hash": {
        "project": "sigp/tree_hash",
        "upstream_url": "https://github.com/sigp/tree_hash.git",
        "branch": "main",
        "license": "Apache-2.0",
        "cargo_toml": "Cargo.toml",
        "files": [
            "Cargo.toml",
            "tree_hash/Cargo.toml",
            "tree_hash/src/lib.rs",
            "tree_hash/src/merkle_hasher.rs",
            "tree_hash/src/merkleize_padded.rs",
            "tree_hash/src/merkleize_standard.rs",
            "tree_hash/src/impls.rs",
        ],
    },
    "ssz_types": {
        "project": "sigp/ssz_types",
        "upstream_url": "https://github.com/sigp/ssz_types.git",
        "branch": "main",
        "license": "Apache-2.0",
        "cargo_toml": "Cargo.toml",
        "files": [
            "Cargo.toml",
            "src/lib.rs",
            "src/variable_list.rs",
            "src/fixed_vector.rs",
            "src/tree_hash.rs",
        ],
    },
}


def lf_sha256(path: Path) -> str:
    data = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def _parse_crate_version(cargo_toml: Path) -> str:
    for ln in cargo_toml.read_text(encoding="utf-8").splitlines():
        s = ln.strip()
        if s.startswith("version ="):
            return s.split("=", 1)[1].strip().strip('"')
    return "unknown"


def ensure_clone(name: str, cfg: dict[str, Any], commit: str | None = None) -> str:
    target = REPO_ROOT / "third_party" / name
    if not target.exists():
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            [
                "git",
                "-c",
                "http.sslBackend=openssl",
                "clone",
                "--depth",
                "1",
                cfg["upstream_url"],
                str(target),
            ],
            check=True,
        )
        subprocess.run(
            ["git", "-C", str(target), "config", "http.sslBackend", "openssl"],
            check=True,
        )
    if commit:
        head = subprocess.check_output(
            ["git", "-C", str(target), "rev-parse", "HEAD"], text=True
        ).strip()
        if head != commit:
            subprocess.run(
                ["git", "-C", str(target), "fetch", "--depth", "1", "origin", commit],
                check=True,
            )
            subprocess.run(
                ["git", "-C", str(target), "checkout", "--detach", commit],
                check=True,
            )
    return subprocess.check_output(
        ["git", "-C", str(target), "rev-parse", "HEAD"], text=True
    ).strip()


def compute_pin_record() -> dict[str, Any]:
    repos_out: dict[str, Any] = {}
    combined_file_sha256: dict[str, str] = {}

    for name, cfg in UPSTREAM_REPOS.items():
        up_dir = REPO_ROOT / "third_party" / name
        commit_sha = subprocess.check_output(
            ["git", "-C", str(up_dir), "rev-parse", "HEAD"], text=True
        ).strip()
        commit_date = subprocess.check_output(
            ["git", "-C", str(up_dir), "show", "-s", "--format=%cI", "HEAD"], text=True
        ).strip()
        branch = subprocess.check_output(
            ["git", "-C", str(up_dir), "rev-parse", "--abbrev-ref", "HEAD"], text=True
        ).strip()
        version = _parse_crate_version(up_dir / cfg["cargo_toml"])

        per_repo_sha: dict[str, str] = {}
        missing: list[str] = []
        for rel in cfg["files"]:
            fp = up_dir / rel
            if not fp.is_file():
                missing.append(f"{name}/{rel}")
                continue
            dig = lf_sha256(fp)
            per_repo_sha[rel] = dig
            combined_file_sha256[f"{name}/{rel}"] = dig
        if missing:
            raise FileNotFoundError(f"Missing upstream files: {missing}")

        repos_out[name] = {
            "project": cfg["project"],
            "upstream_url": cfg["upstream_url"],
            "branch": branch,
            "commit_sha": commit_sha,
            "commit_date": commit_date,
            "crate_version": version,
            "license": cfg["license"],
            "files": list(per_repo_sha.keys()),
            "file_sha256": per_repo_sha,
        }

    primary = repos_out["ethereum_ssz"]
    return {
        "schema_version": "upstream-pin-v1",
        "project": primary["project"],
        "upstream_url": primary["upstream_url"],
        "branch": primary["branch"],
        "commit_sha": primary["commit_sha"],
        "commit_date": primary["commit_date"],
        "crate_version": primary["crate_version"],
        "license": primary["license"],
        "hash_normalization": "lf-canonical-sha256",
        "workspace_crates": {
            "ethereum_ssz": repos_out["ethereum_ssz"]["crate_version"],
            "tree_hash": repos_out["tree_hash"]["crate_version"],
            "ssz_types": repos_out["ssz_types"]["crate_version"],
        },
        "companion_repos": repos_out,
        "files": list(combined_file_sha256.keys()),
        "file_sha256": combined_file_sha256,
    }


def verify_pin() -> tuple[bool, dict[str, Any]]:
    if not PIN_PATH.is_file():
        return False, {"ok": False, "error": "MISSING_UPSTREAM_PIN_JSON"}
    expected = json.loads(PIN_PATH.read_text(encoding="utf-8"))
    mismatches: list[dict[str, str]] = []
    repo_reports: dict[str, Any] = {}
    all_clean = True
    all_sha_match = True

    for name, exp_repo in expected["companion_repos"].items():
        up_dir = REPO_ROOT / "third_party" / name
        if not up_dir.is_dir():
            return False, {"ok": False, "error": f"MISSING_THIRD_PARTY_CHECKOUT:{name}"}
        actual_sha = subprocess.check_output(
            ["git", "-C", str(up_dir), "rev-parse", "HEAD"], text=True
        ).strip()
        dirty = subprocess.check_output(
            ["git", "-C", str(up_dir), "status", "--porcelain"], text=True
        ).strip()
        if actual_sha != exp_repo["commit_sha"]:
            all_sha_match = False
        if dirty != "":
            all_clean = False
        for rel, exp_dig in exp_repo["file_sha256"].items():
            fp = up_dir / rel
            if not fp.is_file():
                mismatches.append({"file": f"{name}/{rel}", "error": "MISSING"})
                continue
            got = lf_sha256(fp)
            if got != exp_dig:
                mismatches.append({"file": f"{name}/{rel}", "expected": exp_dig, "actual": got})
        repo_reports[name] = {
            "commit_sha": actual_sha,
            "expected_commit_sha": exp_repo["commit_sha"],
            "clean": dirty == "",
            "files": len(exp_repo["file_sha256"]),
        }

    total_files = sum(len(cfg["files"]) for cfg in UPSTREAM_REPOS.values())
    ok = (
        all_sha_match
        and all_clean
        and len(mismatches) == 0
        and len(expected["file_sha256"]) == total_files
    )
    return ok, {
        "ok": ok,
        "project": expected["project"],
        "commit_sha": expected["commit_sha"],
        "upstream_clean": all_clean,
        "verified_files": len(expected["file_sha256"]) - len(mismatches),
        "total_files": len(expected["file_sha256"]),
        "repos": repo_reports,
        "mismatches": mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pin or verify Sigma Prime SSZ stack read-only checkouts")
    parser.add_argument("--pin", action="store_true", help="Clone (if absent) and write artifacts/upstream_pin.json")
    parser.add_argument("--verify", action="store_true", help="Verify third_party/* against artifacts/upstream_pin.json")
    args = parser.parse_args(argv)

    if args.pin:
        for name, cfg in UPSTREAM_REPOS.items():
            ensure_clone(name, cfg)
        rec = compute_pin_record()
        PIN_PATH.parent.mkdir(parents=True, exist_ok=True)
        PIN_PATH.write_text(json.dumps(rec, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(json.dumps(rec, indent=2))
        return 0

    if args.verify:
        ok, report = verify_pin()
        print(json.dumps(report, indent=2))
        return 0 if ok else 1

    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
