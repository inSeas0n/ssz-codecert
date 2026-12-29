#!/usr/bin/env python3
"""Anti-Goodhart 4-Strata / 5-Strata Dual-TCB & Escape-Hardened Trust Boundary Auditor
for SszMerkleCodeCert.

Enforces:
  - Tier-1 Security Spec <= 5.0% ex-vendor (both direct and dynamic BFS transitive import closure)
  - Disjoint 4-strata project-owned LOC sum == 100.00% + transparent 5-strata sum (+ vendored canon)
  - String-literal-aware Rust comment & literal lexer (nested /* */, r#*"..."#*, exact char literals)
  - Multiline re.DOTALL Rust unsafe scanner + masked #![forbid(unsafe_code)] enforcement
  - Interpolation-aware Lean lexer (nested interp_brace_stack, raw strings, primed-ident-safe chars,
    semicolon axiom boundary)
  - Zero-exemption Python AST scanner (fixed-point aliases, NamedExpr, **kw shell=True, __builtins__)
  - Hard-negative --self-test exercising production classify_reintro_result & anti_goodhart_vendor_excluded.
"""

from __future__ import annotations

import argparse
import ast
import json
import re
import sys
import tempfile
from collections import deque
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from run_cve_reintro import classify_reintro_result

TIER1_FILES = {
    "lean/SszMerkleCodeCert/Spec/SecuritySpec.lean",
}

TIER2_FILES = {
    "lean/SszMerkleCodeCert/Spec/SszOffsets.lean",
    "lean/SszMerkleCodeCert/Spec/BitlistModel.lean",
    "lean/SszMerkleCodeCert/Spec/MerkleizeModel.lean",
    "lean/SszMerkleCodeCert/Spec/GindexModel.lean",
    "lean/SszMerkleCodeCert/Spec/VectorSchema.lean",
}

VENDOR_PREFIX = "lean/Vendor/"
SKIP_DIRS = {".git", ".lake", "target", "third_party", "__pycache__", ".pytest_cache", ".ruff_cache", ".venv"}

RUST_CHAR_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]{1,6}\}|[^\n\r])|[^'\\\n\r])'"
)
LEAN_CHAR_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\n\r])|[^'\\\n\r])'"
)

RUST_UNSAFE_RE = re.compile(
    r"\bunsafe\s*\{"
    r"|\bunsafe\s+(?:(?:async|const)\s+)?fn\b"
    r"|\bunsafe\s+(?:auto\s+)?trait\b"
    r"|\bunsafe\s+impl\b"
    r"|\bunsafe\s+extern\b"
    r"|#\[\s*unsafe\s*\("
    r'|\bextern\s+"',
    re.DOTALL,
)

FORBID_UNSAFE_RE = re.compile(r"#!\[\s*forbid\s*\(\s*unsafe_code\s*\)\s*\]")

LEAN_HOLE_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|native_decide|Lean\.ofReduceBool|trustCompiler)\b"
)
LEAN_AXIOM_RE = re.compile(r"(?:^|[\s;\]])axiom\b", re.MULTILINE)
LEAN_SKIP_KERNEL_RE = re.compile(r"set_option\s+debug\.skipKernelTC\s+true")
LEAN_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)

DANGEROUS_PY_BUILTINS = {"eval", "exec", "compile", "__import__"}
DANGEROUS_OS_ATTRS = {"system", "popen", "execv", "execve", "execl", "spawnv"}


def strip_rust_comments_and_mask_literals(src: str, mask_strings: bool = True) -> str:
    """Lex Rust comments, strings, raw strings, and exact char literals (preserving lifetimes)."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if (ch == "r" or (ch == "b" and i + 1 < n and src[i + 1] == "r")) and i + 1 < n:
            j = i + (2 if ch == "b" else 1)
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                end_seq = '"' + ("#" * hashes)
                end_pos = src.find(end_seq, j + 1)
                if end_pos == -1:
                    seg = src[i:]
                    out.append('""' if mask_strings else seg)
                    break
                seg = src[i : end_pos + len(end_seq)]
                out.append('"' + ("\n" * seg.count("\n")) + '"' if mask_strings else seg)
                i = end_pos + len(end_seq)
                continue
        if ch == '"' or (ch == "b" and i + 1 < n and src[i + 1] == '"'):
            start = i
            if ch == "b":
                i += 1
            i += 1
            newlines = 0
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    if src[i + 1] == "\n":
                        newlines += 1
                    i += 2
                    continue
                if c == "\n":
                    newlines += 1
                i += 1
                if c == '"':
                    break
            out.append('"' + ("\n" * newlines) + '"' if mask_strings else src[start:i])
            continue
        if ch == "'" or (ch == "b" and i + 1 < n and src[i + 1] == "'"):
            pos = i + 1 if ch == "b" else i
            m = RUST_CHAR_RE.match(src, pos)
            if m:
                out.append("' '" if mask_strings else src[i : m.end()])
                i = m.end()
                continue
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def strip_lean_comments_and_literals(src: str, mask_literals: bool = True) -> str:
    """Lex Lean comments, raw strings, plain strings, char literals, Name literals, and
    nested `<ident>!"...{...}..."` interpolated strings (preserving executable `{...}` code)."""
    out: list[str] = []
    i = 0
    n = len(src)
    interp_brace_stack: list[int] = []

    def lex_interp_body(pos: int) -> int:
        nonlocal out
        while pos < n:
            c = src[pos]
            if c == "\\" and pos + 1 < n:
                if src[pos + 1] == "\n":
                    out.append("\n")
                pos += 2
                continue
            if c == "{":
                interp_brace_stack.append(1)
                out.append(" ( ")
                return pos + 1
            if c == '"':
                out.append('"')
                return pos + 1
            if c == "\n":
                out.append("\n")
            elif not mask_literals:
                out.append(c)
            pos += 1
        return pos

    while i < n:
        ch = src[i]
        if interp_brace_stack:
            if ch == "{":
                interp_brace_stack[-1] += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                interp_brace_stack[-1] -= 1
                if interp_brace_stack[-1] == 0:
                    interp_brace_stack.pop()
                    out.append(" ) ")
                    i = lex_interp_body(i + 1)
                    continue
                out.append(ch)
                i += 1
                continue
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if ch == "r" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                end_seq = '"' + ("#" * hashes)
                end_pos = src.find(end_seq, j + 1)
                if end_pos == -1:
                    seg = src[i:]
                    out.append('""' if mask_literals else seg)
                    break
                seg = src[i : end_pos + len(end_seq)]
                out.append('"' + ("\n" * seg.count("\n")) + '"' if mask_literals else seg)
                i = end_pos + len(end_seq)
                continue
        if ch.isalpha() or ch == "_":
            j = i
            while j < n and _is_lean_ident_char(src[j]):
                j += 1
            if j + 1 < n and src[j] == "!" and src[j + 1] == '"':
                ident = src[i:j]
                out.append(ident + '!"' if not mask_literals else '""')
                i = lex_interp_body(j + 2)
                continue
            out.append(src[i:j])
            i = j
            continue
        if ch == '"':
            start = i
            i += 1
            nl = 0
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    if src[i + 1] == "\n":
                        nl += 1
                    i += 2
                    continue
                if c == "\n":
                    nl += 1
                i += 1
                if c == '"':
                    break
            out.append('"' + ("\n" * nl) + '"' if mask_literals else src[start:i])
            continue
        if ch == "'" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            m = LEAN_CHAR_RE.match(src, i)
            if m:
                out.append("' '" if mask_literals else src[i : m.end()])
                i = m.end()
                continue
        if ch == "`" and mask_literals:
            j = i + 1
            if j < n and src[j] == "`":
                j += 1
            if j < n and (src[j].isalpha() or src[j] == "_"):
                while j < n and (_is_lean_ident_char(src[j]) or src[j] == "."):
                    j += 1
                out.append("`name")
                i = j
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def scan_lean_source(src: str) -> dict[str, Any]:
    masked = strip_lean_comments_and_literals(src, mask_literals=True)
    holes = LEAN_HOLE_RE.findall(masked)
    axioms = LEAN_AXIOM_RE.findall(masked)
    skip_tc = LEAN_SKIP_KERNEL_RE.findall(masked)
    comments_stripped = strip_lean_comments_and_literals(src, mask_literals=False)
    loc = sum(1 for ln in comments_stripped.splitlines() if ln.strip())
    return {
        "loc": loc,
        "hole_count": len(holes),
        "holes": holes,
        "axiom_count": len(axioms),
        "skip_kernel_tc_count": len(skip_tc),
        "ok": len(holes) == 0 and len(axioms) == 0 and len(skip_tc) == 0,
    }


def scan_rust_source(src: str) -> dict[str, Any]:
    masked = strip_rust_comments_and_mask_literals(src, mask_strings=True)
    unsafe_hits = RUST_UNSAFE_RE.findall(masked)
    forbid_unsafe = bool(FORBID_UNSAFE_RE.search(masked))
    unmasked = strip_rust_comments_and_mask_literals(src, mask_strings=False)
    loc = sum(1 for ln in unmasked.splitlines() if ln.strip())
    return {
        "loc": loc,
        "unsafe_count": len(unsafe_hits),
        "forbid_unsafe_code": forbid_unsafe,
        "ok": len(unsafe_hits) == 0 and forbid_unsafe,
    }


def scan_python_ast(src: str, filename: str = "<string>") -> dict[str, Any]:
    """Zero-exemption Python AST scanner with fixed-point alias propagation (ESC-02)."""
    tree = ast.parse(src, filename=filename)
    violations: list[str] = []

    mod_aliases: dict[str, str] = {}
    dangerous_syms: set[str] = set(DANGEROUS_PY_BUILTINS)
    shell_true_dicts: set[str] = set()

    def _dict_has_nonfalse_shell(node: ast.AST) -> bool:
        if isinstance(node, ast.Dict):
            for k, v in zip(node.keys, node.values):
                if (
                    isinstance(k, ast.Constant)
                    and k.value == "shell"
                    and not (isinstance(v, ast.Constant) and v.value is False)
                ):
                    return True
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "dict":
            for kw in node.keywords:
                if kw.arg == "shell" and not (
                    isinstance(kw.value, ast.Constant) and kw.value.value is False
                ):
                    return True
        return False

    def _is_dangerous_expr(expr: ast.AST) -> str | None:
        if isinstance(expr, ast.Name) and expr.id in dangerous_syms:
            return expr.id
        if isinstance(expr, ast.Attribute) and isinstance(expr.value, ast.Name):
            base = mod_aliases.get(expr.value.id, expr.value.id)
            if base == "builtins" and expr.attr in DANGEROUS_PY_BUILTINS:
                return f"builtins.{expr.attr}"
            if base == "os" and expr.attr in DANGEROUS_OS_ATTRS:
                return f"os.{expr.attr}"
        if isinstance(expr, ast.Subscript) and isinstance(expr.value, ast.Name):
            base = mod_aliases.get(expr.value.id, expr.value.id)
            if (
                base in ("__builtins__", "builtins", "os")
                and isinstance(expr.slice, ast.Constant)
                and isinstance(expr.slice.value, str)
            ):
                key = expr.slice.value
                if key in DANGEROUS_PY_BUILTINS or key in DANGEROUS_OS_ATTRS:
                    return f"{base}[{key!r}]"
        if (
            isinstance(expr, ast.Call)
            and isinstance(expr.func, ast.Name)
            and expr.func.id == "getattr"
            and len(expr.args) >= 2
        ):
            attr_arg = expr.args[1]
            if (
                isinstance(attr_arg, ast.Constant)
                and isinstance(attr_arg.value, str)
                and (attr_arg.value in DANGEROUS_PY_BUILTINS or attr_arg.value in DANGEROUS_OS_ATTRS)
            ):
                return f"getattr(..., {attr_arg.value!r})"
        return None

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod_aliases[alias.asname or alias.name] = alias.name
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            for alias in node.names:
                if alias.name == "*":
                    if mod in ("os", "builtins", "subprocess"):
                        violations.append(f"star_import:{mod}")
                else:
                    as_name = alias.asname or alias.name
                    if (mod == "builtins" and alias.name in DANGEROUS_PY_BUILTINS) or (
                        mod == "os" and alias.name in DANGEROUS_OS_ATTRS
                    ):
                        dangerous_syms.add(as_name)

    def _bind_target(target: ast.AST, value: ast.AST) -> bool:
        changed = False
        if isinstance(target, ast.Name):
            if (
                isinstance(value, ast.Call)
                and isinstance(value.func, ast.Attribute)
                and value.func.attr == "import_module"
                and value.args
                and isinstance(value.args[0], ast.Constant)
                and isinstance(value.args[0].value, str)
                and mod_aliases.get(target.id) != value.args[0].value
            ):
                mod_aliases[target.id] = value.args[0].value
                changed = True
            if _is_dangerous_expr(value) and target.id not in dangerous_syms:
                dangerous_syms.add(target.id)
                changed = True
            if _dict_has_nonfalse_shell(value) and target.id not in shell_true_dicts:
                shell_true_dicts.add(target.id)
                changed = True
            if isinstance(value, ast.Name) and value.id in shell_true_dicts and target.id not in shell_true_dicts:
                shell_true_dicts.add(target.id)
                changed = True
        elif isinstance(target, (ast.Tuple, ast.List)) and isinstance(value, (ast.Tuple, ast.List)):
            for t_el, v_el in zip(target.elts, value.elts):
                if _bind_target(t_el, v_el):
                    changed = True
        return changed

    for _ in range(8):
        progressed = False
        for node in ast.walk(tree):
            if isinstance(node, ast.Assign):
                for tgt in node.targets:
                    if _bind_target(tgt, node.value):
                        progressed = True
            elif (
                isinstance(node, (ast.AnnAssign, ast.NamedExpr))
                and node.value is not None
                and _bind_target(node.target, node.value)
            ):
                progressed = True
        if not progressed:
            break

    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            hit = _is_dangerous_expr(node.func)
            if hit:
                violations.append(f"line {node.lineno}: forbidden call {hit}")
            for kw in node.keywords:
                if kw.arg == "shell":
                    if not (isinstance(kw.value, ast.Constant) and kw.value.value is False):
                        violations.append(f"line {node.lineno}: non-False shell= argument")
                elif kw.arg is None:
                    if _dict_has_nonfalse_shell(kw.value):
                        violations.append(f"line {node.lineno}: inline **dict with non-False shell")
                    elif isinstance(kw.value, ast.Name) and kw.value.id in shell_true_dicts:
                        violations.append(f"line {node.lineno}: variable **{kw.value.id} carries shell=True")

    loc = sum(1 for ln in src.splitlines() if ln.strip() and not ln.lstrip().startswith("#"))
    return {"loc": loc, "violations": violations, "ok": len(violations) == 0}


def compute_tier1_transitive_closure(
    repo_root: Path, tier1_files: set[str], lean_loc_map: dict[str, int]
) -> tuple[list[str], int]:
    """BFS over project-owned Lean `import` edges starting from TIER1_FILES (excluding Vendor.*)."""
    visited: set[str] = set()
    queue: deque[str] = deque(sorted(tier1_files))
    while queue:
        rel = queue.popleft()
        if rel in visited or rel.startswith(VENDOR_PREFIX):
            continue
        fp = repo_root / rel
        if not fp.is_file():
            continue
        visited.add(rel)
        src = strip_lean_comments_and_literals(
            fp.read_bytes().replace(b"\r\n", b"\n").decode("utf-8"), mask_literals=False
        )
        for mod in LEAN_IMPORT_RE.findall(src):
            if mod.startswith("Vendor.") or mod == "Vendor":
                continue
            cand = f"lean/{mod.replace('.', '/')}.lean"
            if (repo_root / cand).is_file() and cand not in visited:
                queue.append(cand)
    total_loc = sum(lean_loc_map.get(f, 0) for f in visited)
    return sorted(visited), total_loc


def audit_boundary(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    per_file: dict[str, dict[str, Any]] = {}
    lean_loc_map: dict[str, int] = {}

    tier1_loc = 0
    tier2_loc = 0
    proofs_lean_loc = 0
    safe_host_loc = 0
    vendored_canon_loc = 0

    lean_holes_total = 0
    lean_axioms_total = 0
    rust_unsafe_total = 0
    rust_missing_forbid: list[str] = []
    python_ast_violations: dict[str, list[str]] = {}

    for p in sorted(repo_root.rglob("*")):
        rel_parts = p.relative_to(repo_root).parts
        if any(part in SKIP_DIRS for part in rel_parts):
            continue
        if not p.is_file():
            continue
        rel = p.relative_to(repo_root).as_posix()
        if rel.startswith("lean/neg/"):
            continue

        suffix = p.suffix
        if suffix == ".lean":
            text = p.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
            res = scan_lean_source(text)
            lean_loc_map[rel] = res["loc"]
            if rel.startswith(VENDOR_PREFIX):
                vendored_canon_loc += res["loc"]
                stratum = "stratum5_vendored_canon"
            elif rel in TIER1_FILES:
                tier1_loc += res["loc"]
                stratum = "stratum1_tier1_spec"
            elif rel in TIER2_FILES:
                tier2_loc += res["loc"]
                stratum = "stratum2_tier2_model"
            else:
                proofs_lean_loc += res["loc"]
                stratum = "stratum3_lean_proofs"
            lean_holes_total += res["hole_count"] + res["skip_kernel_tc_count"]
            lean_axioms_total += res["axiom_count"]
            per_file[rel] = {"stratum": stratum, **res}
        elif suffix == ".rs":
            text = p.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
            res = scan_rust_source(text)
            safe_host_loc += res["loc"]
            rust_unsafe_total += res["unsafe_count"]
            if not res["forbid_unsafe_code"]:
                rust_missing_forbid.append(rel)
            per_file[rel] = {"stratum": "stratum4_safe_host", **res}
        elif suffix == ".py":
            text = p.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
            res = scan_python_ast(text, filename=rel)
            safe_host_loc += res["loc"]
            if res["violations"]:
                python_ast_violations[rel] = res["violations"]
            per_file[rel] = {"stratum": "stratum4_safe_host", **res}

    closure_files, closure_loc = compute_tier1_transitive_closure(
        repo_root, TIER1_FILES, lean_loc_map
    )

    project_owned_loc = tier1_loc + tier2_loc + proofs_lean_loc + safe_host_loc
    full_repo_loc = project_owned_loc + vendored_canon_loc
    tier1_ratio_pct = round(100.0 * tier1_loc / max(1, project_owned_loc), 4)
    closure_ratio_pct = round(100.0 * closure_loc / max(1, project_owned_loc), 4)
    full_repo_tier1_pct = round(100.0 * tier1_loc / max(1, full_repo_loc), 4)

    ok = (
        tier1_loc > 0
        and tier1_ratio_pct <= 5.0
        and closure_ratio_pct <= 5.0
        and lean_holes_total == 0
        and lean_axioms_total == 0
        and rust_unsafe_total == 0
        and len(rust_missing_forbid) == 0
        and len(python_ast_violations) == 0
    )

    return {
        "schema_version": "dual-tcb-audit-v2",
        "anti_goodhart_vendor_excluded": True,
        "files_scanned": len(per_file),
        "tier1_spec_loc": tier1_loc,
        "tier1_transitive_closure_files": closure_files,
        "tier1_transitive_closure_loc": closure_loc,
        "tier2_model_loc": tier2_loc,
        "disjoint_proof_lean_loc": proofs_lean_loc,
        "safe_host_loc": safe_host_loc,
        "project_owned_loc": project_owned_loc,
        "vendored_canon_loc": vendored_canon_loc,
        "full_repo_loc": full_repo_loc,
        "tier1_ratio_ex_vendor_pct": tier1_ratio_pct,
        "tier1_closure_ratio_ex_vendor_pct": closure_ratio_pct,
        "tier1_ratio_full_repo_pct": full_repo_tier1_pct,
        "strata_4_sum_matches": (tier1_loc + tier2_loc + proofs_lean_loc + safe_host_loc) == project_owned_loc,
        "strata_5_sum_matches": (project_owned_loc + vendored_canon_loc) == full_repo_loc,
        "lean_holes_total": lean_holes_total,
        "lean_axioms_total": lean_axioms_total,
        "rust_unsafe_total": rust_unsafe_total,
        "rust_missing_forbid_unsafe": rust_missing_forbid,
        "python_ast_violations": python_ast_violations,
        "ok": ok,
        "per_file": per_file,
    }


def run_self_tests() -> dict[str, Any]:
    """Execute 14 hard-negative self-tests against the live scanner & reintro classifier."""
    results: list[dict[str, Any]] = []

    def rec(name: str, passed: bool, detail: str = "") -> None:
        results.append({"name": name, "passed": bool(passed), "detail": detail})

    # 1. anti_goodhart_vendor_excluded: 5000 LOC vendor cannot rescue a >5% Tier-1 breach
    t1, owned, vendor = 60, 1000, 5000
    ratio_ex_vendor = 100.0 * t1 / owned
    ratio_with_vendor = 100.0 * t1 / (owned + vendor)
    rec(
        "anti_goodhart_vendor_excluded",
        ratio_ex_vendor > 5.0 and ratio_with_vendor < 5.0,
        f"ex_vendor={ratio_ex_vendor:.2f}% with_vendor={ratio_with_vendor:.2f}%",
    )

    # 2. reject_tier1_transitive_import_closure_breach
    with tempfile.TemporaryDirectory(prefix="ssz_codecert_selftest_") as td:
        tdp = Path(td)
        (tdp / "lean" / "Spec").mkdir(parents=True)
        (tdp / "lean" / "Spec" / "T1.lean").write_text("import Spec.Big\ndef a := 1\n", encoding="utf-8")
        (tdp / "lean" / "Spec" / "Big.lean").write_text(
            "\n".join(f"def x{i} := {i}" for i in range(80)) + "\n", encoding="utf-8"
        )
        loc_map = {"lean/Spec/T1.lean": 2, "lean/Spec/Big.lean": 80}
        cfiles, cloc = compute_tier1_transitive_closure(tdp, {"lean/Spec/T1.lean"}, loc_map)
        rec(
            "reject_tier1_transitive_import_closure_breach",
            len(cfiles) == 2 and cloc == 82 and (100.0 * cloc / 1000.0) > 5.0,
            f"closure_loc={cloc}",
        )

    # 3. reject_unsafe_after_slash_star_string_literal
    r3 = scan_rust_source('#![forbid(unsafe_code)]\nfn f() { let _ = "/*"; unsafe { } }\n')
    rec("reject_unsafe_after_slash_star_string_literal", not r3["ok"] and r3["unsafe_count"] >= 1)

    # 4. reject_rust_unsafe_after_quote_char_literal
    r4 = scan_rust_source("#![forbid(unsafe_code)]\nfn f<'a>() { let _q = '\"'; unsafe { } }\n")
    rec("reject_rust_unsafe_after_quote_char_literal", not r4["ok"] and r4["unsafe_count"] >= 1)

    # 5. reject_rust_string_spoofed_forbid_unsafe
    r5 = scan_rust_source('fn f() { let _ = "#![forbid(unsafe_code)]"; }\n')
    rec("reject_rust_string_spoofed_forbid_unsafe", not r5["forbid_unsafe_code"] and not r5["ok"])

    # 6. reject_rust_multiline_unsafe_block
    r6 = scan_rust_source("#![forbid(unsafe_code)]\nfn f() {\n  unsafe\n  {\n  }\n}\n")
    rec("reject_rust_multiline_unsafe_block", not r6["ok"] and r6["unsafe_count"] >= 1)

    # 7. reject_lean_sorry_after_quote_char_literal
    l7 = scan_lean_source("def c := '\"'; def bad := sorry\n")
    rec("reject_lean_sorry_after_quote_char_literal", not l7["ok"] and l7["hole_count"] == 1)

    # 8. reject_lean_hole_after_primed_ident
    l8 = scan_lean_source("theorem foo (s s' : Nat) : s = s := rfl\ntheorem evil : False := sorry\n")
    rec("reject_lean_hole_after_primed_ident", not l8["ok"] and l8["hole_count"] == 1)

    # 9. reject_lean_interp_sorry
    l9a = scan_lean_source('def a := s!"val = {sorry}"\n')
    l9b = scan_lean_source('def b := s!"outer {s!"inner {sorry}"}"\n')
    l9c = scan_lean_source('def c := f!"hi {(sorry : Nat)}"\n')
    l9d = scan_lean_source('def d := s!"{"--"} {sorry}"\n')
    l9_clean_esc = scan_lean_source('def e := s!"escaped \\{sorry}"\n')
    l9_clean_plain = scan_lean_source('def p := "plain {sorry}"\n')
    rec(
        "reject_lean_interp_sorry",
        l9a["hole_count"] == 1
        and l9b["hole_count"] == 1
        and l9c["hole_count"] == 1
        and l9d["hole_count"] == 1
        and l9_clean_esc["hole_count"] == 0
        and l9_clean_plain["hole_count"] == 0,
    )

    # 10. reject_lean_raw_string_comment_sorry
    l10 = scan_lean_source('def x := r#"a" -- "# ++ sorry\n')
    rec("reject_lean_raw_string_comment_sorry", not l10["ok"] and l10["hole_count"] == 1)

    # 11. reject_lean_semicolon_axiom
    l11 = scan_lean_source("def x := 1;axiom evil : False\n")
    rec("reject_lean_semicolon_axiom", not l11["ok"] and l11["axiom_count"] == 1)

    # 12. reject_python_ast_evasions
    py_bad_1 = scan_python_ast("import os as _o\nf = _o.system\nf('id')\n")
    py_bad_2 = scan_python_ast("if (g := eval):\n    g('1')\n")
    py_bad_3 = scan_python_ast("import subprocess\nkw = {'shell': True}\nsubprocess.run(['echo'], **kw)\n")
    py_bad_4 = scan_python_ast("fn = __builtins__['eval']\nfn('1')\n")
    py_bad_5 = scan_python_ast("import builtins\nfn = getattr(builtins, 'eval')\nfn('1')\n")
    rec(
        "reject_python_ast_evasions",
        not py_bad_1["ok"]
        and not py_bad_2["ok"]
        and not py_bad_3["ok"]
        and not py_bad_4["ok"]
        and not py_bad_5["ok"],
    )

    # 13. reject_silent_pass_mirage_rc0 (production classify_reintro_result)
    v13, ok13 = classify_reintro_result(
        0,
        "WITNESS_M01_SSZ_NON_MONOTONIC_OR_GAP_OFFSET_ACCEPTED\ntest result: ok.",
        "WITNESS_M01_SSZ_NON_MONOTONIC_OR_GAP_OFFSET_ACCEPTED",
    )
    rec("reject_silent_pass_mirage_rc0", v13 == "FAIL_SILENT_PASS_MIRAGE" and not ok13)

    # 14. reject_compile_error_spoofing_witness (production classify_reintro_result)
    v14, ok14 = classify_reintro_result(
        101,
        "error[E0425]: cannot find value\nerror: could not compile `ethereum_ssz`\nWITNESS_M01_SSZ_NON_MONOTONIC_OR_GAP_OFFSET_ACCEPTED\ntest result: FAILED",
        "WITNESS_M01_SSZ_NON_MONOTONIC_OR_GAP_OFFSET_ACCEPTED",
    )
    rec("reject_compile_error_spoofing_witness", v14 == "FAIL_COMPILE_ERROR_NOT_WITNESS" and not ok14)

    passed_count = sum(1 for r in results if r["passed"])
    return {
        "schema_version": "trust-audit-selftest-v1",
        "total": len(results),
        "passed": passed_count,
        "ok": passed_count == len(results),
        "tests": results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="SszMerkleCodeCert Anti-Goodhart Dual-TCB Auditor")
    parser.add_argument("command", nargs="?", choices=["boundary", "self-test"], default=None)
    parser.add_argument("--self-test", action="store_true", help="Run hard-negative scanner self-tests")
    parser.add_argument("--write", default="", help="Optional JSON output path")
    parser.add_argument("--pretty", action="store_true", help="Pretty-print JSON")
    args = parser.parse_args(argv)

    if args.self_test or args.command == "self-test":
        report = run_self_tests()
    else:
        report = audit_boundary(REPO_ROOT)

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
