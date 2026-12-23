#!/usr/bin/env python3
"""Automated repository audit for charp-self-affine-fourier.

Checks:
  1. Static banned-token scan across all Lean 4 source files (ignoring comments/strings).
  2. LaTeX balanced braces/environments and 100% label/ref/cite/bibitem closure.
  3. Markdown rendering hygiene (zero accidental bare half-width tilde `~` outside code).
  4. Zero local-path or personal-username privacy leaks across all tracked text files.
  5. (Unless --static-only) Live `lake build` + `#print axioms` audit confirming every
     exported theorem uses exclusively standard foundational axioms
     {propext, Classical.choice, Quot.sound}.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
PAPER_TEX = ROOT / "paper" / "main.tex"
PAPER_MD = ROOT / "paper" / "charp_self_affine_fourier.md"
README_MD = ROOT / "README.md"

BANNED_LEAN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"^\s*axiom\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"@\[extern",
    r"\bnative_decide\b",
    r"\bofReduceBool\b",
    r"\bofReduceNat\b",
    r"\btrustCompiler\b",
    r"^\s*partial\b",
    r"^\s*opaque\b",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean block comments `/- ... -/`, line comments `-- ...`, and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            elif src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            in_str = True
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def audit_lean_static() -> list[str]:
    errors: list[str] = []
    lean_files = sorted(LEAN_DIR.glob("*.lean")) + sorted((LEAN_DIR / "CharpSelfAffine").glob("*.lean"))
    if not lean_files:
        return ["No Lean source files found under lean/"]
    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for pat in BANNED_LEAN_PATTERNS:
                if re.search(pat, line):
                    errors.append(f"Banned token `{pat}` in {path.relative_to(ROOT)}:{lineno}: {line.strip()}")
    return errors


def audit_latex() -> list[str]:
    errors: list[str] = []
    if not PAPER_TEX.exists():
        return ["Missing paper/main.tex"]
    tex = PAPER_TEX.read_text(encoding="utf-8")
    lines = []
    for raw_line in tex.splitlines():
        m = re.search(r"(?<!\\)%", raw_line)
        lines.append(raw_line[: m.start()] if m else raw_line)
    body = "\n".join(lines)

    depth = 0
    i = 0
    while i < len(body):
        ch = body[i]
        if ch == "\\" and i + 1 < len(body):
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                errors.append("Unmatched closing brace `}` in paper/main.tex")
                break
        i += 1
    if depth != 0:
        errors.append(f"Unbalanced braces in paper/main.tex (final depth = {depth})")

    stack: list[str] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", body):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            stack.append(env)
        else:
            if not stack or stack[-1] != env:
                errors.append(f"Mismatched environment \\end{{{env}}} (stack={stack[-3:]})")
                break
            stack.pop()
    if stack:
        errors.append(f"Unclosed LaTeX environments: {stack}")

    labels = set(re.findall(r"\\label\{([^}]+)\}", body))
    refs = set(re.findall(r"\\(?:eq|auto|c|C)?ref\{([^}]+)\}", body))
    missing_refs = sorted(refs - labels)
    if missing_refs:
        errors.append(f"Undefined LaTeX refs: {missing_refs}")

    bibitems = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", body))
    cites: set[str] = set()
    for raw_c in re.findall(r"\\cite(?:\[[^\]]*\])*\{([^}]+)\}", body):
        for key in raw_c.split(","):
            k = key.strip()
            if k:
                cites.add(k)
    missing_cites = sorted(cites - bibitems)
    uncited_bibs = sorted(bibitems - cites)
    if missing_cites:
        errors.append(f"Undefined LaTeX citations: {missing_cites}")
    if uncited_bibs:
        errors.append(f"Uncited bibliography entries: {uncited_bibs}")

    return errors


def strip_markdown_code(md: str) -> str:
    md = re.sub(r"```[\s\S]*?```", "", md)
    md = re.sub(r"`[^`\n]+`", "", md)
    return md


def audit_markdown() -> list[str]:
    errors: list[str] = []
    for path in [README_MD, PAPER_MD]:
        if not path.exists():
            errors.append(f"Missing Markdown file: {path.relative_to(ROOT)}")
            continue
        cleaned = strip_markdown_code(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            if re.search(r"(?<!\\)~", line):
                errors.append(f"Bare `~` in {path.relative_to(ROOT)}:{lineno}: {line.strip()[:120]}")
    return errors


def audit_privacy() -> list[str]:
    errors: list[str] = []
    leak_patterns = [
        r"[A-Za-z]:\\Users\\",
        r"[A-Za-z]:/Users/",
        r"/home/[a-zA-Z0-9_-]+/",
        r"AntiGravity",
        r"fwb45",
    ]
    candidates = (
        list(ROOT.glob("*.md"))
        + list((ROOT / "paper").glob("*.tex"))
        + list((ROOT / "paper").glob("*.md"))
        + list((ROOT / "scripts").glob("*.py"))
        + list(LEAN_DIR.glob("*.lean"))
        + list(LEAN_DIR.glob("*.toml"))
        + list(LEAN_DIR.glob("*.json"))
        + list((LEAN_DIR / "CharpSelfAffine").glob("*.lean"))
    )
    for path in candidates:
        if path.name == "verify_lean_audit.py":
            continue
        text = path.read_text(encoding="utf-8", errors="ignore")
        for pat in leak_patterns:
            if re.search(pat, text):
                errors.append(f"Local path / privacy token `{pat}` in {path.relative_to(ROOT)}")
    return errors


def audit_lean_live() -> list[str]:
    errors: list[str] = []
    proc = subprocess.run(
        ["lake", "build"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        errors.append(f"`lake build` failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
        return errors

    ax_proc = subprocess.run(
        ["lake", "env", "lean", "CharpSelfAffine.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if ax_proc.returncode != 0:
        errors.append(f"`lake env lean CharpSelfAffine.lean` failed (rc={ax_proc.returncode}):\n{ax_proc.stdout}\n{ax_proc.stderr}")
        return errors

    combined = ax_proc.stdout + "\n" + ax_proc.stderr
    axiom_lines = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", combined)
    no_axiom_lines = re.findall(r"'([^']+)' does not depend on any axioms", combined)
    total_checked = len(axiom_lines) + len(no_axiom_lines)
    if total_checked == 0:
        errors.append("No `#print axioms` output found in CharpSelfAffine.lean!")
        return errors
    for thm, ax_str in axiom_lines:
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        if bad:
            errors.append(f"Disallowed axioms {sorted(bad)} on theorem `{thm}`")
    print(f"[LIVE LEAN AUDIT PASS] Verified {total_checked} exported theorems; all axioms strictly within {sorted(ALLOWED_AXIOMS)}.")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--static-only", action="store_true", help="Skip live lake build and #print axioms")
    args = parser.parse_args()

    all_errors: list[str] = []
    all_errors.extend(audit_lean_static())
    all_errors.extend(audit_latex())
    all_errors.extend(audit_markdown())
    all_errors.extend(audit_privacy())
    if not args.static_only:
        all_errors.extend(audit_lean_live())

    if all_errors:
        print("AUDIT FAILED:")
        for e in all_errors:
            print("  -", e)
        return 1
    print("ALL_REPO_AUDITS_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
