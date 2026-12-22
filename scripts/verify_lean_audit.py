#!/usr/bin/env python3
"""
Automated static & live audit script for dual-place-mahler-rigidity.

Checks:
1. Lean 4 source hygiene (zero sorry, admit, custom axiom, unsafe, implemented_by,
   @[extern], native_decide, partial, opaque).
2. LaTeX cross-reference, bibliography, and macro consistency in paper/main.tex.
3. Markdown hygiene (zero accidental bare half-width tilde strikethroughs in
   prose across README.md and paper/dual_place_mahler_rigidity.md).
4. Privacy / portability check (no local absolute paths leaked in tracked files).
5. Live `lake build` and `#print axioms` verification (unless `--static-only` is passed).
"""

import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
MAIN_TEX = ROOT / "paper" / "main.tex"
PAPER_MD = ROOT / "paper" / "dual_place_mahler_rigidity.md"
README_MD = ROOT / "README.md"

FORBIDDEN_LEAN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("custom axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE)),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("@[extern", re.compile(r"@\[extern\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("partial", re.compile(r"^\s*(?:private\s+|protected\s+)?partial\s+def\b", re.MULTILINE)),
    ("opaque", re.compile(r"^\s*(?:private\s+|protected\s+)?opaque\b", re.MULTILINE)),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(text: str) -> str:
    """Strip /- ... -/ block comments and -- line comments from Lean source."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            j = text.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def audit_lean_static() -> list[str]:
    errors = []
    lean_files = sorted(
        p for p in LEAN_DIR.rglob("*.lean") if ".lake" not in p.parts
    )
    if not lean_files:
        return ["No .lean source files found under lean/"]

    print(f"[Lean Static] Scanning {len(lean_files)} Lean files...")
    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)
        rel = path.relative_to(ROOT)
        for label, pat in FORBIDDEN_LEAN_PATTERNS:
            m = pat.search(cleaned)
            if m:
                line_no = cleaned[: m.start()].count("\n") + 1
                errors.append(f"{rel}:{line_no}: forbidden Lean construct '{label}'")
        print(f"  OK  {rel} ({raw.count(chr(10)) + 1} lines)")
    return errors


def audit_latex() -> list[str]:
    errors = []
    if not MAIN_TEX.exists():
        return [f"Missing {MAIN_TEX.relative_to(ROOT)}"]

    tex = MAIN_TEX.read_text(encoding="utf-8")
    # Strip LaTeX % comments (ignoring escaped \%)
    lines = []
    for line in tex.splitlines():
        m = re.search(r"(?<!\\)%", line)
        lines.append(line[: m.start()] if m else line)
    cleaned = "\n".join(lines)

    labels = re.findall(r"\\label\{([^}]+)\}", cleaned)
    label_set = set(labels)
    if len(labels) != len(label_set):
        seen = set()
        for lb in labels:
            if lb in seen:
                errors.append(f"paper/main.tex: duplicate \\label{{{lb}}}")
            seen.add(lb)

    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", cleaned)
    for r in refs:
        if r not in label_set:
            errors.append(f"paper/main.tex: undefined reference \\ref{{{r}}}")

    bibitems = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", cleaned))
    cites = []
    for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", cleaned):
        for item in grp.split(","):
            cites.append(item.strip())
    for c in cites:
        if c not in bibitems:
            errors.append(f"paper/main.tex: undefined citation \\cite{{{c}}}")
    for b in sorted(bibitems):
        if b not in cites:
            errors.append(f"paper/main.tex: uncited \\bibitem{{{b}}}")

    print(
        f"[LaTeX Audit] {len(label_set)} unique labels, {len(refs)} refs/eqrefs, "
        f"{len(bibitems)} bibitems, {len(cites)} cites — "
        + ("OK" if not errors else f"{len(errors)} errors")
    )
    return errors


def strip_md_code_and_math(text: str) -> str:
    """Remove fenced code blocks, inline code spans, and $$...$$ / $...$ math blocks."""
    # Remove fenced code blocks
    text = re.sub(r"```[\s\S]*?```", "", text)
    # Remove inline code spans
    text = re.sub(r"`[^`\n]+`", "", text)
    # Remove display math $$...$$
    text = re.sub(r"\$\$[\s\S]*?\$\$", "", text)
    # Remove inline math $...$ (ignoring escaped \$)
    text = re.sub(r"(?<!\\)\$(?:\\\$|[^$\n])+(?<!\\)\$", "", text)
    return text


def audit_markdown() -> list[str]:
    errors = []
    for md in [PAPER_MD, README_MD]:
        if not md.exists():
            errors.append(f"Missing {md.relative_to(ROOT)}")
            continue
        raw = md.read_text(encoding="utf-8")
        prose = strip_md_code_and_math(raw)
        # Check for unescaped bare half-width tilde in prose
        for idx, line in enumerate(prose.splitlines(), start=1):
            if re.search(r"(?<!\\)~", line):
                errors.append(
                    f"{md.relative_to(ROOT)} (stripped line {idx}): bare '~' in prose: {line.strip()[:80]}"
                )
        # Check no leftover raw LaTeX cross-ref commands in Markdown
        for cmd in (r"\ref{", r"\eqref{", r"\cite{"):
            if cmd in raw:
                errors.append(f"{md.relative_to(ROOT)}: leftover LaTeX command '{cmd}'")
        print(f"[Markdown Audit] OK  {md.relative_to(ROOT)} ({raw.count(chr(10)) + 1} lines)")
    return errors


def audit_privacy() -> list[str]:
    errors = []
    # Check tracked text files for leaked absolute local home paths
    leak_pat = re.compile(
        r"(?:[A-Za-z]:\\Users\\|[A-Za-z]:/Users/|/Users/[A-Za-z0-9._-]+/|/home/[A-Za-z0-9._-]+/)",
        re.IGNORECASE,
    )
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        if any(part in {".lake", ".git", "__pycache__"} for part in path.parts):
            continue
        if path.suffix.lower() not in {".lean", ".tex", ".md", ".py", ".toml", ".json", ".yml", ".yaml", ".txt"}:
            continue
        if path.resolve() == Path(__file__).resolve():
            continue
        txt = path.read_text(encoding="utf-8", errors="ignore")
        if leak_pat.search(txt):
            errors.append(f"{path.relative_to(ROOT)}: contains leaked local absolute path")
    print("[Privacy Audit] " + ("OK" if not errors else f"{len(errors)} leaks found"))
    return errors


def audit_lean_live() -> list[str]:
    errors = []
    print("[Lean Live] Running `lake build` and verifying `#print axioms`...")
    proc = subprocess.run(
        ["lake", "build"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        print(combined)
        return [f"`lake build` exited with code {proc.returncode}"]

    # Re-check axioms via `lake env lean DualPlaceMahler.lean` so output is deterministic even on cached build
    ax_proc = subprocess.run(
        ["lake", "env", "lean", "DualPlaceMahler.lean"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    ax_out = (ax_proc.stdout or "") + "\n" + (ax_proc.stderr or "")
    if ax_proc.returncode != 0:
        print(ax_out)
        return [f"`lake env lean DualPlaceMahler.lean` exited with code {ax_proc.returncode}"]

    axiom_lines = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", ax_out)
    no_axiom_lines = re.findall(r"'([^']+)' does not depend on any axioms", ax_out)
    total_checked = len(axiom_lines) + len(no_axiom_lines)
    if total_checked == 0:
        errors.append("No `#print axioms` output detected from DualPlaceMahler.lean")
    for thm, ax_str in axiom_lines:
        used = {a.strip() for a in ax_str.split(",") if a.strip()}
        disallowed = used - ALLOWED_AXIOMS
        if disallowed:
            errors.append(f"Theorem '{thm}' uses disallowed axioms: {sorted(disallowed)}")

    if "sorryAx" in ax_out:
        errors.append("Detected `sorryAx` in `#print axioms` output!")

    print(
        f"[Lean Live] Verified {total_checked} exported theorems via `#print axioms` — "
        + ("ALL STANDARD AXIOMS ONLY" if not errors else f"{len(errors)} errors")
    )
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit dual-place-mahler-rigidity repository.")
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Skip live `lake build` and `#print axioms` execution.",
    )
    args = parser.parse_args()

    errors = []
    errors.extend(audit_lean_static())
    errors.extend(audit_latex())
    errors.extend(audit_markdown())
    errors.extend(audit_privacy())
    if not args.static_only:
        errors.extend(audit_lean_live())

    if errors:
        print("\nAUDIT FAILED:")
        for e in errors:
            print("  -", e)
        return 1

    print("\nALL AUDIT CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
