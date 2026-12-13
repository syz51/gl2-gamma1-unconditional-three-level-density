#!/usr/bin/env python3
"""Verify that every `#print axioms` declaration in `lean/VerifyAxioms.lean`
depends exclusively on Lean's three standard axioms:
`[propext, Classical.choice, Quot.sound]`.
"""
import re
import subprocess
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    lean_dir = Path(__file__).resolve().parent.parent / "lean"
    verify_file = lean_dir / "VerifyAxioms.lean"
    expected = sum(
        1
        for line in verify_file.read_text(encoding="utf-8").splitlines()
        if re.match(r"^\s*#print\s+axioms\b", line)
    )
    proc = subprocess.run(
        ["lake", "env", "lean", "VerifyAxioms.lean"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    output = proc.stdout + "\n" + proc.stderr
    if proc.returncode != 0:
        print(output, file=sys.stderr)
        return proc.returncode

    matches = list(
        re.finditer(
            r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
            output,
            flags=re.DOTALL,
        )
    )
    bad = []
    for m in matches:
        decl = m.group(1)
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        extra = axioms - ALLOWED
        print(
            f"OK  {decl}: {sorted(axioms)}"
            if not extra
            else f"BAD {decl}: extra={sorted(extra)}"
        )
        if extra:
            bad.append((decl, sorted(extra)))

    if len(matches) != expected or expected == 0 or bad:
        print(
            f"FAILED: checked={len(matches)}, expected={expected}, violations={len(bad)}",
            file=sys.stderr,
        )
        return 1
    print(
        f"ALL CLEAN: {len(matches)}/{expected} declarations depend only on {sorted(ALLOWED)}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
