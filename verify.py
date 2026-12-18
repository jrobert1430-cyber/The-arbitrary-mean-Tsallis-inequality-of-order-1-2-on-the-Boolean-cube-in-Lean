#!/usr/bin/env python3
"""End-to-end verification script for the standalone Conjecture 3.11 (Conj39) archive."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def safe_file(rel: str) -> Path:
    path = ROOT / rel
    if not rel or Path(rel).is_absolute() or ".." in Path(rel).parts or path.resolve() != path:
        raise ValueError(f"Unsafe archive member {rel}")
    if "sealed" in str(path).lower():
        raise ValueError(f"Refusing sealed input {rel}")
    if not path.is_file():
        raise FileNotFoundError(rel)
    return path


def check_sha256() -> None:
    manifest = safe_file("SHA256SUMS")
    checked = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel = line.split("  ", 1)
        if rel in checked:
            raise ValueError(f"Duplicate manifest record for {rel}")
        target = safe_file(rel)
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"SHA-256 mismatch for {rel}: {actual} != {expected}")
        checked[rel] = actual
    required = {"lean-toolchain", "lake-manifest.json", "lakefile.toml", "verify.py",
                "Lib/Conj39Statement.lean", "tools/verify_conj39_closure.py", "tools/emit_conj39_stitcher.py"}
    if (ROOT / "Lib/Conj39.lean").exists() or (ROOT / "closure.json").exists():
        required.update(("Lib/Conj39.lean", "Lib/Conj39MidRho.lean", "closure.json"))
    required.update(p.relative_to(ROOT).as_posix() for p in (ROOT / "Lib").rglob("*.lean"))
    required.update(("Review.lean", "check_review.py", "expanded-statement.log", "paper/main.pdf"))
    missing = required.difference(checked)
    if missing:
        raise ValueError(f"Missing checksum for {sorted(missing)[0]}")
    if checked["Lib/Conj39Statement.lean"] != "c3d30a7d37f90ffb257e903496ab8f876ed8b772ca7be7f3b533441f8cfcbaba":
        raise ValueError("Formal statement differs from the reviewed definition")
    if safe_file("lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
        raise ValueError("Unexpected Lean toolchain")
    packages = json.loads(safe_file("lake-manifest.json").read_text())["packages"]
    if [p["rev"] for p in packages if p["name"] == "mathlib"] != ["fc4f59e577feb1a4956671bc04ac18aaaf8cd842"]:
        raise ValueError("Unexpected Mathlib revision")
    print(f"[verify] {len(checked)} files matched. Statement and toolchain match the review.")


def run_cmd(cmd: list[str], *, cwd: Path, stdin_text: str | None = None) -> str:
    proc = subprocess.run(cmd, cwd=cwd, input=stdin_text, text=True, capture_output=True)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise RuntimeError(f"Command failed ({proc.returncode}): {' '.join(cmd)}")
    return proc.stdout


def main(*, integrity_only: bool = False) -> int:
    check_sha256()
    import os
    os.environ.pop("LEAN_PATH", None)
    subprocess.run([sys.executable, "-B", "check_review.py", "--reports-only"], cwd=ROOT, check=True)
    if integrity_only:
        print("Integrity check only. No Lean build or proof check was run.")
        return 0
    if not (ROOT / "closure.json").is_file():
        print("Development snapshot only. The full closure is unavailable.", file=sys.stderr)
        return 1
    print("[verify] Running lake build Lib.Conj39 ...")
    subprocess.run(["lake", "build", "Lib.Conj39"], cwd=ROOT, check=True)
    check_sha256()
    closure_tool = ROOT / "tools" / "verify_conj39_closure.py"
    print("[verify] Running verify_conj39_closure.py --run-lean ...")
    print(run_cmd([sys.executable, str(closure_tool), "--run-lean"], cwd=ROOT).strip())
    subprocess.run([sys.executable, "-B", "check_review.py"], cwd=ROOT, check=True)
    print("[verify] ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--integrity-only"]):
        sys.exit("usage: python3 verify.py [--integrity-only]")
    sys.exit(main(integrity_only=bool(sys.argv[1:])))
