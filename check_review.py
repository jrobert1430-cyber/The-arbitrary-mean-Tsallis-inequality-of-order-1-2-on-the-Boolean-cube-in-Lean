"""Validate the two stored audit reports, or check the expanded theorem again."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
DECLS = {"conj39", "TsallisReview.audited", "TsallisReview.statement_equiv"}
REVIEW = "1d65f714180715590e60581bded0e09d710db756ad330d2d643d37608964dec8"
LIB = "a8b1c30bb4614f28913a8be98995815faea62fd7b94a9d5fcaf7e2bf8908b116"
HYGIENE = {
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "native_decide",
    "set_option_false",
}


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def digest(path: Path) -> str:
    require("sealed" not in str(path.resolve()).lower(), "Refusing restricted path")
    require(path.is_file() and not path.is_symlink(), f"Missing or linked file {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_report(text: str) -> None:
    pattern = re.compile(r"'([\w.]+)' depends on axioms:\s*\[([^\]]+)\]")
    entries = pattern.findall(text)
    require(len(entries) == 3 and {n for n, _ in entries} == DECLS, "Expected three declarations")
    for name, raw in entries:
        require(sorted(s.strip() for s in raw.split(",")) == AXIOMS, f"Unexpected axioms for {name}")
    require(not pattern.sub("", text).strip(), "Additional diagnostics in Lean report")


def check_closure(receipt: dict, hashes: dict[str, str]) -> None:
    require(receipt["status"] == "COMPLETE", "Incomplete closure")
    require(receipt["all_passed"] is True and receipt["run_lean"] is True, "No successful Lean check")
    require(sorted(receipt["observed_axioms"]) == AXIOMS, "Unexpected theorem axioms")
    require(receipt["cover_interval"] == ["25/256", "33/50"], "Unexpected interval")
    require(receipt["band_count"] == receipt["selected_band_count"] == 2, "Expected two intervals")
    for key in ("gaps", "errors", "hygiene_violations", "missing_oleans", "stale_oleans"):
        require(receipt[key] == [], f"Closure issue in {key}")
    require(receipt["hygiene_counts"] == dict.fromkeys(HYGIENE, 0), "Incomplete hygiene audit")
    require(receipt["sha256"] == hashes, "Theorem files disagree with receipt")
    require(datetime.fromisoformat(receipt["timestamp"]).tzinfo is not None, "Missing time zone")


def check_source(root: Path) -> None:
    require(digest(root / "Review.lean") == REVIEW, "Review formulation changed")
    modules = sorted((root / "Lib").rglob("*.lean"))
    require(len(modules) == 1544, "Expected 1544 library sources")
    lines = "".join(f"{digest(p)}  {p.relative_to(root).as_posix()}\n" for p in modules)
    require(hashlib.sha256(lines.encode()).hexdigest() == LIB, "Source inventory changed")
    hashes = {s: digest(root / "Lib" / s) for s in ("Conj39.lean", "Conj39MidRho.lean")}
    check_closure(json.loads((root / "closure.json").read_text()), hashes)
    check_report((root / "expanded-statement.log").read_text())


def main() -> None:
    if sys.argv[1:] not in ([], ["--reports-only"]):
        raise SystemExit("usage: python3 check_review.py [--reports-only]")
    check_source(ROOT)
    print("The stored reports match the 1,544 source modules and the expanded statement.")
    if sys.argv[1:]:
        print("Stored reports only. Lean has not run in this invocation.")
        return
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    result = subprocess.run(
        ["lake", "env", "lean", "Review.lean"],
        cwd=ROOT,
        check=False,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="")
    result.check_returncode()
    check_report(result.stdout)
    print("Lean accepted the expanded statement with the three expected axioms.")


if __name__ == "__main__":
    main()
