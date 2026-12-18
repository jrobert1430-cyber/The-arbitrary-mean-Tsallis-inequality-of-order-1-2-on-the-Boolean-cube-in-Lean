#!/usr/bin/env python3
"""Audit Conjecture 3.9 sources and compiled imports without building them."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from typing import Literal, NotRequired, TypedDict

if __package__:
    from tools import emit_conj39_stitcher as stitch
else:
    import emit_conj39_stitcher as stitch

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT
REQUIRED = ("Conj39Statement", "Conj39SmallRhoExt25_256", "Conj39MidRho", "Conj39RegimeIII", "Conj39HighRho", "Conj39")
GENERATED = ("Conj39MidRho.lean", "Conj39.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PROBE = """import Lib.Conj39
example : MflConj39.Conj39Statement := conj39
#print axioms conj39
"""
TOKENS = ("sorry", "admit", "axiom", "unsafe", "implemented_by", "extern", "native_decide")
ALLOWED_SET_OPTIONS = frozenset({"Elab.async", "linter.auxLemma"})
FORBIDDEN = re.compile(r"\b(?:" + "|".join(TOKENS) + r"|set_option\s+[\w.]+\s+false)\b")
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(Lib\.[\w']+(?:\.[\w']+)*)")
LITERAL = re.compile(r'--[^\n]*|/-|"(?:[^"\\]|\\.)*"')
DELIMITER = re.compile(r"/-|-/")


class Hit(TypedDict):
    file: str
    line: int
    token: str
    option: NotRequired[str]


def lean_code(source: str) -> str:
    """Mask strings and nested Lean comments while retaining line numbers."""
    pieces: list[str] = []
    pos = 0
    while match := LITERAL.search(source, pos):
        pieces.append(source[pos : match.start()])
        pos = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                delimiter = DELIMITER.search(source, pos)
                if not delimiter:
                    raise ValueError("unterminated block comment")
                depth += 1 if delimiter[0] == "/-" else -1
                pos = delimiter.end()
        pieces.append(" " + "\n" * source.count("\n", match.start(), pos))
    pieces.append(source[pos:])
    return "".join(pieces)


def hygiene_hits(code: str, filename: str) -> list[Hit]:
    """Scan comment-stripped code, including options spanning multiple lines."""
    hits: list[Hit] = []
    line, pos = 1, 0
    for match in FORBIDDEN.finditer(code):
        line += code.count("\n", pos, match.start())
        pos = match.start()
        if match[0].startswith("set_option"):
            option = match[0].split()[1]
            if option in ALLOWED_SET_OPTIONS:
                continue
            hits.append({"file": filename, "line": line, "token": "set_option_false", "option": option})
        else:
            hits.append({"file": filename, "line": line, "token": match[0]})
    return hits


def parse_axioms(stdout: str) -> list[str]:
    """Require one complete Lean report for the proof, never the proposition."""
    reports = re.findall(
        r"(?m)^[ \t]*'conj39' (depends on axioms:\s*\[[^\[\]]*\]|does not depend on any axioms)[ \t]*$",
        stdout,
    )
    if len(reports) != 1:
        raise ValueError("expected exactly one axiom report for 'conj39'")
    report = reports[0]
    if report.startswith("does not"):
        return []
    body = report.partition("[")[2][:-1].strip()
    names = [item.strip() for item in body.split(",")] if body else []
    if any(not name for name in names):
        raise ValueError("malformed Lean axiom list")
    return sorted(set(names))


def run_probe(project: Path) -> list[str]:
    proc = subprocess.run(
        ["lake", "env", "lean", "-M", "16384", "--stdin"],
        cwd=project,
        input=PROBE,
        capture_output=True,
        text=True,
        timeout=300,
    )
    if proc.returncode:
        diagnostic = (proc.stderr.strip() or proc.stdout.strip())[-1000:]
        raise ValueError(f"Lean exited {proc.returncode}: {diagnostic}")
    return parse_axioms(proc.stdout)


Status = Literal["COMPLETE", "PARTIAL", "FAILED"]


class Receipt(TypedDict):
    timestamp: str
    status: Status
    all_passed: bool
    band_count: int
    selected_band_count: int
    cover_interval: list[str]
    gaps: list[list[str]]
    missing_oleans: list[str]
    stale_oleans: list[str]
    hygiene_counts: dict[str, int]
    hygiene_violations: list[Hit]
    run_lean: bool
    observed_axioms: list[str] | None
    sha256: dict[str, str | None]
    errors: list[str]


def audit(project: Path, run_lean: bool = False) -> Receipt:
    lib = project / "Lib"
    build = project / ".lake/build/lib/lean"
    pending = {lib / f"{stem}.lean" for stem in REQUIRED}
    pending.update(p for p in lib.glob("Conj39MidRho*.lean") if not stitch.is_band_shard(p))
    seen: set[Path] = set()
    # Include the import used by the closure probe itself.
    imports = {"Lib.Conj39"}
    hashes: dict[str, str | None] = dict.fromkeys(GENERATED)
    hits: list[Hit] = []
    errors: list[str] = []
    bands: dict[Path, stitch.Band] = {}
    edges: dict[Path, set[Path]] = {}
    band_count = 0
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        filename = path.relative_to(project).as_posix()
        try:
            if "sealed" in filename.lower() or "sealed" in str(path.resolve()).lower():
                raise ValueError("refusing sealed input")
            raw = path.read_bytes()
            if path.name in GENERATED:
                hashes[path.name] = hashlib.sha256(raw).hexdigest()
            code = lean_code(raw.decode("utf-8"))
            hits.extend(hygiene_hits(code, filename))
            for module in IMPORT.findall(code):
                imports.add(module)
                dep = project.joinpath(*module.split(".")).with_suffix(".lean")
                edges.setdefault(path, set()).add(dep)
                pending.add(dep)
            if path.parent == lib and stitch.is_band_module(path):
                band_count += 1
                bands[path] = stitch.parse_band(path)
        except (OSError, ValueError, ZeroDivisionError) as exc:
            errors.append(f"{filename}: {exc}")

    missing: list[str] = []
    stale: list[str] = []
    for module in sorted(imports):
        olean = build.joinpath(*module.split(".")).with_suffix(".olean")
        olean_rel = olean.relative_to(project).as_posix()
        if not olean.is_file():
            missing.append(olean_rel)
            continue
        lean_src = project.joinpath(*module.split(".")).with_suffix(".lean")
        if lean_src.is_file() and olean.stat().st_mtime_ns < lean_src.stat().st_mtime_ns:
            stale.append(olean_rel)
    # Keep scanning loose files for hygiene, but a band left over from a
    # previous build cannot fill a gap in the actual theorem's imports.
    reachable: set[Path] = set()
    pending.add(lib / "Conj39.lean")
    while pending:
        path = pending.pop()
        reachable.add(path)
        pending.update(edges.get(path, set()) - reachable)
    cover, gaps = stitch.select_cover([band for path, band in bands.items() if path in reachable])
    observed = None
    if run_lean:
        try:
            observed = run_probe(project)
            unexpected = set(observed) - ALLOWED
            if unexpected:
                errors.append("Unexpected axioms: " + ", ".join(sorted(unexpected)))
        except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
            errors.append(f"Lean audit failed: {exc}")

    counts = Counter(h["token"] for h in hits)
    if errors or hits or missing or stale:
        status: Status = "FAILED"
    elif gaps:
        status = "PARTIAL"
    else:
        status = "COMPLETE"
    return {
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "status": status,
        "all_passed": status == "COMPLETE",
        "band_count": band_count,
        "selected_band_count": len(cover),
        "cover_interval": [str(stitch.LOW), str(stitch.HIGH)],
        "gaps": [[str(lo), str(hi)] for lo, hi in gaps],
        "missing_oleans": missing,
        "stale_oleans": stale,
        "hygiene_counts": {key: counts[key] for key in (*TOKENS, "set_option_false")},
        "hygiene_violations": sorted(hits, key=lambda h: (h["file"], h["line"])),
        "run_lean": run_lean,
        "observed_axioms": observed,
        "sha256": hashes,
        "errors": sorted(errors),
    }


def summary(receipt: Receipt) -> str:
    status = receipt["status"]
    observed = receipt["observed_axioms"]
    axioms = "check failed" if receipt["run_lean"] else "not run"
    if observed is not None:
        axioms = ", ".join(observed) or "none"
    lo, hi = receipt["cover_interval"]
    return (
        f"- **Conjecture 3.9 — {status}** ({receipt['timestamp'][:10]} UTC). "
        f"[{lo}, {hi}] · {receipt['selected_band_count']}/{receipt['band_count']} bands selected · "
        f"{len(receipt['gaps'])} gaps · {len(receipt['missing_oleans'])} missing .olean files · "
        f"{len(receipt['stale_oleans'])} stale .olean files · "
        f"{len(receipt['hygiene_violations'])} hygiene hits · {len(receipt['errors'])} errors. "
        f"Axiom audit {axioms}."
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-lean", action="store_true", help="type-check conj39 and audit its compiled axioms")
    parser.add_argument("--receipt-out", type=Path, default=ROOT / "runs/conj39_closure_receipt.json")
    args = parser.parse_args(argv)
    receipt = audit(PROJECT, args.run_lean)
    try:
        args.receipt_out.parent.mkdir(parents=True, exist_ok=True)
        args.receipt_out.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    except OSError as exc:
        print(f"Cannot write receipt: {exc}", file=sys.stderr)
        return 2
    print(summary(receipt))
    for lo, hi in receipt["gaps"]:
        print(f"Missing coverage from {lo} to {hi}", file=sys.stderr)
    for path in receipt["missing_oleans"]:
        print(f"Missing {path}", file=sys.stderr)
    for path in receipt["stale_oleans"]:
        print(f"Stale {path}", file=sys.stderr)
    for token, count in receipt["hygiene_counts"].items():
        if count:
            print(f"{token}: {count}", file=sys.stderr)
    for hit in receipt["hygiene_violations"]:
        detail = f"set_option {hit['option']} false" if "option" in hit else hit["token"]
        print(f"{hit['file']}:{hit['line']}: {detail}", file=sys.stderr)
    for error in receipt["errors"]:
        print(error, file=sys.stderr)
    return 0 if receipt["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
