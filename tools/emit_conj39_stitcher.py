#!/usr/bin/env python3
"""Stitch Conjecture 3.9 certificates. Run with --dry-run to inspect coverage.

A manifest is a JSON list of objects with module, theorem (fully qualified),
rLo and rHi (exact strings such as "25/256"), or arrays in that order.
Theorems follow the band emitter's argument order n, hn, ρ, hlo, hhi.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

LIB = Path(__file__).resolve().parents[1] / "Lib"
LOW, HIGH = Fraction(25, 256), Fraction(33, 50)
NAME = r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*"
BAND_SHARD_SUFFIX = re.compile(r"_(?:Base|S\d+|Sub.*)$")


def is_band_shard(path: Path) -> bool:
    return path.name.startswith("Conj39MidRhoBand_") and bool(BAND_SHARD_SUFFIX.search(path.stem))


def is_band_module(path: Path) -> bool:
    return (
        path.suffix == ".lean"
        and path.name.startswith("Conj39MidRhoBand_")
        and "sealed" not in path.name.lower()
        and not is_band_shard(path)
    )


@dataclass(frozen=True)
class Band:
    module: str
    theorem: str
    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        for name in (self.module, self.theorem):
            if not isinstance(name, str) or not re.fullmatch(NAME, name):
                raise ValueError(f"invalid Lean name: {name!r}")
        if self.lo >= self.hi:
            raise ValueError(f"{self.module}: invalid interval [{self.lo}, {self.hi}]")


def read_input(path: Path) -> str:
    if "sealed" in path.name.lower() or "sealed" in path.resolve().name.lower():
        raise ValueError(f"refusing sealed input: {path}")
    return path.read_text(encoding="utf-8")


def parse_band(path: Path) -> Band:
    """Read only outer declarations of an emitter-generated certificate."""
    source = re.sub(r"/-.*?-/|--[^\n]*", "", read_input(path), flags=re.S)
    # Each Sub block has its own bounds and an identically named theorem.
    source = re.sub(r"(?ms)^\s*namespace\s+(Sub\d+)\s.*?^\s*end\s+\1\b", "", source)
    ns = re.search(rf"(?m)^\s*namespace\s+({NAME})", source)
    if not ns:
        raise ValueError(f"{path}: missing band namespace")

    def endpoint(name: str) -> Fraction:
        match = re.search(rf"(?m)^\s*def\s+{name}\s*:\s*ℚ\s*:=\s*([^\n]+)", source)
        if not match:
            raise ValueError(f"{path}: missing {name}")
        value = re.sub(r":\s*ℚ|[()\s]", "", match[1])
        return Fraction(value)

    signature = re.search(
        r"theorem(\w+)\{n:ℕ\}\(hn:1≤n\)\{ρ:ℝ\}"
        r"\(\w+:\(rLoQ:ℝ\)≤\|ρ\|\)\(\w+:\|ρ\|≤\(rHiQ:ℝ\)\)"
        r":MflConj39\.Conj39Atnρ:=",
        "".join(source.split()),
    )
    if not signature:
        raise ValueError(f"{path}: missing outer band theorem or unexpected signature")
    return Band(f"Lib.{path.stem}", f"{ns[1]}.{signature[1]}", endpoint("rLoQ"), endpoint("rHiQ"))


def load_bands(manifest: Path | None) -> list[Band]:
    if manifest is None:
        return [parse_band(p) for p in sorted(LIB.glob("Conj39MidRhoBand_*.lean")) if is_band_module(p)]
    rows = json.loads(read_input(manifest), parse_float=str)
    if isinstance(rows, dict):
        rows = rows["bands"]
    if not isinstance(rows, list):
        raise ValueError("expected a list of bands")
    bands: list[Band] = []
    for row in rows:
        if isinstance(row, dict):
            row = [row[key] for key in ("module", "theorem", "rLo", "rHi")]
        if not isinstance(row, list) or len(row) != 4:
            raise ValueError(f"invalid band entry: {row!r}")
        module, theorem, lo, hi = row
        bands.append(Band(module, theorem, Fraction(str(lo)), Fraction(str(hi))))
    return bands


def select_cover(bands: list[Band]) -> tuple[list[Band], list[tuple[Fraction, Fraction]]]:
    """Take the farthest reachable end. No alternative can cover more in one step."""
    ordered = sorted(bands, key=lambda b: (b.lo, -b.hi, b.module, b.theorem))
    selected: list[Band] = []
    gaps: list[tuple[Fraction, Fraction]] = []
    cursor = LOW
    i = 0
    while cursor < HIGH:
        best = None
        while i < len(ordered) and ordered[i].lo <= cursor:
            band = ordered[i]
            if band.hi > cursor and (best is None or band.hi > best.hi):
                best = band
            i += 1
        if best is None:
            end = min(ordered[i].lo, HIGH) if i < len(ordered) else HIGH
            gaps.append((cursor, end))
            cursor = end
        else:
            selected.append(best)
            cursor = best.hi
    return selected, gaps


def real(q: Fraction) -> str:
    return f"({q.numerator} / {q.denominator} : ℝ)"


def emit_mid(cover: list[Band], *, allow_gaps: bool = False) -> str:
    """Partition at left-child upper bounds, tightening overlaps only at leaves."""
    segments: list[Band | tuple[Fraction, Fraction]] = []
    cursor = LOW
    for band in cover:
        if band.hi <= cursor:
            continue
        if band.lo > cursor:
            gap_end = min(band.lo, HIGH)
            if gap_end > cursor:
                segments.append((cursor, gap_end))
                cursor = gap_end
        if cursor >= HIGH:
            break
        segments.append(band)
        cursor = band.hi
    if cursor < HIGH:
        segments.append((cursor, HIGH))

    if not allow_gaps and any(isinstance(seg, tuple) for seg in segments):
        raise ValueError("cannot emit mid theorem with coverage gaps")

    modules = dict.fromkeys(seg.module for seg in segments if isinstance(seg, Band))
    lines = ["import Lib.Conj39Statement", *(f"import {m}" for m in modules), ""]

    def node(start: int, stop: int, lo: Fraction, hi: Fraction) -> str:
        root = start == 0 and stop == len(segments)
        name = "conj39_mid_rho" if root else f"midRho_{start}_{stop}"
        header = [
            f"{'' if root else 'private '}theorem {name} (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ)",
            f"    (hlo : {real(lo)} ≤ |ρ|) (hhi : |ρ| ≤ {real(hi)}) :",
            "    MflConj39.Conj39At n ρ := by",
        ]
        if stop - start == 1:
            seg = segments[start]
            if isinstance(seg, Band):
                ns, _, local = seg.theorem.rpartition(".")
                # Only the canonical emitter uses named rational endpoints.
                unfold = f" [{ns}.rLoQ, {ns}.rHiQ]" if ns and local == "conj39At_band" else ""
                lines.extend(header)
                lines.extend(
                    [
                        f"  apply @{seg.theorem} n hn ρ",
                        f"  · exact le_trans (by norm_num{unfold}) hlo",
                        f"  · exact le_trans hhi (by norm_num{unfold})",
                    ]
                )
            else:
                lines.extend(header)
                lines.append(f"  sorry -- missing band coverage for [{seg[0]}, {seg[1]}]")
        else:
            split = (start + stop) // 2
            left_seg = segments[split - 1]
            pivot = left_seg.hi if isinstance(left_seg, Band) else left_seg[1]
            left = node(start, split, lo, pivot)
            right = node(split, stop, pivot, hi)
            lines.extend(header)
            lines.extend(
                [
                    f"  rcases le_total |ρ| {real(pivot)} with h | h",
                    f"  · exact {left} n hn ρ hlo h",
                    f"  · exact {right} n hn ρ h hhi",
                ]
            )
        lines.append("")
        return name

    node(0, len(segments), LOW, HIGH)
    return "\n".join(lines)


TOP = """import Lib.Conj39Statement
import Lib.Conj39SmallRhoExt25_256
import Lib.Conj39MidRho
import Lib.Conj39RegimeIII
import Lib.Conj39HighRho

theorem conj39 : MflConj39.Conj39Statement := by
  intro n hn ρ hhi
  rcases le_total |ρ| (33 / 50 : ℝ) with h | h
  · rcases le_total |ρ| (25 / 256 : ℝ) with hs | hs
    · exact Conj39SmallRhoExt25_256.conj39At_le_25_256 hn hs
    · exact conj39_mid_rho n hn ρ hs h
  · rcases le_total |ρ| (9 / 10 : ℝ) with ht | ht
    · exact MflConj39RegimeIII.conj39At_regimeIII h ht
    · exact MflConj39HighRho.conj39At_highRho n hn ρ ht hhi

-- Expected dependencies: propext, Classical.choice, Quot.sound
#print axioms conj39_mid_rho
#print axioms conj39
"""


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument(
        "--allow-gaps",
        action="store_true",
        help="allow partial covers with gaps (emits sorry placeholders on uncovered intervals)",
    )
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--out-mid", type=Path, default=LIB / "Conj39MidRho.lean")
    parser.add_argument("--out-top", type=Path, default=LIB / "Conj39.lean")
    args = parser.parse_args(argv)
    try:
        bands = load_bands(args.manifest)
        cover, gaps = select_cover(bands)
        print(f"Total bands: {len(bands)}  Selected: {len(cover)}")
        print("rLo\trHi\tmodule\ttheorem")
        for band in cover:
            print(f"{band.lo}\t{band.hi}\t{band.module}\t{band.theorem}")
        for lo, hi in gaps:
            print(f"Missing gap: {lo} to {hi}", file=sys.stderr)
        if gaps and not args.allow_gaps:
            return 1
        if not args.dry_run:
            if args.out_mid.resolve() == args.out_top.resolve():
                raise ValueError("output paths must differ")
            mid_src = emit_mid(cover, allow_gaps=args.allow_gaps)
            for path, source in ((args.out_mid, mid_src), (args.out_top, TOP)):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source, encoding="utf-8")
    except (KeyError, ValueError, ZeroDivisionError, OSError) as exc:
        print(f"Invalid input or output: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
