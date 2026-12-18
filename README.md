# The arbitrary-mean Tsallis inequality of order 1/2 on the Boolean cube in Lean

The [paper](paper/main.pdf) gives the mathematical argument. The formal proof establishes the inequality for every positive dimension, every Boolean function and every correlation in the closed interval from −1 to 1. At nonzero correlations of absolute value below one, precisely the individual coordinates and their complements attain equality.

The result is [Conjecture 3.11 of Javanmard, Mirrokni and Woodruff](https://arxiv.org/abs/2612.11578). The name `Conj39` is a project identifier. [Le](https://arxiv.org/abs/2612.19222) and [Ky](https://arxiv.org/abs/2612.22557) give mathematical proofs. This repository presents a formal verification.

## Inspect the claim

- [Review.lean](Review.lean) spells out the finite probability sums, entropy and equality cases. It proves equivalence with the library statement and applies the final theorem.
- [Lib/Conj39Statement.lean](Lib/Conj39Statement.lean) defines the original statement. [Lib/Conj39.lean](Lib/Conj39.lean) proves `conj39` with this exact type.
- [closure.json](closure.json) records the import and axiom audit. [expanded-statement.log](expanded-statement.log) reports the axioms of both formulations and the equivalence. All three reports list only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the verification

Start in a fresh unpacked copy with Python 3.11 or later and the Lean toolchain manager elan. The toolchain file specifies Lean 4.36.0. The Lake manifest pins Mathlib and its dependencies. The initial dependency fetch needs a network connection. No prebuilt project objects are distributed. A clean proof build is a substantial CPU and memory workload. Limit parallelism to suit the machine.

```sh
unset LEAN_PATH
lake exe cache get
python3 verify.py
```

This builds `Lib.Conj39`, checks its type and axiom dependencies, and runs the expanded statement through Lean. To rerun the expanded check after building, use `python3 check_review.py`. The direct command is `lake env lean Review.lean`. For an additional kernel replay of the three assembly modules, use separate processes after building. The checks passed individually on Linux with a 256 MiB stack. A combined replay on the pilot exited with status 139.

```sh
(
  set -e
  ulimit -s 262144
  lake env leanchecker -v Lib.Conj39MidRhoBand_weighted_25_256
  lake env leanchecker -v Lib.Conj39MidRho
  lake env leanchecker -v Lib.Conj39
)
```

For a quick offline check use `python3 verify.py --integrity-only`. This compares SHA-256 digests and validates the stored reports. It does not invoke Lean. The outer archive checksum must be obtained separately if authenticity is in question.

## Follow the middle interval

| Absolute correlation | Relevant source |
| --- | --- |
| 25/256 through 5/8 | [Weighted comparison](Lib/Conj39MidRhoBand_weighted_25_256.lean) |
| 5/8 through 33/50 | [Bellman induction](Lib/Conj39MidRhoBand_b17c_5_8.lean) |

The endpoint [profile](Lib/Conj39B17cProfile.lean) transfers a quantitative estimate from the second interval to the first. The [index of rational parameters](CERTIFICATES.md) links to each pointwise proof. The [row table](Lib/Conj39RowAssembly.lean) splits the signed mean into 71 intervals. It combines 71 pointwise proofs, 54 endpoint comparisons and 53 strengthened degree-one estimates with [polynomial identities](Lib/Conj39RateCertificates.lean). The [rectangle theorem](Lib/Conj39WitnessCert.lean) and [binary covering proof](Lib/Conj39WitnessBinary.lean) connect 46,545 certified rectangles to real inequalities. The generated Lean terms contain all required certificate data.

## Manuscript and attribution

To rebuild the manuscript, copy the contents of `paper/` to a separate directory and run `latexmk -pdf main.tex` there. This keeps the distributed PDF and checksums intact. The final section describes AI assistance. See [CITATION.cff](CITATION.cff), [LICENSE](LICENSE) and [NOTICE](NOTICE) for citation and upstream attribution.
