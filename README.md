# Which gaps open in the extended Harper lattice?

This repository contains the paper
[*Which gaps open in the extended Harper lattice?*](manuscript.pdf) and a Lean 4
formalisation of its main theorem, built on Mathlib. The formalisation follows the
version of the paper in this repository; both will be updated together. A companion
repository, `thouless-bandwidth`, contains the preprint *Harper's scaled band-length
density and Thouless's bandwidth limit* and its formalisation.

## What is in this repository

| File or folder | Contents |
|---|---|
| [`manuscript.pdf`](manuscript.pdf) | The paper. |
| [`lean/`](lean) | The Lean formalisation: the library, the map from the paper to the code, and the build settings. Its [README](lean/README.md) says how to build it. |
| [`LICENSE`](LICENSE) | Apache License 2.0. |

## Main result

`ExtendedHarper.extendedHarper_theorem_1_1` is Theorem 1.1 of the paper: at every
irrational flux and for all four real hopping strengths, the gap at a filling
n + mα is open exactly when none of its |m| crossing tests vanishes, and every
bounded gap has exactly one such filling. [`lean/MAP.md`](lean/MAP.md) follows the
paper step by step and names the Lean files that formalise each step.

## Building

From the [`lean/`](lean) folder, with [elan](https://github.com/leanprover/elan)
installed:

```sh
lake exe cache get   # download Mathlib's prebuilt files
lake build
```

Each Lean process that imports Mathlib needs several gigabytes of memory.

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE).
