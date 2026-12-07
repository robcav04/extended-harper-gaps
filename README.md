# The Dry Martini Problem in the Extended Harper’s Model

This repository contains the paper
[*The Dry Martini Problem in the Extended Harper’s Model*](manuscript.pdf)
(6 December 2026) and its Lean 4 formalisation, built on Mathlib. Every numbered
result of the paper, with the assertions of its examples and remarks, is stated in
Lean and proved by the paper's own argument. The published theorems that the proofs
use, among them the zero-exponent theorem of Jitomirskaya and Marx, gap labelling and
the Thouless formula, are also proved in Lean rather than assumed.

The whole library builds with no `sorry`, and no declaration in it depends on an
axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

The paper's twin is the preprint *Harper's scaled band-length density and Thouless's
bandwidth limit*. That preprint and its formalisation are in the repository
[`thouless-bandwidth`](https://github.com/robcav04/thouless-bandwidth).

## What is in this repository

| File or folder | Contents |
|---|---|
| [`manuscript.pdf`](manuscript.pdf) | The paper. |
| [`lean/`](lean) | The Lean formalisation: the library, the map from the paper to the code, and the build settings. Its [README](lean/README.md) says how to build it. |
| [`LICENSE`](LICENSE) | Apache License 2.0. |

## Main results

In [`lean/ExtendedHarper/MainTheorem.lean`](lean/ExtendedHarper/MainTheorem.lean):

- `ExtendedHarper.extendedHarper_theorem_1_1`: Theorem 1.1, the gap test. At every
  irrational flux α and for all real hopping strengths a, b, c, d, the gap at
  filling N = n₀ + m₀α is open exactly when the test polynomial is nonzero at each
  of the |m₀| midpoint angles. Every bounded gap of the spectrum is the gap of
  exactly one such filling.
- `ExtendedHarper.extendedHarper_gap_test`: the same theorem with the test
  polynomial written as in the paper, for each choice of a largest entry among
  a, b and c + d.
- `ExtendedHarper.extendedHarper_bounded_component_label`: the last sentence of
  Theorem 1.1 for connected components. Each bounded component of the complement
  of the spectrum is the open interval between the gap edges at its one filling.

[`lean/ExtendedHarper/MainResults.lean`](lean/ExtendedHarper/MainResults.lean)
restates every numbered result of the paper under its number, in the paper's order,
and prints the axioms of each (`#print axioms`).

[`lean/MAP.md`](lean/MAP.md) lists each object and statement of the paper with the
Lean declaration that formalises it and the file it is in. The library's
[guide](lean/ExtendedHarper/README.md) says what each file contains.

## Building

From the [`lean/`](lean) folder, with [elan](https://github.com/leanprover/elan)
installed:

```sh
lake exe cache get   # download Mathlib's prebuilt files
lake build
```

The toolchain is Lean `v4.35.0-rc3` and Mathlib is pinned at commit
`5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`. Each Lean process that imports Mathlib
needs several gigabytes of memory. On Windows, clone to a short path or run
`git config --global core.longpaths true` first. Some Mathlib paths exceed the
260-character limit, and the Mathlib checkout then fails with only the message
`git exited with code 128`.

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE). The proofs follow the arguments of
the paper, which credits the published results they use.
