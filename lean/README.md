# Lean formalisation

A Lean 4 formalisation, built on Mathlib, of Theorem 1.1 of the manuscript
[*Which gaps open in the extended Harper lattice?*](../manuscript.pdf), following the
manuscript's own proof. It follows the version of the manuscript in this repository;
both will be updated together.

| File or folder | Contents |
|---|---|
| [`ExtendedHarper/`](ExtendedHarper) | The library. Its [README](ExtendedHarper/README.md) describes some of its files. |
| [`ExtendedHarper.lean`](ExtendedHarper.lean) | Imports the whole library. |
| [`MAP.md`](MAP.md) | The manuscript step by step, with the Lean files that formalise each step. |
| [`ProofDependencies.lean`](ProofDependencies.lean) | A check, run after building, of the declarations the main theorem's proof uses. |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) | Build settings: the Lean version and the pinned Mathlib. |

The main theorem is `ExtendedHarper.extendedHarper_theorem_1_1`.

## Building

Mathlib is pinned at commit `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`. With
[elan](https://github.com/leanprover/elan) installed, from this folder:

```sh
lake exe cache get   # download Mathlib's prebuilt files
lake build
lake env lean --run ProofDependencies.lean
```

To see the theorem and the axioms it depends on after building:

```lean
import ExtendedHarper

#check ExtendedHarper.extendedHarper_theorem_1_1
#print axioms ExtendedHarper.extendedHarper_theorem_1_1
```
