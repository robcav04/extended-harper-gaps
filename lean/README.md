# Lean formalisation

A Lean 4 formalisation, built on Mathlib, of every numbered result of the paper
[*The Dry Martini Problem in the Extended Harper’s Model*](../manuscript.pdf),
proved by the paper's own arguments. The whole library builds with no `sorry`, and
no declaration in it depends on an axiom beyond `propext`, `Classical.choice` and
`Quot.sound`.

| File or folder | Contents |
|---|---|
| [`ExtendedHarper/`](ExtendedHarper) | The library. Its [README](ExtendedHarper/README.md) says what each file contains. |
| [`ExtendedHarper.lean`](ExtendedHarper.lean) | Imports the whole library. |
| [`MAP.md`](MAP.md) | For each object and statement of the paper, the Lean declaration that formalises it and the file it is in. |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) | Build settings: the Lean version and the pinned Mathlib. |

The main theorem is `ExtendedHarper.extendedHarper_theorem_1_1` in
[`ExtendedHarper/MainTheorem.lean`](ExtendedHarper/MainTheorem.lean).
[`ExtendedHarper/MainResults.lean`](ExtendedHarper/MainResults.lean) restates every
numbered result of the paper under its number and prints its axioms.

## Building

The toolchain is Lean `v4.35.0-rc3`, and Mathlib is pinned at commit
`5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`. With
[elan](https://github.com/leanprover/elan) installed, from this folder:

```sh
lake exe cache get   # download Mathlib's prebuilt files
lake build
```

`lake build` compiles every module of the library. Each Lean process that imports
Mathlib needs several gigabytes of memory. On Windows, clone to a short path or run
`git config --global core.longpaths true` first. Some Mathlib paths exceed the
260-character limit, and the Mathlib checkout then fails with only the message
`git exited with code 128`.
