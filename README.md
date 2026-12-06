# Which gaps open in the extended Harper lattice?: Lean formalisation

This repository will hold a Lean 4 formalisation, built on Mathlib, of the paper
*Which gaps open in the extended Harper lattice?*, and the paper itself. It takes
the same form as the companion repository `thouless-bandwidth-lean`, which
formalises the preprint *Harper's scaled band-length density and Thouless's
bandwidth limit*.

## What is in this repository

| File or folder | Contents |
|---|---|
| `paper.pdf` | The paper (to come). |
| The Lean library folder | The formalisation, with a README saying what each file and folder contains (to come). |
| `MAP.md` | For each numbered item of the paper, the Lean declarations that state and prove it (to come). |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Build settings: the Lean version and the pinned Mathlib (to come). |
| [`LICENSE`](LICENSE) | Apache License 2.0. |
| [`.gitignore`](.gitignore) | Build folders kept out of the repository. |

## Status

In preparation. The paper is being finalised. The formalisation will state every
numbered result of the final text in Lean and prove it by the paper's own argument.
It will be added once the whole library builds with no `sorry` and no declaration
depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE).
