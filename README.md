# Which gaps open in the extended Harper lattice?: Lean formalisation

This repository will hold a Lean 4 formalisation, built on Mathlib, of the paper
*Which gaps open in the extended Harper lattice?*, together with the paper itself
as a PDF. It follows the form of the companion repository `thouless-bandwidth-lean`,
which formalises the preprint *Harper's scaled band-length density and Thouless's
bandwidth limit*.

## Status

In preparation. The paper is being finalised. The formalisation will state every
numbered result of the final text in Lean and prove it by the paper's own argument.
It will be added, with a map from the paper's numbered items to their Lean
declarations, once the whole library builds with no `sorry` and no declaration
depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE).
