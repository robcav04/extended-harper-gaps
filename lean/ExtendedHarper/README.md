# The Lean library

The main theorem is `ExtendedHarper.extendedHarper_theorem_1_1`, Theorem 1.1 of the [manuscript](../../manuscript.pdf): the prescribed-filling opening and closing criterion, and the unique classification of every bounded gap. [`MAP.md`](../MAP.md) follows the manuscript step by step and names the files that formalise each step. Some of the files in this folder:

- `ExtendedHarper.Reflection.signed_reflection_product` checks the finite
  signed amplitude identity independently, by moving one root factor of each forward hop.
  It is a cross-check, not the manuscript’s tridiagonal determinant proof. The formal
  series are arithmetic, not an analytic infinite-volume approximation.
- `ExtendedHarper.Reflection.signed_product_irrational` specializes to the
  irrational field and proves the needed interior detunings. `raw_eq_paperForward`
  verifies the original single/double-hop polynomial; `paired_mark` is the
  signed product of opposite-angle factors.
- `ExtendedHarper.ReflectionDeterminant` checks the manuscript’s tridiagonal
  determinant by the inverse-power Vandermonde basis, at irrational flux.
- `ExtendedHarper.ReflectionTilings` connects the manuscript's actual
  double-hop detuning and tiling expansion to that signed determinant.
- `ExtendedHarper.Operator` gives the bounded four-hop operator in the paper's
  symmetric gauge, including its Weyl product, adjoint, and explicit pointwise
  action.
- `ExtendedHarper.GapLaw` is the exact theorem statement. Its IDS uses a
  decreasing family of continuous cutoffs.
- `ExtendedHarper.SiteMeasure` constructs the origin spectral probability and
  proves that its closed CDF equals the cutoff definition, including at atoms.
- `ExtendedHarper.MagneticTrace` proves origin-trace cyclicity on the norm-closed
  algebra of magnetic translations.
- `ExtendedHarper.Covariance` proves full spectral support of the site
  probability using the commuting opposite translations.
- `ExtendedHarper.GapRigidity` proves the projection intertwining and
  exact trace equality when two projections are less than one apart.
- `ExtendedHarper.FermiProjection` carries that supplementary projection
  proof through to local constancy of the actual count.
- `ExtendedHarper.LandauGauge` checks the Landau and symmetric-gauge
  equivalence for the straight hops and the axial magnetic relation.
- `ExtendedHarper.GapEdges` identifies bounded gaps with the manuscript's
  two quantile edges and checks uniqueness of the irrational integer label.
- `ExtendedHarper.MirrorResponse` proves the central resolvent is nonzero
  by the manuscript's left-half sign change.
- `ExtendedHarper.TraceDerivative` checks (2.2) for the magnetic trace,
  starting from the product rule and integrating polynomial approximants.
- `ExtendedHarper.RestoringParameters` checks the restoring coordinates,
  their root bound and the strict interior approach used for cancellations.
