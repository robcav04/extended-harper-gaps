import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Separation.Connected
import ExtendedHarper.GapLawAssembly
import ExtendedHarper.JacobiDirichletLift
import ExtendedHarper.FiniteJacobiMoments
import ExtendedHarper.ProjectiveLiftComparison
import ExtendedHarper.EastwardSuspensionDrift
import ExtendedHarper.JacobiSuspensionPhase
import ExtendedHarper.JacobiFiniteEmpirical
import ExtendedHarper.JacobiSiteMeasure
import ExtendedHarper.FluxSiteContinuity
import ExtendedHarper.JacobiPointwiseIDS
import ExtendedHarper.JacobiZeroNodeLift
import ExtendedHarper.JacobiZeroNodeSturm
import ExtendedHarper.JacobiCofinalOscillation
import ExtendedHarper.DFZContinuousCircle
import ExtendedHarper.RestoringLiteralInterfaces

/-! The one-frequency gap-labelling theorem of Damanik–Fillman–Zhang applied to the
eastward Jacobi operators after taking bond moduli (Theorem 1.1, proof, Step 2). -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace ExtendedHarper
set_option maxHeartbeats 2000000
local instance gapLabelRealNormedAlgebra : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- Apply the general one-frequency DFZ theorem, with both cut cases,
to the Harper row. Taking bond moduli preserves its spectrum and IDS. -/
theorem dfz_corollary_1_3_harper_circle (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (φ : AddCircle PhasePeriod) {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ (eastwardJacobiOperator α t φ)) :
    ∃ n m : ℤ, eastwardJacobiIDS α t E = (n : ℝ)+(m : ℝ)*α := by
  let a := eastwardCircleBondSample α t
  let b := eastwardCircleSiteSample α t
  have ha (ψ : AddCircle PhasePeriod) : 0 ≤ a ψ :=
    norm_nonneg (eastwardBond α t ψ 0)
  have hE' : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b 0) := by
    dsimp only [a,b]
    rw [continuousCircleJacobi_eastward,eastwardModulusRow_spectrum α hα]
    rwa [eastwardJacobi_spectrum_eq_plane α hα] at hE
  obtain ⟨n,m,he⟩ := dfz_corollary_1_3_continuous_circle α hα a b ha E hE'
  refine ⟨n,m,?_⟩
  rw [eastwardJacobiIDS, ← integratedCount_eq_phase_mean_rowCDF]
  simpa only [a,b,continuousCircleIDS_eastward] using he

theorem eastwardJacobiLabels : EastwardJacobiLabels :=
  fun α hα t φ _ hE => dfz_corollary_1_3_harper_circle α hα t φ hE

end ExtendedHarper
