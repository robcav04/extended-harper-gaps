import ExtendedHarper.ShiftedLargeDeviation
import ExtendedHarper.AvalancheScaleStep

/-! The integrated avalanche step for the shifted transfer family. The modulus
normalisation is used for products; the analytic transfer itself is kept. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1400000

theorem continuous_avalancheNormalize_comp {A : JacobiCocycle}
    (hc : Continuous A) (hn : ∀ φ, (A φ).det ≠ 0) :
    Continuous (avalancheNormalize ∘ A) := by
  have he (i j : Fin 2) : Continuous (fun φ => A φ i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc)
  have hd : Continuous (fun φ => ‖(A φ).det‖) := by
    simp only [Matrix.det_fin_two]
    exact (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).norm
  have hsq : Continuous (fun φ => Real.sqrt ‖(A φ).det‖) := Real.continuous_sqrt.comp hd
  have hi := hsq.inv₀ (fun φ => (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hn φ))).ne')
  exact (Complex.continuous_ofReal.comp hi).smul hc

theorem integral_pointGrowth (A : JacobiCocycle) (ω : PhaseCircle) (N : ℕ) :
    (∫ φ, pointGrowth A ω N φ ∂μ₀) = finiteGrowth A ω N := by
  unfold pointGrowth finiteGrowth jacobiCocycleLogMean
  rw [integral_div]

end ExtendedHarper
