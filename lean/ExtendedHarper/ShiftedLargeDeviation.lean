import ExtendedHarper.FejerDeviationScales
import ExtendedHarper.TransferInverseBound

/-! The large-deviation estimate for the noncut, complexified
transfer product, with a single reduced rational approximant. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem normalizedOperatorLog_integrable {A : JacobiCocycle} {ω : PhaseCircle}
    (hA : Continuous A) (hd : ∀ φ, (A φ).det ≠ 0) (N : ℕ) :
    Integrable (fun φ => determinantNormalizedLog (jacobiCocycleProduct A ω N φ) N) μ₀ := by
  have he (i j : Fin 2) : Continuous (fun φ => A φ i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hdet : Continuous (fun φ => (A φ).det) := by
    simp only [Matrix.det_fin_two]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ :=
    (hdet.norm.log (fun φ => norm_ne_zero_iff.mpr (hd φ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let P := jacobiCocycleProduct A ω N
  have hp : Integrable (fun φ => Real.log ‖P φ‖) μ₀ :=
    jacobiCocycleProduct_log_norm_integrable _ _ hA (Eventually.of_forall hd) hi N
  have hp₁ : Integrable (fun φ => Real.log ‖(P φ).det‖) μ₀ :=
    (jacobiCocycleProduct_log_det_mean _ _ (Eventually.of_forall hd) hi N).1
  exact (hp.sub (hp₁.div_const 2)).div_const N

theorem integral_diff_bound_probability {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {e : ℝ} (h : ∀ x, |f x-g x| ≤ e) :
    |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)| ≤ e := by
  rw [← integral_sub hf hg]
  have hn := norm_integral_le_integral_norm (μ := μ) (fun x => f x-g x)
  exact (by simpa only [Real.norm_eq_abs] using hn : |∫ x, f x-g x ∂μ| ≤ ∫ x, |f x-g x| ∂μ).trans
    ((integral_mono (hf.sub hg).abs (integrable_const _) h).trans_eq
      (by simp [integral_const]))

end ExtendedHarper
