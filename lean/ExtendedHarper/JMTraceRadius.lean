import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import ExtendedHarper.PeriodRadiusContinuity

/-! The uniform scalar comparison between the period growth and the
trace, for determinant-one monodromy in the integer acceleration proof. -/

noncomputable section
namespace ExtendedHarper

open scoped Matrix Matrix.Norms.L2Operator ENNReal
open Real

/-- The two eigenvalues are (w,w^{-1}), so the trace approximates
the larger log modulus with absolute error at most `log 2`. -/
theorem jm_log_spectralRadius_sub_posLog_trace_le (A : TransferMatrix)
    (hA : A.det = 1) :
    |Real.log (spectralRadius ℂ A).toReal - log⁺ ‖A.trace‖| ≤ Real.log 2 := by
  obtain ⟨w, hw, hρ⟩ := spectrum.exists_nnnorm_eq_spectralRadius A
  have hw0 : w ≠ 0 := fun h =>
    spectrum.zero_notMem ℂ ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [hA])) (h ▸ hw)
  have hc := transferMatrix_spectral_det_zero A hw
  rw [transferMatrix_det_characteristic, hA] at hc
  have ht : A.trace = w + w⁻¹ := by
    field_simp
    linear_combination -hc
  have hwi : w⁻¹ ∈ spectrum ℂ A := by
    apply transferMatrix_spectral_mem_of_det_zero A
    rw [transferMatrix_det_characteristic, ht, hA]
    ring_nf
    simp [hw0]
  have hnorm : ‖w⁻¹‖ ≤ ‖w‖ := by
    have h : (‖w⁻¹‖₊ : ℝ≥0∞) ≤ (‖w‖₊ : ℝ≥0∞) := by
      rw [hρ, spectralRadius_eq_of_unital]
      exact le_iSup_of_le _ (le_iSup_of_le hwi le_rfl)
    exact_mod_cast (ENNReal.coe_le_coe.mp h)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hrad_ge : 1 ≤ ‖w‖ := by
    have hi : (‖w‖)⁻¹ ≤ ‖w‖ := by simpa only [norm_inv] using hnorm
    have hh : 1 ≤ ‖w‖ * ‖w‖ := (div_le_iff₀ hwpos).mp (by simpa only [one_div] using hi)
    nlinarith
  have hinv_le : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ hwpos).2 (by simpa using hrad_ge)
  have hupper : max 1 ‖A.trace‖ ≤ 2 * ‖w‖ := by
    apply max_le (by linarith)
    rw [ht]
    exact (norm_add_le _ _).trans (by linarith)
  have hlower : ‖w‖ ≤ 2 * max 1 ‖A.trace‖ := by
    have he : w = A.trace - w⁻¹ := by rw [ht, add_sub_cancel_right]
    calc
      ‖w‖ = ‖A.trace - w⁻¹‖ := congrArg norm he
      _ ≤ ‖A.trace‖ + ‖w⁻¹‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [le_max_left 1 ‖A.trace‖, le_max_right 1 ‖A.trace‖]
  have hmaxpos : 0 < max 1 ‖A.trace‖ := zero_lt_one.trans_le (le_max_left ..)
  have hr : (spectralRadius ℂ A).toReal = ‖w‖ := (congrArg ENNReal.toReal hρ).symm
  rw [hr, posLog_eq_log_max_one (norm_nonneg _), abs_le]
  have hl := Real.log_le_log hwpos hlower
  have hu := Real.log_le_log hmaxpos hupper
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hmaxpos.ne'] at hl
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hwpos.ne'] at hu
  constructor <;> linarith

open MeasureTheory Filter Topology

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- At a periodic frequency the phase-averaged growth differs from the
normalized trace positive-log mean by at most one period's log-two loss. -/
theorem jm_periodicLyapunov_sub_trace_mean_le (A : JacobiCocycle)
    (ω : AddCircle PhasePeriod) (q : ℕ) (hq : 0 < q) (hω : q • ω = 0)
    (hc : Continuous A) (hA : ∀ φ, (A φ).det = 1) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => jacobiCocycleLogMean A ω n / n) atTop (𝓝 L)) :
    |L - (q : ℝ)⁻¹ * ∫ φ, log⁺ ‖(jacobiCocycleProduct A ω q φ).trace‖ ∂μ₀| ≤
      (q : ℝ)⁻¹ * Real.log 2 := by
  let M := jacobiCocycleProduct A ω q
  have hMc : Continuous M := continuous_jacobiCocycleProduct hc ω q
  have hd : ∀ φ, (M φ).det = 1 := by
    intro φ
    simp [M, jacobiCocycleProduct_det, hA]
  have hrad (φ) : periodRadiusFromTrace 1 (M φ).trace = (spectralRadius ℂ (M φ)).toReal := by
    apply periodRadiusFromTrace_eq (M φ) zero_lt_one
    simpa using hd φ
  have ht : Continuous (fun φ => (M φ).trace) :=
    hMc.matrix_trace
  have hf : Continuous (fun φ => Real.log (spectralRadius ℂ (M φ)).toReal) := by
    simp_rw [← hrad]
    apply Continuous.log (continuous_periodRadiusFromTrace.comp (continuous_const.prodMk ht))
    intro φ
    change periodRadiusFromTrace 1 (M φ).trace ≠ 0
    rw [hrad]
    exact (matrix_spectralRadius_pos _ (by rw [hd]; exact one_ne_zero)).ne'
  have hg : Continuous (fun φ => log⁺ ‖(M φ).trace‖) :=
    Real.continuous_posLog.comp ht.norm
  have he := periodicJacobiGrowth A ω q hq hω hc
    (Filter.Eventually.of_forall (fun φ => by rw [hA]; exact one_ne_zero))
    (by simpa only [hA, norm_one, Real.log_one] using (integrable_const (0 : ℝ) (μ := μ₀))) L hL
  rw [he, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change |(∫ φ, Real.log (spectralRadius ℂ (M φ)).toReal ∂μ₀) -
    (∫ φ, log⁺ ‖(M φ).trace‖ ∂μ₀)| ≤ _
  rw [← integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  calc
    _ ≤ ∫ φ, |Real.log (spectralRadius ℂ (M φ)).toReal - log⁺ ‖(M φ).trace‖| ∂μ₀ :=
      by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ₀)
        (fun φ => Real.log (spectralRadius ℂ (M φ)).toReal - log⁺ ‖(M φ).trace‖))
    _ ≤ ∫ _ : AddCircle PhasePeriod, Real.log 2 ∂μ₀ := by
      apply integral_mono ((hf.sub hg).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const _)
      exact fun φ => jm_log_spectralRadius_sub_posLog_trace_le (M φ) (hd φ)
    _ = _ := by simp

end ExtendedHarper
