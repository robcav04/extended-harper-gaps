import ExtendedHarper.UndividedLyapunov
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! Periodic growth is logarithmic spectral radius per period.
Integrable log determinants give the domination needed for averaging
the rational phase orbits in §4.2. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator ENNReal

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

abbrev TransferMatrix := Matrix (Fin 2) (Fin 2) ℂ

theorem matrix_spectralRadius_pos (M : TransferMatrix) (hM : M.det ≠ 0) :
    0 < (spectralRadius ℂ M).toReal := by
  have ht : spectralRadius ℂ M ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm M)
  obtain ⟨v,hv⟩ := spectrum.nonempty M
  have hv' : v ≠ 0 := fun he => spectrum.zero_notMem ℂ
    ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hM)) (he ▸ hv)
  have hle : (‖v‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le v (le_iSup_of_le hv le_rfl)
  exact ENNReal.toReal_pos (ne_of_gt ((by simpa using norm_pos_iff.mpr hv' : (0 : ℝ≥0∞) < ‖v‖₊).trans_le hle)) ht

theorem log_matrix_powers_tendsto (M : TransferMatrix) (hM : M.det ≠ 0) :
    Tendsto (fun n : ℕ => Real.log ‖M^n‖ / n) atTop
      (𝓝 (Real.log ((spectralRadius ℂ M).toReal))) := by
  have ht : spectralRadius ℂ M ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm M)
  have hg := (ENNReal.tendsto_toReal ht).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M)
  have hg' : Tendsto (fun n : ℕ => ‖M^n‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 (spectralRadius ℂ M).toReal) := by
    have he (n : ℕ) : (ENNReal.ofReal (‖M^n‖ ^ (1 / (n : ℝ)))).toReal = ‖M^n‖ ^ (1 / (n : ℝ)) :=
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
    exact hg.congr he
  apply (hg'.log (matrix_spectralRadius_pos M hM).ne').congr
  intro n
  have hp : 0 < ‖M^n‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hdet : (M^n).det ≠ 0 := by rw [Matrix.det_pow]; exact pow_ne_zero _ hM
    exact hdet (by rw [h,Matrix.det_zero])
  rw [Real.log_rpow hp,one_div,div_eq_mul_inv,mul_comm]

private theorem log_matrix_powers_bound (M : TransferMatrix) (hM : M.det ≠ 0) (n : ℕ) :
    |Real.log ‖M^n‖ / (n : ℝ)| ≤ |Real.log ‖M.det‖| + Real.log 2 + |Real.log ‖M‖| := by
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases hn : n = 0
  · simp only [hn,Nat.cast_zero,div_zero,abs_zero]
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hdet : (M^n).det ≠ 0 := by rw [Matrix.det_pow]; exact pow_ne_zero _ hM
  have hlow := matrix_two_log_det_le (M^n) hdet
  rw [Matrix.det_pow,norm_pow,Real.log_pow] at hlow
  have hpos : 0 < ‖M^n‖ := norm_pos_iff.mpr (fun h => hdet (by rw [h,Matrix.det_zero]))
  have hup := Real.log_le_log hpos (norm_pow_le M n)
  rw [Real.log_pow] at hup
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ hn').mpr
    nlinarith [neg_abs_le (Real.log ‖M.det‖), abs_nonneg (Real.log ‖M.det‖),
      abs_nonneg (Real.log ‖M‖), mul_nonneg (sub_nonneg.mpr h1) h₂,
      mul_nonneg hn'.le (abs_nonneg (Real.log ‖M‖))]
  · apply (div_le_iff₀ hn').mpr
    nlinarith [le_abs_self (Real.log ‖M‖),mul_nonneg hn'.le h₂,
      mul_nonneg hn'.le (abs_nonneg (Real.log ‖M.det‖)),
      mul_nonneg hn'.le (sub_nonneg.mpr (le_abs_self (Real.log ‖M‖)))]

/-- At periodic frequency the phase-averaged growth rate equals the
phase average of log spectral radius of the period matrix, divided
by the period. This is the rational Lyapunov identity. -/
theorem periodicJacobiGrowth (A : JacobiCocycle) (ω : AddCircle PhasePeriod) (q : ℕ)
    (hq : 0 < q) (hω : q • ω = 0) (hc : Continuous A)
    (hA : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀)
    (L : ℝ)
    (hL : Tendsto (fun n : ℕ => jacobiCocycleLogMean A ω n / n) atTop (𝓝 L)) :
    L = (q : ℝ)⁻¹ * ∫ φ, Real.log (spectralRadius ℂ (jacobiCocycleProduct A ω q φ)).toReal ∂μ₀ := by
  let M := jacobiCocycleProduct A ω q
  have hMc : Continuous M := continuous_jacobiCocycleProduct hc ω q
  have hMi : Integrable (fun φ => Real.log ‖M φ‖) μ₀ :=
    jacobiCocycleProduct_log_norm_integrable A ω hc hA hi q
  have hMd : Integrable (fun φ => Real.log ‖(M φ).det‖) μ₀ :=
    (jacobiCocycleProduct_log_det_mean A ω hA hi q).1
  have hMne : ∀ᵐ φ ∂μ₀, (M φ).det ≠ 0 :=
    jacobiCocycleProduct_det_ae_ne_zero A ω hA q
  let F (n : ℕ) (φ : AddCircle PhasePeriod) := Real.log ‖(M φ)^n‖ / (n : ℝ)
  let g (φ : AddCircle PhasePeriod) := Real.log (spectralRadius ℂ (M φ)).toReal
  let B (φ : AddCircle PhasePeriod) := |Real.log ‖(M φ).det‖| + Real.log 2 + |Real.log ‖M φ‖|
  have hB : Integrable B μ₀ := (hMd.abs.add (integrable_const _)).add hMi.abs
  have hfm (n : ℕ) : AEStronglyMeasurable (F n) μ₀ := by
    exact ((Real.measurable_log.comp (hMc.pow n).norm.measurable).div measurable_const).aestronglyMeasurable
  have hfb (n : ℕ) : ∀ᵐ φ ∂μ₀, ‖F n φ‖ ≤ B φ :=
    hMne.mono fun φ hφ => by simpa only [Real.norm_eq_abs] using log_matrix_powers_bound (M φ) hφ n
  have hfl : ∀ᵐ φ ∂μ₀, Tendsto (fun n => F n φ) atTop (𝓝 (g φ)) :=
    hMne.mono fun φ hφ => log_matrix_powers_tendsto (M φ) hφ
  have hconv := (tendsto_integral_of_dominated_convergence B hfm hB hfb hfl).const_mul ((q : ℝ)⁻¹)
  have hsub : Tendsto (fun n : ℕ => n*q) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a] with n hn
    exact hn.trans (by calc n = n*1 := by simp
                          _ ≤ n*q := Nat.mul_le_mul_left _ hq)
  have hcomp := hL.comp hsub
  have hval (n : ℕ) : (q : ℝ)⁻¹ * (∫ φ, F n φ ∂μ₀) =
      jacobiCocycleLogMean A ω (n*q) / ((n*q : ℕ) : ℝ) := by
    unfold F jacobiCocycleLogMean
    simp_rw [jacobiCocycleProduct_mul_period A ω q hω n]
    unfold M
    push_cast
    simp_rw [div_eq_inv_mul]
    rw [integral_const_mul,← mul_assoc,mul_inv_rev]
  exact tendsto_nhds_unique hcomp (hconv.congr hval)

theorem rational_undividedLyapunov_eq_spectralRadius_mean (p : ℤ) (q : ℕ) (hq : 0 < q)
    {C : ℝ} (hC : 0 < C) (D x y s : ℝ) (z : ℂ) :
    undividedLyapunov hC D x y s (rationalFlux p q) z =
      (q : ℝ)⁻¹ * ∫ φ,
        Real.log (spectralRadius ℂ (jacobiCocycleProduct
          (undividedCircleTransfer C D x y s (rationalFlux p q) z)
          (longitudinalRotation (rationalFlux p q) 1) q φ)).toReal ∂μ₀ :=
  periodicJacobiGrowth _ _ q hq (rationalRotation_period p q hq)
    (undividedCircleTransfer_continuous C D x y s (rationalFlux p q) z)
    (undividedCircleTransfer_det_ae_ne_zero hC D x y s (rationalFlux p q) z)
    (undividedCircleTransfer_log_det_integrable C D x y s (rationalFlux p q) z)
    _ (tendsto_undividedLyapunov hC D x y s (rationalFlux p q) z)

#print axioms rational_undividedLyapunov_eq_spectralRadius_mean
#print axioms log_matrix_powers_tendsto
#print axioms periodicJacobiGrowth

end ExtendedHarper
