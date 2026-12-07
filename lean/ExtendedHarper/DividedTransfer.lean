import ExtendedHarper.DiagonalJacobi
import ExtendedHarper.JacobiCircleTransfer
import ExtendedHarper.JacobiCocycleEstimates

/-! The divided transfer matrix of a complex Jacobi operator (Theorem 4.1, Step 1), used
without gauging the bonds to positive real numbers. -/

noncomputable section

namespace ExtendedHarper
open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- Transfer advancing the two consecutive (unweighted) site values. -/
def dividedJacobiStep (b bPrev : ℂ) (V : ℝ) (E : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  b⁻¹ • !![E-(V : ℂ), -conj bPrev; b, 0]

def dividedJacobiCocycle (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (E : ℂ) :
    JacobiCocycle :=
  fun φ => dividedJacobiStep (b φ) (b (φ-ω)) (V φ) E

theorem dividedJacobiStep_advances {b bPrev uPrev u uNext E : ℂ} {V : ℝ}
    (hb : b ≠ 0) (h : conj bPrev*uPrev + (V : ℂ)*u + b*uNext = E*u) :
    dividedJacobiStep b bPrev V E *ᵥ ![u,uPrev] = ![uNext,u] := by
  rw [dividedJacobiStep, Matrix.smul_mulVec]
  funext i
  fin_cases i <;> simp only [Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
  · change b⁻¹*((E-(V : ℂ))*u + (-conj bPrev)*uPrev) = uNext
    have hh : (E-(V : ℂ))*u + (-conj bPrev)*uPrev = b*uNext := by
      linear_combination -h
    rw [hh, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  · change b⁻¹*(b*u + 0*uPrev) = u
    rw [zero_mul, add_zero, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]

theorem dividedJacobiStep_det {b bPrev : ℂ} {V : ℝ} {E : ℂ} (hb : b ≠ 0) :
    (dividedJacobiStep b bPrev V E).det = conj bPrev / b := by
  simp [dividedJacobiStep, Matrix.det_fin_two, smul_eq_mul, hb, div_eq_mul_inv]
  ring

theorem dividedJacobiStep_log_det {b bPrev : ℂ} {V : ℝ} {E : ℂ}
    (hb : b ≠ 0) (hp : bPrev ≠ 0) :
    Real.log ‖(dividedJacobiStep b bPrev V E).det‖ =
      Real.log ‖bPrev‖ - Real.log ‖b‖ := by
  rw [dividedJacobiStep_det hb, norm_div, Complex.norm_conj,
    Real.log_div (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hb)]

set_option maxHeartbeats 1000000 in
/-- Phase invariance gives zero mean log determinant, including isolated cuts
as long as their union of trajectories is null. -/
theorem dividedJacobiCocycle_log_det_mean (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (ω : 𝕋) (E : ℂ) (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖b φ‖) μ₀) :
    Integrable (fun φ => Real.log ‖(dividedJacobiCocycle b V ω E φ).det‖) μ₀ ∧
      (∫ φ, Real.log ‖(dividedJacobiCocycle b V ω E φ).det‖ ∂μ₀) = 0 := by
  let f : 𝕋 → ℝ := fun φ => Real.log ‖b φ‖
  have hT : MeasurePreserving (fun φ : 𝕋 => φ - ω) μ₀ μ₀ := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μ₀ (-ω)
  have hp : ∀ᵐ φ ∂μ₀, b (φ-ω) ≠ 0 := hT.quasiMeasurePreserving.ae
    (p := fun φ => b φ ≠ 0) hb
  have he : (fun φ => Real.log ‖(dividedJacobiCocycle b V ω E φ).det‖) =ᵐ[μ₀]
      fun φ => f (φ-ω) - f φ := by
    filter_upwards [hb, hp] with φ ha hb'
    exact dividedJacobiStep_log_det ha hb'
  have hfi : Integrable f μ₀ := hi
  have hj : Integrable (f ∘ fun φ : 𝕋 => φ-ω) μ₀ := hT.integrable_comp_of_integrable hfi
  have hj' : Integrable (fun φ : 𝕋 => f (φ-ω)) μ₀ := hj
  refine ⟨(hj'.sub hfi).congr he.symm, ?_⟩
  calc
    (∫ φ, Real.log ‖(dividedJacobiCocycle b V ω E φ).det‖ ∂μ₀)
        = ∫ φ, f (φ-ω)-f φ ∂μ₀ := integral_congr_ae he
    _ = (∫ φ, f (φ-ω) ∂μ₀) - ∫ φ, f φ ∂μ₀ := integral_sub hj' hfi
    _ = 0 := by
      simp only [sub_eq_add_neg, integral_add_right_eq_self (μ := μ₀) f, add_neg_cancel]

/-- Rescaling the coefficients and energy by one nonzero real number
does not change the divided transfer. -/
theorem dividedJacobiStep_scale {q : ℝ} (hq : q ≠ 0) (b bPrev : ℂ)
    (V : ℝ) (E : ℂ) :
    dividedJacobiStep ((q : ℂ)*b) ((q : ℂ)*bPrev) (q*V) ((q : ℂ)*E) =
      dividedJacobiStep b bPrev V E := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  ext i j
  fin_cases i <;> fin_cases j
  · change ((q : ℂ)*b)⁻¹ * ((q : ℂ)*E - ((q*V : ℝ) : ℂ)) =
      b⁻¹ * (E - (V : ℂ))
    rw [Complex.ofReal_mul, ← mul_sub, mul_inv]
    calc
      (q : ℂ)⁻¹*b⁻¹*((q : ℂ)*(E-(V : ℂ))) =
          ((q : ℂ)⁻¹*(q : ℂ))*(b⁻¹*(E-(V : ℂ))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hq', one_mul]
  · change ((q : ℂ)*b)⁻¹ * (-conj ((q : ℂ)*bPrev)) = b⁻¹ * (-conj bPrev)
    rw [map_mul, Complex.conj_ofReal, ← mul_neg, mul_inv]
    calc
      (q : ℂ)⁻¹*b⁻¹*((q : ℂ)*(-conj bPrev)) =
          ((q : ℂ)⁻¹*(q : ℂ))*(b⁻¹*(-conj bPrev)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hq', one_mul]
  · change ((q : ℂ)*b)⁻¹ * ((q : ℂ)*b) = b⁻¹*b
    rw [mul_inv]
    calc
      (q : ℂ)⁻¹*b⁻¹*((q : ℂ)*b) = ((q : ℂ)⁻¹*(q : ℂ))*(b⁻¹*b) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hq', one_mul]
  · change ((q : ℂ)*b)⁻¹ * (0 : ℂ) = b⁻¹ * (0 : ℂ)
    simp

/-- A zero mean logarithmic determinant gives a nonnegative top exponent of the divided
transfer (Theorem 4.1, Step 1). The existence of the limit and the integrability of the
products are hypotheses. -/
theorem dividedJacobi_growth_nonneg (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (E : ℂ) (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖b φ‖) μ₀)
    (A : JacobiCocycle) (hAeq : A = dividedJacobiCocycle b V ω E)
    (hI : ∀ n, Integrable (fun φ => Real.log ‖jacobiCocycleProduct A ω n φ‖) μ₀)
    {L : ℝ} (hL : Tendsto (fun n : ℕ => jacobiCocycleLogMean A ω n/(n : ℝ))
      atTop (𝓝 L)) : 0 ≤ L := by
  have hT : MeasurePreserving (fun φ : 𝕋 => φ-ω) μ₀ μ₀ := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μ₀ (-ω)
  have hp : ∀ᵐ φ ∂μ₀, b (φ-ω) ≠ 0 := hT.quasiMeasurePreserving.ae
    (p := fun φ => b φ ≠ 0) hb
  have hA : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0 := by
    filter_upwards [hb,hp] with φ hφ hp'
    rw [hAeq]
    change (dividedJacobiStep (b φ) (b (φ-ω)) (V φ) E).det ≠ 0
    rw [dividedJacobiStep_det hφ]
    exact div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hp') hφ
  have hM : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ ∧
      (∫ φ, Real.log ‖(A φ).det‖ ∂μ₀) = 0 := by
    rw [hAeq]
    exact dividedJacobiCocycle_log_det_mean b V ω E hb hi
  have hf : Tendsto (fun n : ℕ => (-Real.log 2/2)/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto
        (fun n : ℕ => (n : ℝ)) atTop atTop) |>.const_mul (-Real.log 2/2)
  apply le_of_tendsto_of_tendsto hf hL
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hd,hm⟩ := jacobiCocycleProduct_log_det_mean A ω hA hM.1 n
  have hJ : Integrable (fun φ => Real.log 2+2*Real.log ‖jacobiCocycleProduct A ω n φ‖) μ₀ :=
    (integrable_const _).add ((hI n).const_mul 2)
  have h := integral_mono_ae hd hJ
    ((jacobiCocycleProduct_det_ae_ne_zero A ω hA n).mono fun φ hφ =>
      matrix_two_log_det_le _ hφ)
  rw [hm, hM.2, mul_zero, integral_add (integrable_const _) ((hI n).const_mul 2),
    integral_const_mul] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  exact div_le_div_of_nonneg_right (by
    change 0 ≤ Real.log 2+2*jacobiCocycleLogMean A ω n at h
    linarith) hn'.le

end ExtendedHarper
