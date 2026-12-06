import ExtendedHarper.JacobiCocycleEstimates

/-! Positive scalar normalization for applying the determinant-modulus-one
avalanche principle to nonsingular complex blocks. This is a matrix
estimate on each orbit, not an assertion that the normalized map is
holomorphic. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def avalancheNormalize (A : M₂) : M₂ :=
  (((Real.sqrt ‖A.det‖)⁻¹ : ℝ) : ℂ) • A

theorem avalancheNormalize_det_norm (A : M₂) (hA : A.det ≠ 0) :
    ‖(avalancheNormalize A).det‖ = 1 := by
  have hpos := norm_pos_iff.mpr hA
  unfold avalancheNormalize
  rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hpos.le,
    inv_mul_cancel₀ hpos.ne']

theorem avalancheNormalize_mul (A B : M₂) :
    avalancheNormalize (A * B) = avalancheNormalize A * avalancheNormalize B := by
  unfold avalancheNormalize
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.det_mul, norm_mul,
    Real.sqrt_mul (norm_nonneg _), mul_inv, Complex.ofReal_mul]

theorem avalancheNormalize_logNorm (A : M₂) (hA : A.det ≠ 0) :
    Real.log ‖avalancheNormalize A‖ = Real.log ‖A‖ - Real.log ‖A.det‖ / 2 := by
  have hpos := norm_pos_iff.mpr hA
  have hA' : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr (fun hz => hA (by simp [hz]))
  unfold avalancheNormalize
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 hpos).ne') hA', Real.log_inv,
    Real.log_sqrt hpos.le,sub_eq_add_neg,add_comm]

theorem avalancheNormalize_product (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (n : ℕ) (φ : AddCircle PhasePeriod) :
    avalancheNormalize (jacobiCocycleProduct A ω n φ) =
      jacobiCocycleProduct (avalancheNormalize ∘ A) ω n φ := by
  induction n with
  | zero => simp [jacobiCocycleProduct,avalancheNormalize]
  | succ n ih =>
    rw [jacobiCocycleProduct,jacobiCocycleProduct,avalancheNormalize_mul,ih]
    rfl

theorem avalancheNormalize_logMean (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hA : Continuous A) (ha : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀) (n : ℕ) :
    jacobiCocycleLogMean (avalancheNormalize ∘ A) ω n =
      jacobiCocycleLogMean A ω n -
        (n : ℝ) * (∫ φ, Real.log ‖(A φ).det‖ ∂μ₀) / 2 := by
  obtain ⟨hd,hm⟩ := jacobiCocycleProduct_log_det_mean A ω ha hi n
  have he := jacobiCocycleProduct_log_norm_integrable A ω hA ha hi n
  unfold jacobiCocycleLogMean
  simp_rw [← avalancheNormalize_product]
  calc
    _ = ∫ φ, Real.log ‖jacobiCocycleProduct A ω n φ‖ -
        Real.log ‖(jacobiCocycleProduct A ω n φ).det‖ / 2 ∂μ₀ := by
      apply integral_congr_ae
      filter_upwards [jacobiCocycleProduct_det_ae_ne_zero A ω ha n] with φ hφ
      exact avalancheNormalize_logNorm _ hφ
    _ = _ := by rw [integral_sub he (hd.div_const 2),integral_div,hm]

#print axioms avalancheNormalize_logMean
end ExtendedHarper
