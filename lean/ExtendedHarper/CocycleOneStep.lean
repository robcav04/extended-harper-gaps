import ExtendedHarper.JacobiCocycleEstimates

/-! The single-rotation variation bound for finite-scale log norms, as used
in the Bourgain–Jitomirskaya large-deviation step. Its hypotheses allow
complex nonsingular matrices, not just Schrödinger transfers. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator
open Matrix

theorem jacobiCocycleProduct_shift_mul (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (n : ℕ) (φ : AddCircle PhasePeriod) :
    jacobiCocycleProduct A ω n (φ+ω) * A φ =
      A (φ+n • ω) * jacobiCocycleProduct A ω n φ := by
  have h := jacobiCocycleProduct_add A ω 1 n φ
  simpa [Nat.add_comm 1 n,jacobiCocycleProduct] using h.symm

theorem jacobiCocycleProduct_det_ne_zero (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hA : ∀ φ, (A φ).det ≠ 0) (n : ℕ) (φ : AddCircle PhasePeriod) :
    (jacobiCocycleProduct A ω n φ).det ≠ 0 := by
  rw [jacobiCocycleProduct_det]
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hA _)

theorem jacobiCocycle_logNorm_rotation_le (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hA : ∀ φ, (A φ).det ≠ 0) {K : ℝ} (hK : 1 ≤ K)
    (hN : ∀ φ, ‖A φ‖ ≤ K) (hI : ∀ φ, ‖(A φ)⁻¹‖ ≤ K)
    (n : ℕ) (φ : AddCircle PhasePeriod) :
    |Real.log ‖jacobiCocycleProduct A ω n (φ+ω)‖ -
      Real.log ‖jacobiCocycleProduct A ω n φ‖| ≤ 2*Real.log K := by
  let P := jacobiCocycleProduct A ω n φ
  let Q := jacobiCocycleProduct A ω n (φ+ω)
  let L := A φ
  let R := A (φ+n • ω)
  have hpQ : Q * L = R * P := jacobiCocycleProduct_shift_mul A ω n φ
  have huL : IsUnit L.det := isUnit_iff_ne_zero.mpr (hA _)
  have huR : IsUnit R.det := isUnit_iff_ne_zero.mpr (hA _)
  have hP : P = R⁻¹ * Q * L := by
    rw [mul_assoc,hpQ,Matrix.nonsing_inv_mul_cancel_left R P huR]
  have hQ : Q = R * P * L⁻¹ := by
    rw [← hpQ,Matrix.mul_nonsing_inv_cancel_right L Q huL]
  have hn {X Y Z : Matrix (Fin 2) (Fin 2) ℂ} (hX : ‖X‖ ≤ K) (hZ : ‖Z‖ ≤ K) :
      ‖X*Y*Z‖ ≤ K^2 * ‖Y‖ := calc
    _ ≤ ‖X*Y‖ * ‖Z‖ := norm_mul_le _ _
    _ ≤ ‖X‖*‖Y‖*‖Z‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ K*‖Y‖*K := mul_le_mul (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
      hZ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hK) (norm_nonneg _))
    _ = _ := by ring
  have hp : ‖P‖ ≤ K^2 * ‖Q‖ := (congrArg norm hP).le.trans (hn (hI _) (hN _))
  have hq : ‖Q‖ ≤ K^2 * ‖P‖ := (congrArg norm hQ).le.trans (hn (hN _) (hI _))
  have hk : K ≠ 0 := ne_of_gt (zero_lt_one.trans_le hK)
  have hpos (ψ : AddCircle PhasePeriod) : 0 < ‖jacobiCocycleProduct A ω n ψ‖ :=
    norm_pos_iff.mpr (fun he => jacobiCocycleProduct_det_ne_zero A ω hA n ψ
      (by rw [he,Matrix.det_zero]))
  have hlp := Real.log_le_log (hpos φ) hp
  have hlq := Real.log_le_log (hpos (φ+ω)) hq
  rw [Real.log_mul (pow_ne_zero _ hk) (hpos (φ+ω)).ne',Real.log_pow] at hlp
  rw [Real.log_mul (pow_ne_zero _ hk) (hpos φ).ne',Real.log_pow] at hlq
  change |Real.log ‖Q‖ - Real.log ‖P‖| ≤ _
  rw [abs_le]
  push_cast at hlp hlq
  constructor <;> linarith

end ExtendedHarper
