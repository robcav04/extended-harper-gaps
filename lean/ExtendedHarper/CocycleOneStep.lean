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

#print axioms jacobiCocycle_logNorm_rotation_le

/-- The elementary averaging reduction of the large-deviation step:
averaging the log norm over a short rotation orbit only changes it by
a deterministic bounded amount. -/
theorem jacobiCocycle_logNorm_rotation_iterate_le (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hA : ∀ φ, (A φ).det ≠ 0) {K : ℝ} (hK : 1 ≤ K)
    (hN : ∀ φ, ‖A φ‖ ≤ K) (hI : ∀ φ, ‖(A φ)⁻¹‖ ≤ K)
    (n j : ℕ) (φ : AddCircle PhasePeriod) :
    |Real.log ‖jacobiCocycleProduct A ω n (φ+j • ω)‖ -
      Real.log ‖jacobiCocycleProduct A ω n φ‖| ≤ (j : ℝ)*(2*Real.log K) := by
  let f (ψ : AddCircle PhasePeriod) := Real.log ‖jacobiCocycleProduct A ω n ψ‖
  change |f (φ+j • ω)-f φ| ≤ _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul]
    have he := jacobiCocycle_logNorm_rotation_le A ω hA hK hN hI n (φ+j • ω)
    change |f ((φ+j • ω)+ω)-f (φ+j • ω)| ≤ _ at he
    have hh : f ((φ+j • ω)+ω)-f φ =
      (f (φ+j • ω)-f φ)+(f ((φ+j • ω)+ω)-f (φ+j • ω)) := by ring
    rw [hh]
    exact (abs_add_le _ _).trans (add_le_add ih he)

theorem jacobiCocycle_average_logNorm_rotation_le (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hA : ∀ φ, (A φ).det ≠ 0) {K : ℝ} (hK : 1 ≤ K)
    (hN : ∀ φ, ‖A φ‖ ≤ K) (hI : ∀ φ, ‖(A φ)⁻¹‖ ≤ K)
    (n t : ℕ) (ht : 0 < t) (φ : AddCircle PhasePeriod) :
    |(∑ j ∈ Finset.range t, Real.log ‖jacobiCocycleProduct A ω n (φ+j • ω)‖) / (t : ℝ) -
      Real.log ‖jacobiCocycleProduct A ω n φ‖| ≤ (t : ℝ)*(2*Real.log K) := by
  let f (ψ : AddCircle PhasePeriod) := Real.log ‖jacobiCocycleProduct A ω n ψ‖
  have htR : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have he : (∑ j ∈ Finset.range t, (f (φ+j • ω)-f φ)) =
      (∑ j ∈ Finset.range t, f (φ+j • ω)) - (t : ℝ)*f φ := by
    rw [Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
  change |(∑ j ∈ Finset.range t, f (φ+j • ω))/(t : ℝ) - f φ| ≤ _
  rw [div_sub' htR.ne',← he,abs_div,abs_of_pos htR]
  apply (div_le_iff₀ htR).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range t, (t : ℝ)*(2*Real.log K) := by
      apply Finset.sum_le_sum
      intro j hj
      refine (jacobiCocycle_logNorm_rotation_iterate_le A ω hA hK hN hI n j φ).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hj).le)
        (mul_nonneg (by norm_num) (Real.log_nonneg hK))
    _ = _ := by simp [nsmul_eq_mul]; ring

#print axioms jacobiCocycle_average_logNorm_rotation_le

theorem jacobiCocycle_logNorm_rotation_zsmul_le (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hA : ∀ φ, (A φ).det ≠ 0) {K : ℝ} (hK : 1 ≤ K)
    (hN : ∀ φ, ‖A φ‖ ≤ K) (hI : ∀ φ, ‖(A φ)⁻¹‖ ≤ K)
    (n : ℕ) (j : ℤ) (φ : AddCircle PhasePeriod) :
    |Real.log ‖jacobiCocycleProduct A ω n (φ+j • ω)‖ -
      Real.log ‖jacobiCocycleProduct A ω n φ‖| ≤ (j.natAbs : ℝ)*(2*Real.log K) := by
  obtain ⟨k,rfl | rfl⟩ := j.eq_nat_or_neg
  ·
    simpa only [Int.natAbs_natCast,natCast_zsmul] using
      jacobiCocycle_logNorm_rotation_iterate_le A ω hA hK hN hI n k φ
  ·
    have h := jacobiCocycle_logNorm_rotation_iterate_le A ω hA hK hN hI n k (φ-(k • ω))
    rw [sub_add_cancel,abs_sub_comm] at h
    simpa only [sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_natCast,neg_zsmul,natCast_zsmul] using h

/-- A nonnegative normalized weighting, including the Fejér triangle,
changes the log norm by at most its maximal iterate displacement. -/
theorem jacobiCocycle_weighted_rotation_le (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hA : ∀ φ, (A φ).det ≠ 0) {K : ℝ} (hK : 1 ≤ K)
    (hN : ∀ φ, ‖A φ‖ ≤ K) (hI : ∀ φ, ‖(A φ)⁻¹‖ ≤ K)
    (n : ℕ) (S : Finset ℤ) (w : ℤ → ℝ) (R : ℕ)
    (hw : ∀ j ∈ S, 0 ≤ w j) (hw1 : (∑ j ∈ S, w j) = 1)
    (hR : ∀ j ∈ S, j.natAbs ≤ R) (φ : AddCircle PhasePeriod) :
    |(∑ j ∈ S, w j * Real.log ‖jacobiCocycleProduct A ω n (φ+j • ω)‖) -
      Real.log ‖jacobiCocycleProduct A ω n φ‖| ≤ (R : ℝ)*(2*Real.log K) := by
  let f (ψ : AddCircle PhasePeriod) := Real.log ‖jacobiCocycleProduct A ω n ψ‖
  have he : (∑ j ∈ S, w j * (f (φ+j • ω)-f φ)) =
      (∑ j ∈ S, w j * f (φ+j • ω)) - f φ := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hw1,one_mul]
  change |(∑ j ∈ S, w j * f (φ+j • ω)) - f φ| ≤ _
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ S, w j * ((R : ℝ)*(2*Real.log K)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (hw j hj)]
      apply mul_le_mul_of_nonneg_left _ (hw j hj)
      exact (jacobiCocycle_logNorm_rotation_zsmul_le A ω hA hK hN hI n j φ).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hR j hj)) (mul_nonneg (by norm_num) (Real.log_nonneg hK)))
    _ = _ := by rw [← Finset.sum_mul,hw1,one_mul]

#print axioms jacobiCocycle_weighted_rotation_le
end ExtendedHarper
