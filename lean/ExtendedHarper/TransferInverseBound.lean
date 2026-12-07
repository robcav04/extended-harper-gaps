import ExtendedHarper.TransferHilbertEnergy
import ExtendedHarper.TransferCircleFourier

/-! Elementary one-step inverse and determinant controls for the
nonsingular shifted strip. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator

theorem matrix_two_adjugate_norm_le (A : TransferMatrix) :
    ‖A.adjugate‖ ≤ 8*‖A‖ := by
  have he (i j : Fin 2) : ‖A.adjugate i j‖ ≤ ‖A‖ := by
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact matrix_l2_entry_le A 1 1
    · change ‖-A 0 1‖ ≤ ‖A‖
      rw [norm_neg]
      exact matrix_l2_entry_le A 0 1
    · change ‖-A 1 0‖ ≤ ‖A‖
      rw [norm_neg]
      exact matrix_l2_entry_le A 1 0
    · exact matrix_l2_entry_le A 0 0
  have hh : ‖transferHilbert A.adjugate‖ ≤ 2*‖A‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _p : Fin 2 × Fin 2, ‖A‖^2 := Finset.sum_le_sum (fun p _ => by
        change ‖A.adjugate p.1 p.2‖^2 ≤ ‖A‖^2
        exact pow_le_pow_left₀ (norm_nonneg _) (he p.1 p.2) _)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  exact (matrix_norm_le_four_transferHilbert A.adjugate).trans
    ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (by ring))

theorem matrix_two_inverse_norm_le (A : TransferMatrix) :
    ‖A⁻¹‖ ≤ 8*‖A.det‖⁻¹*‖A‖ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, norm_smul,norm_inv]
  exact (mul_le_mul_of_nonneg_left (matrix_two_adjugate_norm_le A)
    (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by ring)

theorem matrix_two_uniform_noncut_controls {A : TransferMatrix} {B : ℝ}
    (hB : 1 ≤ B) (hA : ‖A‖ ≤ B) (hdet : B⁻¹ ≤ ‖A.det‖) :
    ‖A‖ ≤ 8*B^2 ∧ ‖A⁻¹‖ ≤ 8*B^2 ∧
      |Real.log ‖A.det‖| ≤ Real.log 2+2*Real.log B := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hdp : 0 < ‖A.det‖ := (inv_pos.mpr hBp).trans_le hdet
  have hAp : 0 < ‖A‖ := norm_pos_iff.mpr (fun h => by simp [h] at hdp)
  have hdinv : ‖A.det‖⁻¹ ≤ B := by
    have h := inv_anti₀ (inv_pos.mpr hBp) hdet
    simpa only [inv_inv] using h
  have hlow := Real.log_le_log (inv_pos.mpr hBp) hdet
  rw [Real.log_inv] at hlow
  have hhi : Real.log ‖A.det‖ ≤ Real.log 2+2*Real.log B := (matrix_two_log_det_le A (norm_pos_iff.mp hdp)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log hAp hA) (show (0 : ℝ) ≤ 2 by norm_num)))
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hA.trans (by nlinarith), (matrix_two_inverse_norm_le A).trans ?_,
    abs_le.mpr ⟨by linarith,hhi⟩⟩
  rw [pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hdinv hA (norm_nonneg _) hBp.le) (by norm_num)

end ExtendedHarper
