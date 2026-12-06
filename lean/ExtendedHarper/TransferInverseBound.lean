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

#print axioms matrix_two_uniform_noncut_controls

theorem shifted_hilbert_log_variation_uniform {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < δ → ∀ {K : Set (ℝ × ℂ)}, IsCompact K →
      ∃ L > 0, ∀ p ∈ K, ∀ N : ℕ, 0 < N → ∀ j : ℤ, ∀ φ : PhaseCircle,
        |shiftedFiniteHilbertLog C D x y s p.1 γ p.2 N (φ+j • longitudinalRotation p.1 1) -
          shiftedFiniteHilbertLog C D x y s p.1 γ p.2 N φ| ≤ ((j.natAbs : ℝ)+1)*L/N := by
  obtain ⟨δ,hδ,hd⟩ := undivided_noncut_of_imaginary hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro γ hγ hγδ K hK
  have h₀ (p : ℝ × ℂ) (t : ℂ) (ht : t.im ∈ ({γ} : Set ℝ)) :
      (undividedJacobiTransfer C D x y s p.1 p.2 t).det ≠ 0 := by
    rw [Set.mem_singleton_iff] at ht
    exact hd p.1 p.2 t (by simpa only [ht] using hγ) (by simpa only [ht] using hγδ)
  obtain ⟨B,hB,hb⟩ := uniform_single_transfer_bounds C D x y s hK isCompact_singleton
    (fun p _ t ht => h₀ p t ht)
  let B' := 8*B^2
  let D' := Real.log 2+2*Real.log B
  let b := 2*Real.log B'+D'
  let L := b+2*Real.log 4
  have hB' : 1 ≤ B' := by dsimp [B']; nlinarith
  have hD' : 0 ≤ D' := by dsimp [D']; linarith [Real.log_nonneg hB,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hbp : 0 ≤ b := by dsimp [b]; linarith [Real.log_nonneg hB']
  have hp4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; linarith
  refine ⟨L,hL,?_⟩
  intro p hp N hN j φ
  let A := shiftedCircleTransfer C D x y s p.1 γ p.2
  have hh (ψ : PhaseCircle) : (A ψ).det ≠ 0 ∧
      ‖A ψ‖ ≤ B' ∧ ‖(A ψ)⁻¹‖ ≤ B' ∧ |Real.log ‖(A ψ).det‖| ≤ D' := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective ψ
    let t := (r : ℂ)+(γ : ℂ)*Complex.I
    have ht : t.im ∈ ({γ} : Set ℝ) := by simp [t,Complex.mul_im]
    have he : A (r : PhaseCircle) = undividedJacobiTransfer C D x y s p.1 p.2 t :=
      shiftedCircleTransfer_repr C D x y s p.1 γ p.2 r
    rw [he]
    exact ⟨h₀ p t ht,matrix_two_uniform_noncut_controls hB (hb p hp t ht).1 (hb p hp t ht).2⟩
  have h := hilbert_log_signed_rotation_bound A (longitudinalRotation p.1 1)
    (fun ψ => (hh ψ).1) hB' (fun ψ => (hh ψ).2.1) (fun ψ => (hh ψ).2.2.1)
    (fun ψ => (hh ψ).2.2.2) N hN j φ
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change (j.natAbs : ℝ)*b+2*Real.log 4 ≤ ((j.natAbs : ℝ)+1)*L
  dsimp only [L]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.natAbs) hp4.le]

#print axioms shifted_hilbert_log_variation_uniform
end ExtendedHarper
