import ExtendedHarper.SpectralTrial
import ExtendedHarper.RowResponse
import ExtendedHarper.ResponseGapResolvent

/-! The spectral and source estimates of Lemma 3.2 (testing an energy and a point
force), for the operator of the row. -/

noncomputable section
namespace ExtendedHarper
set_option maxHeartbeats 800000

open scoped InnerProductSpace

theorem rowDistance_of_force_lower_bound (J : RowOperator) (hJ : IsSelfAdjoint J)
    (E d : ℝ) (hforce : ∀ f : Row, d*‖f‖ ≤ ‖(algebraMap ℂ RowOperator (E : ℂ)-J) f‖) :
    ∀ e ∈ spectrum ℝ J, d ≤ |E-e| := by
  intro e he
  by_contra! h
  let A := algebraMap ℂ RowOperator (e : ℂ)-J
  have hS : IsSelfAdjoint ((e : ℂ) • (1 : RowOperator)) :=
    (show IsSelfAdjoint (e : ℂ) from Complex.conj_ofReal e).smul
      (show IsSelfAdjoint (1 : RowOperator) by simp)
  have hA : IsSelfAdjoint A := by
    unfold A
    rw [Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.isSelfAdjoint_iff']
    simp only [map_sub,ContinuousLinearMap.isSelfAdjoint_iff'.mp hS,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hJ]
  have hC : (e : ℂ) ∈ spectrum ℂ J :=
    (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := RowOperator) (a := J) (r := e)).mpr he
  have hs : ¬ IsUnit A := spectrum.mem_iff.mp hC
  obtain ⟨f,hf,hAf⟩ := exists_small_residual A hA hs (d-|E-e|) (sub_pos.mpr h)
  have heq : (algebraMap ℂ RowOperator (E : ℂ)-J) f = A f + ((E-e : ℝ) : ℂ) • f := by
    simp only [A,Algebra.algebraMap_eq_smul_one,sub_apply,smul_apply,one_apply_eq_self,
      Complex.ofReal_sub,sub_smul]
    abel
  have hn : ‖((E-e : ℝ) : ℂ) • f‖ = |E-e| := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,hf,mul_one]
  exact (show d ≤ ‖(algebraMap ℂ RowOperator (E : ℂ)-J) f‖ from by
    simpa only [hf,mul_one] using hforce f).not_gt
      (by rw [heq]; exact (norm_add_le _ _).trans_lt (by rw [hn]; linarith))

/-- The point-force reciprocity estimate (3.4) at a complex energy; the distance to the
spectrum is the only hypothesis on the resolvent. -/
theorem rowPointForce_reciprocity (J : RowOperator) (hJ : IsSelfAdjoint J)
    (z : ℂ) (d : ℝ) (hd : 0 < d) (hsep : ∀ w ∈ spectrum ℂ J, d ≤ ‖z-w‖)
    (f : Row) :
    let r := (algebraMap ℂ RowOperator z-J) f-rowOrigin
    ‖(resolvent J z rowOrigin) 0-f 0‖ ≤ ‖r‖*(‖f‖+‖r‖/d) := by
  intro r
  let : IsStarNormal J := hJ.isStarNormal
  obtain ⟨hz,hres⟩ := normal_resolvent_bound J z d hd hsep
  have heq : (algebraMap ℂ RowOperator z-J) f = rowOrigin+r := by
    dsimp [r]
    abel
  have h := response_splice_green_error hJ hz heq
  have hcol (q : Row) : inner ℂ rowOrigin q = q 0 := by
    simp [rowOrigin,lp.inner_single_left]
  rw [hcol,hcol] at h
  refine h.trans ?_
  rw [mul_comm ‖r‖, div_eq_mul_inv, mul_comm ‖r‖ d⁻¹]
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hres (norm_nonneg _))) (norm_nonneg _)

end ExtendedHarper
