import ExtendedHarper.JacobiCocycleEstimates
import Mathlib.Data.Matrix.Basis

/-! Compare the Hilbert norm of the entries with the operator norm of
the same transfer matrix, uniformly in every parameter and length. -/

noncomputable section
namespace ExtendedHarper
open Matrix WithLp
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

abbrev TransferHilbert := EuclideanSpace ℂ (Fin 2 × Fin 2)

def transferHilbert : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] TransferHilbert := by
  let l : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] TransferHilbert := {
    toFun := fun A => toLp 2 (fun p => A p.1 p.2)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }
  exact ⟨l,l.continuous_of_finiteDimensional⟩

theorem transferHilbert_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    transferHilbert A (i,j) = A i j := rfl

theorem transferHilbert_injective : Function.Injective transferHilbert := by
  intro A B h
  ext i j
  exact congrArg (fun x : TransferHilbert => x (i,j)) h

theorem transferHilbert_norm_le (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖transferHilbert A‖ ≤ 2*‖A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _p : Fin 2 × Fin 2, ‖A‖^2 :=
      Finset.sum_le_sum (fun p _ => pow_le_pow_left₀ (norm_nonneg _)
        (matrix_l2_entry_le A p.1 p.2) 2)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

private theorem matrix_single_two_norm_le (i j : Fin 2) (a : ℂ) :
    ‖(Matrix.single i j a : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ‖a‖ := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro x
  change ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.single i j a) (toLp 2 (ofLp x))‖ ≤ _
  rw [Matrix.toEuclideanCLM_toLp, Matrix.single_mulVec_eq]
  rw [WithLp.toLp_smul, norm_smul]
  change ‖a * x j‖ * ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ ≤ _
  rw [PiLp.norm_single,norm_one,mul_one,norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)

theorem matrix_norm_le_four_transferHilbert (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ ≤ 4*‖transferHilbert A‖ := by
  have he : A = ∑ p : Fin 2 × Fin 2, Matrix.single p.1 p.2 (A p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    exact Matrix.matrix_eq_sum_single A
  calc
    ‖A‖ = ‖∑ p : Fin 2 × Fin 2, Matrix.single p.1 p.2 (A p.1 p.2)‖ := congrArg norm he
    _ ≤ ∑ p : Fin 2 × Fin 2, ‖Matrix.single p.1 p.2 (A p.1 p.2)‖ := norm_sum_le _ _
    _ ≤ ∑ _p : Fin 2 × Fin 2, ‖transferHilbert A‖ := Finset.sum_le_sum (fun p _ =>
      (matrix_single_two_norm_le p.1 p.2 _).trans (PiLp.norm_apply_le (transferHilbert A) p))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem transferHilbert_log_norm_error {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ≠ 0) :
    |Real.log ‖transferHilbert A‖ - Real.log ‖A‖| ≤ Real.log 4 := by
  have hu : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hv : 0 < ‖transferHilbert A‖ := norm_pos_iff.mpr (fun hz =>
    hA (transferHilbert_injective (by simpa only [map_zero] using hz : transferHilbert A = transferHilbert 0)))
  have h₁ := Real.log_le_log hv (transferHilbert_norm_le A)
  have h₂ := Real.log_le_log hu (matrix_norm_le_four_transferHilbert A)
  rw [Real.log_mul (by norm_num) hu.ne'] at h₁
  rw [Real.log_mul (by norm_num) hv.ne'] at h₂
  have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms transferHilbert_log_norm_error
end ExtendedHarper
