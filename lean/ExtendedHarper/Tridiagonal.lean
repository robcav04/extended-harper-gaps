import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The forward endpoint cofactor of the tridiagonal harmonic matrix after the factor
reflection (Lemma 3.1, Step 2). The deleted minor is triangular. -/

noncomputable section
namespace ExtendedHarper
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

/-- Deleting row zero and the last column gives a triangular minor,
whose diagonal is the list of forward bonds. -/
theorem tridiagonal_forward_minor {n : ℕ} (T : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hz : ∀ i j : Fin (n+1), j.val+1 < i.val → T i j = 0) :
    (T.submatrix Fin.succ Fin.castSucc).det = ∏ i : Fin n, T i.succ i.castSucc := by
  apply Matrix.det_of_isUpperTriangular
  intro i j hij
  exact hz i.succ j.castSucc (by
    change j.val + 1 < i.val + 1
    exact Nat.add_lt_add_right hij 1)

/-- For (E I-T), the cofactor sign cancels the minus sign from every
forward bond. This includes the one-point interior block (`n = 0`). -/
theorem tridiagonal_endpoint_inverse {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (s : K) (b : Fin n → K)
    (hz : ∀ i j : Fin (n+1), j.val+1 < i.val → A i j = 0)
    (hb : ∀ i : Fin n, A i.succ i.castSucc = -s * b i) :
    A⁻¹ (Fin.last n) 0 = (s ^ n * ∏ i : Fin n, b i) / A.det := by
  have hcof : A.adjugate (Fin.last n) 0 = s ^ n * ∏ i : Fin n, b i := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, Fin.val_last, zero_add, Fin.succAbove_zero, Fin.succAbove_last]
    rw [tridiagonal_forward_minor A hz]
    simp only [hb, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← mul_pow]
    simp
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, hcof, div_eq_mul_inv, mul_comm]

end ExtendedHarper
