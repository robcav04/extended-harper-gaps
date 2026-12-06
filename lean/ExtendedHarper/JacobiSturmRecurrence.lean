import ExtendedHarper.FiniteJacobiRows
import ExtendedHarper.ForwardDetuning
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The real finite Jacobi characteristic minors in the Sturm count.
The last-site recurrence follows from the checked tridiagonal expansion. -/

noncomputable section
open Matrix Finset Polynomial
namespace ExtendedHarper
set_option maxHeartbeats 1600000

def realJacobiFiniteMatrix (a b : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Reflection.tilingMatrix b a a 0 N

def jacobiLeadingMinor (a b : ℕ → ℝ) (E : ℝ) (N : ℕ) : ℝ :=
  (realJacobiFiniteMatrix a b N).charpoly.eval E

theorem jacobiLeadingMinor_eq_tridiagonal (a b : ℕ → ℝ) (E : ℝ) (N : ℕ) :
    jacobiLeadingMinor a b E N =
      (Reflection.tilingMatrix (fun i => E-b i) (fun i => -a i) (fun i => -a i) 0 N).det := by
  rw [jacobiLeadingMinor,Matrix.eval_charpoly]
  congr 1
  ext i j
  simp only [realJacobiFiniteMatrix,Reflection.tilingMatrix,Matrix.of_apply,Matrix.sub_apply,zero_add]
  by_cases h : i = j
  · subst j
    simp
  · have h' : i.val ≠ j.val := fun hh => h (Fin.ext hh)
    simp only [ite_eq_right h']
    split_ifs <;> simp [Matrix.diagonal_apply_ne _ h]

theorem jacobiLeadingMinor_zero (a b : ℕ → ℝ) (E : ℝ) :
    jacobiLeadingMinor a b E 0 = 1 := by rw [jacobiLeadingMinor_eq_tridiagonal]; simp

theorem jacobiLeadingMinor_one (a b : ℕ → ℝ) (E : ℝ) :
    jacobiLeadingMinor a b E 1 = E-b 0 := by
  rw [jacobiLeadingMinor_eq_tridiagonal,Matrix.det_fin_one]
  simp [Reflection.tilingMatrix]

theorem jacobiLeadingMinor_succ_succ (a b : ℕ → ℝ) (E : ℝ) (N : ℕ) :
    jacobiLeadingMinor a b E (N+2) =
      (E-b (N+1))*jacobiLeadingMinor a b E (N+1) - (a N)^2*jacobiLeadingMinor a b E N := by
  simp only [jacobiLeadingMinor_eq_tridiagonal,Reflection.tilingMatrix_det]
  rw [Reflection.tilingWeight_split_last]
  simp only [zero_add]
  ring

theorem jacobiLeadingMinor_finite_roots (a b : ℕ → ℝ) (N : ℕ) :
    {E | jacobiLeadingMinor a b E N = 0}.Finite :=
  Polynomial.finite_setOfPred_isRoot (realJacobiFiniteMatrix a b N).charpoly_monic.ne_zero

def jacobiDirichletResponse (a b : ℕ → ℝ) (E : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (E-b 0)/a 0
  | n+2 => ((E-b (n+1))*jacobiDirichletResponse a b E (n+1) -
      a n*jacobiDirichletResponse a b E n)/a (n+1)

theorem jacobiDirichletResponse_mul_bonds (a b : ℕ → ℝ) (E : ℝ)
    (ha : ∀ n, a n ≠ 0) (N : ℕ) :
    jacobiDirichletResponse a b E N * (∏ j ∈ range N, a j) = jacobiLeadingMinor a b E N := by
  induction N using Nat.twoStepInduction with
  | zero => simp [jacobiDirichletResponse,jacobiLeadingMinor_zero]
  | one => simp [jacobiDirichletResponse,jacobiLeadingMinor_one,ha]
  | more n ih₀ ih₁ =>
    rw [jacobiDirichletResponse,jacobiLeadingMinor_succ_succ,← ih₀,← ih₁]
    rw [Finset.prod_range_succ]
    have hr : (∏ j ∈ range (n+1), a j) = (∏ j ∈ range n, a j)*a n :=
      Finset.prod_range_succ a n
    field_simp [ha]
    rw [hr]
    ring

theorem jacobiDirichletResponse_sign (a b : ℕ → ℝ) (E : ℝ)
    (ha : ∀ n, 0 < a n) (N : ℕ) :
    (jacobiDirichletResponse a b E N < 0 ↔ jacobiLeadingMinor a b E N < 0) ∧
      (0 < jacobiDirichletResponse a b E N ↔ 0 < jacobiLeadingMinor a b E N) := by
  rw [← jacobiDirichletResponse_mul_bonds a b E (fun j => (ha j).ne') N]
  have h : 0 < ∏ j ∈ range N, a j := Finset.prod_pos fun j _ => ha j
  exact ⟨⟨fun hn => mul_neg_of_neg_of_pos hn h,
     fun hn => neg_of_mul_neg_left hn h.le⟩,
    ⟨fun hp => mul_pos hp h,fun hp => pos_of_mul_pos_left hp h.le⟩⟩

#print axioms jacobiDirichletResponse_mul_bonds
#print axioms jacobiDirichletResponse_sign
end ExtendedHarper
