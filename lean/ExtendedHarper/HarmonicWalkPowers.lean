import ExtendedHarper.HarmonicSchur
import Mathlib.Data.Fin.Tuple.Basic

/-! Expanding a graded matrix power into all finite walks, with the
power of the restoring parameter tracked term by term. -/

noncomputable section

namespace ExtendedHarper

open scoped BigOperators Polynomial
open Polynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Read a length-n walk from its destination back to its source.
If it does not end at the prescribed source its coefficient is zero. -/
def harmonicWalkCoeff {A : Type*} [Semiring A] (F : Matrix I I A) :
    (i j : I) → (n : ℕ) → (Fin n → I) → A
  | i, j, 0, _ => if i = j then 1 else 0
  | i, j, n+1, p => F i (p 0) * harmonicWalkCoeff F (p 0) j n (Fin.tail p)

theorem power_eq_harmonicWalk_sum {A : Type*} [Semiring A] (F : Matrix I I A)
    (n : ℕ) (i j : I) :
    (F^n) i j = ∑ p : Fin n → I, harmonicWalkCoeff F i j n p := by
  classical
  induction n generalizing i with
  | zero => simp [harmonicWalkCoeff, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ' F, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    let g : I × (Fin n → I) → A := fun t => F i t.1 * harmonicWalkCoeff F t.1 j n t.2
    change (∑ x : I, ∑ y : Fin n → I, g (x,y)) = _
    rw [← Fintype.sum_prod_type g]
    have he := (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp
      (fun p => harmonicWalkCoeff F i j (n+1) p)
    exact he

def harmonicWalkOrder (coord : I → ℤ) :
    (i : I) → (n : ℕ) → (Fin n → I) → ℕ
  | _, 0, _ => 0
  | i, n+1, p => (coord i-coord (p 0)).natAbs + harmonicWalkOrder coord (p 0) n (Fin.tail p)

def harmonicWalkBackward (coord : I → ℤ) :
    (i : I) → (n : ℕ) → (Fin n → I) → ℕ
  | _, 0, _ => 0
  | i, n+1, p => (coord (p 0)-coord i).toNat + harmonicWalkBackward coord (p 0) n (Fin.tail p)

def gradedHarmonicMatrix (coord : I → ℤ) (F : Matrix I I ℂ) : Matrix I I ℂ[X] :=
  fun i j => monomial (coord i-coord j).natAbs (F i j)

omit [Fintype I] in
theorem graded_harmonicWalk_coeff (coord : I → ℤ) (F : Matrix I I ℂ)
    (i j : I) (n : ℕ) (p : Fin n → I) :
    harmonicWalkCoeff (gradedHarmonicMatrix coord F) i j n p =
      monomial (harmonicWalkOrder coord i n p) (harmonicWalkCoeff F i j n p) := by
  induction n generalizing i with
  | zero => by_cases h : i=j <;> simp [harmonicWalkOrder, harmonicWalkCoeff, h]
  | succ n ih =>
    simp only [harmonicWalkCoeff, harmonicWalkOrder, gradedHarmonicMatrix]
    rw [ih, monomial_mul_monomial]

/-- The coefficient of s^k is the sum of precisely the walks of cost k. -/
theorem graded_power_coeff (coord : I → ℤ) (F : Matrix I I ℂ)
    (n : ℕ) (i j : I) (k : ℕ) :
    ((gradedHarmonicMatrix coord F ^ n) i j).coeff k =
      ∑ p : Fin n → I,
        if harmonicWalkOrder coord i n p = k then harmonicWalkCoeff F i j n p else 0 := by
  rw [power_eq_harmonicWalk_sum, finsetSum_coeff]
  simp only [graded_harmonicWalk_coeff, coeff_monomial]

omit [Fintype I] in
/-- Every contributing walk pays displacement plus twice its backward
distance: in particular the lowest possible order has no backtracking. -/
theorem harmonicWalk_exact_order (coord : I → ℤ) (F : Matrix I I ℂ)
    (i j : I) (n : ℕ) (p : Fin n → I)
    (hp : harmonicWalkCoeff F i j n p ≠ 0) :
    (harmonicWalkOrder coord i n p : ℤ) =
      coord i - coord j + 2*(harmonicWalkBackward coord i n p : ℤ) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i=j
    · simp [harmonicWalkOrder, harmonicWalkBackward, h]
    · exact (hp (by simp [harmonicWalkCoeff,h])).elim
  | succ n ih =>
    have hn := (mul_ne_zero_iff.mp hp).2
    have htail := ih (p 0) (Fin.tail p) hn
    simp only [harmonicWalkOrder, harmonicWalkBackward, Nat.cast_add]
    rw [htail]
    omega

theorem graded_power_below_displacement (coord : I → ℤ) (F : Matrix I I ℂ)
    (n : ℕ) (i j : I) (k : ℕ) (hk : (k : ℤ) < coord i - coord j) :
    ((gradedHarmonicMatrix coord F ^ n) i j).coeff k = 0 := by
  rw [graded_power_coeff]
  apply Finset.sum_eq_zero
  intro p _
  split_ifs with h
  · by_contra hne
    have he := harmonicWalk_exact_order coord F i j n p hne
    omega
  · rfl

/-- At the positive displacement order, the surviving paths have no
backward steps. This selects the numerator paths of (3.5). -/
theorem graded_power_leading_forward (coord : I → ℤ) (F : Matrix I I ℂ)
    (n : ℕ) (i j : I) (k : ℕ) (hk : (k : ℤ) = coord i - coord j) :
    ((gradedHarmonicMatrix coord F ^ n) i j).coeff k =
      ∑ p : Fin n → I,
        if harmonicWalkBackward coord i n p = 0 then harmonicWalkCoeff F i j n p else 0 := by
  rw [graded_power_coeff]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hz : harmonicWalkCoeff F i j n p = 0
  · simp [hz]
  · have he := harmonicWalk_exact_order coord F i j n p hz
    have ht : harmonicWalkOrder coord i n p = k ↔ harmonicWalkBackward coord i n p = 0 := by
      omega
    simp only [ht]

/-- The next degree vanishes: one backward step costs two extra
powers, not one. -/
theorem graded_power_next_order_zero (coord : I → ℤ) (F : Matrix I I ℂ)
    (n : ℕ) (i j : I) (k : ℕ) (hk : (k : ℤ) = coord i - coord j + 1) :
    ((gradedHarmonicMatrix coord F ^ n) i j).coeff k = 0 := by
  rw [graded_power_coeff]
  apply Finset.sum_eq_zero
  intro p _
  split_ifs with h
  · by_contra hne
    have he := harmonicWalk_exact_order coord F i j n p hne
    omega
  · rfl

#print axioms graded_power_leading_forward
#print axioms graded_power_next_order_zero
#print axioms graded_power_coeff
#print axioms harmonicWalk_exact_order
#print axioms graded_power_below_displacement

/-- The inverse diagonal multiplies each step by the reciprocal
detuning at its destination, as in the manuscript's walk expansion. -/
def interiorWalkCoefficient (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) :
    Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ :=
  (interiorDetuning w R h C D x y E 0)⁻¹ *
    (interiorHarmonicMatrix w R h C D x y 1 - interiorHarmonicMatrix w R h C D x y 0)

private theorem inverse_function_apply_of_isUnit {I' : Type*} (f : I' → ℂ) (hf : IsUnit f)
    (i : I') : Ring.inverse f i = (f i)⁻¹ := by
  have he := congrArg (fun g : I' → ℂ => g i) (Ring.inverse_mul_cancel f hf)
  exact eq_inv_of_mul_eq_one_left he

theorem interiorWalkCoefficient_apply (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (i j : HarmonicInterior h) (hU : IsUnit (interiorDetuning w R h C D x y E 0)) :
    interiorWalkCoefficient w R h C D x y E i j =
      if i = j then 0 else
        ((E : ℂ)-(rowFreeEnergy w R h C i.val : ℂ))⁻¹ *
          harmonicEntry w R h C D x y 1 i.val j.val := by
  rw [interiorDetuning_at_zero, Matrix.isUnit_diagonal] at hU
  rw [interiorWalkCoefficient, interiorDetuning_at_zero, Matrix.inv_diagonal, Matrix.diagonal_mul,
    inverse_function_apply_of_isUnit _ hU]
  push_cast
  by_cases he : i = j
  · subst i
    simp [interiorHarmonicMatrix, harmonicEntry]
  · have hh : i.val ≠ j.val := fun ha => he (Subtype.ext ha)
    simp [interiorHarmonicMatrix, harmonicEntry_at_zero, he, hh]

/-- The graded polynomial matrix specializes to the exact scaled
off-diagonal used in the guarded Neumann expansion. -/
theorem graded_interiorWalk_eval (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ)
    (i j : HarmonicInterior h) (hU : IsUnit (interiorDetuning w R h C D x y E 0)) :
    (gradedHarmonicMatrix Subtype.val (interiorWalkCoefficient w R h C D x y E)
      i j).eval (s : ℂ) =
      ((interiorDetuning w R h C D x y E 0)⁻¹ *
        (interiorHarmonicMatrix w R h C D x y s - interiorHarmonicMatrix w R h C D x y 0)) i j := by
  rw [gradedHarmonicMatrix, eval_monomial, interiorWalkCoefficient_apply _ _ _ _ _ _ _ _ _ _ hU]
  rw [interiorDetuning_at_zero, Matrix.isUnit_diagonal] at hU
  rw [interiorDetuning_at_zero, Matrix.inv_diagonal, Matrix.diagonal_mul,
    inverse_function_apply_of_isUnit _ hU]
  by_cases he : i = j
  · subst i
    simp [interiorHarmonicMatrix, harmonicEntry]
  · have hh : i.val ≠ j.val := fun ha => he (Subtype.ext ha)
    simp only [he, ite_false, Complex.ofReal_sub,
      Matrix.sub_apply, interiorHarmonicMatrix, harmonicEntry_at_zero, hh, sub_zero]
    rw [harmonicEntry_grading w R h C D x y s]
    ring

#print axioms graded_interiorWalk_eval


/-- A walk read from its terminal harmonic back to its source consists
only of increasing steps in the original direction of travel. -/
def harmonicWalkForward (coord : I → ℤ) :
    (i : I) → (n : ℕ) → (Fin n → I) → Prop
  | _, 0, _ => True
  | i, n+1, p => coord (p 0) ≤ coord i ∧
    harmonicWalkForward coord (p 0) n (Fin.tail p)

omit [Fintype I] [DecidableEq I] in
theorem harmonicWalkBackward_eq_zero_iff (coord : I → ℤ)
    (i : I) (n : ℕ) (p : Fin n → I) :
    harmonicWalkBackward coord i n p = 0 ↔ harmonicWalkForward coord i n p := by
  induction n generalizing i with
  | zero => simp [harmonicWalkBackward, harmonicWalkForward]
  | succ n ih =>
    simp only [harmonicWalkBackward, harmonicWalkForward, Nat.add_eq_zero_iff, ih,
      Int.toNat_eq_zero]
    rw [sub_nonpos]


end ExtendedHarper
