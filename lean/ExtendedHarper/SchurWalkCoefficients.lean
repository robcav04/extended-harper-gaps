import ExtendedHarper.HarmonicWalkPowers
import ExtendedHarper.ForwardDetuning
import Mathlib.Algebra.Polynomial.Div

/-! Grading the two endpoint blocks in the resonant Schur expansion
of §3.1. The first and last steps contribute their own powers of s. -/

noncomputable section

namespace ExtendedHarper

open scoped Polynomial BigOperators
open Polynomial

def schurLeftPolynomial (w : ℝ) (R : ℤ) (h : ℕ) (C D x y : ℝ) :
    Matrix (Fin 2) (HarmonicInterior h) ℂ[X] :=
  fun i j => monomial (resonantHarmonic h i-j.val).natAbs
    (interiorToResonant w R h C D x y 1 i j)

def schurRightPolynomial (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) :
    Matrix (HarmonicInterior h) (Fin 2) ℂ[X] :=
  fun i j => monomial (i.val-resonantHarmonic h j).natAbs
    (((interiorDetuning w R h C D x y E 0)⁻¹ * resonantToInterior w R h C D x y 1) i j)

def schurWalkPolynomial (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ[X] :=
  schurLeftPolynomial w R h C D x y *
    (gradedHarmonicMatrix Subtype.val (interiorWalkCoefficient w R h C D x y E))^n *
    schurRightPolynomial w R h C D x y E

theorem schurLeftPolynomial_eval (w : ℝ) (R : ℤ) (h : ℕ) (C D x y s : ℝ) :
    (schurLeftPolynomial w R h C D x y).map (evalRingHom (s : ℂ)) =
      interiorToResonant w R h C D x y s := by
  ext i j
  change (monomial (resonantHarmonic h i-j.val).natAbs
    (harmonicEntry w R h C D x y 1 (resonantHarmonic h i) j.val)).eval (s : ℂ) =
      harmonicEntry w R h C D x y s (resonantHarmonic h i) j.val
  rw [eval_monomial, harmonicEntry_grading w R h C D x y s, mul_comm]

theorem schurRightPolynomial_eval (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) :
    (schurRightPolynomial w R h C D x y E).map (evalRingHom (s : ℂ)) =
      (interiorDetuning w R h C D x y E 0)⁻¹ * resonantToInterior w R h C D x y s := by
  ext i j
  change (monomial (i.val-resonantHarmonic h j).natAbs
    (((interiorDetuning w R h C D x y E 0)⁻¹ * resonantToInterior w R h C D x y 1) i j)).eval (s : ℂ) = _
  rw [eval_monomial, interiorDetuning_at_zero, Matrix.inv_diagonal,
    Matrix.diagonal_mul, Matrix.diagonal_mul]
  unfold resonantToInterior
  rw [harmonicEntry_grading w R h C D x y s]
  ring

theorem schurWalkPolynomial_eval (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ)
    (n : ℕ) (hu : IsUnit (interiorDetuning w R h C D x y E 0)) :
    let U := (interiorDetuning w R h C D x y E 0)⁻¹
    let Q := U * (interiorHarmonicMatrix w R h C D x y s - interiorHarmonicMatrix w R h C D x y 0)
    (schurWalkPolynomial w R h C D x y E n).map (evalRingHom (s : ℂ)) =
      interiorToResonant w R h C D x y s * Q^n * U * resonantToInterior w R h C D x y s := by
  dsimp only
  have hq : (gradedHarmonicMatrix Subtype.val (interiorWalkCoefficient w R h C D x y E)).map
      (evalRingHom (s : ℂ)) = (interiorDetuning w R h C D x y E 0)⁻¹ *
        (interiorHarmonicMatrix w R h C D x y s - interiorHarmonicMatrix w R h C D x y 0) := by
    ext i j
    exact graded_interiorWalk_eval w R h C D x y E s i j hu
  rw [schurWalkPolynomial, Matrix.map_mul, Matrix.map_mul, Matrix.map_pow,
    schurLeftPolynomial_eval, schurRightPolynomial_eval, hq]
  simp only [Matrix.mul_assoc]

#print axioms schurWalkPolynomial_eval

def schurWalkOrder (h : ℕ) (i j : Fin 2) (n : ℕ)
    (a b : HarmonicInterior h) (p : Fin n → HarmonicInterior h) : ℕ :=
  (resonantHarmonic h i-a.val).natAbs +
    harmonicWalkOrder Subtype.val a n p + (b.val-resonantHarmonic h j).natAbs

def schurWalkBackward (h : ℕ) (i j : Fin 2) (n : ℕ)
    (a b : HarmonicInterior h) (p : Fin n → HarmonicInterior h) : ℕ :=
  (a.val-resonantHarmonic h i).toNat +
    harmonicWalkBackward Subtype.val a n p + (resonantHarmonic h j-b.val).toNat

def schurWalkWeight (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (i j : Fin 2) (n : ℕ) (a b : HarmonicInterior h) (p : Fin n → HarmonicInterior h) : ℂ :=
  interiorToResonant w R h C D x y 1 i a *
      harmonicWalkCoeff (interiorWalkCoefficient w R h C D x y E) a b n p *
    ((interiorDetuning w R h C D x y E 0)⁻¹ * resonantToInterior w R h C D x y 1) b j

/-- Every coefficient of the polynomial contribution to the effective
pair is a finite sum of literal walks, now including both endpoints. -/
theorem schurWalkPolynomial_coeff (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (n : ℕ) (i j : Fin 2) (k : ℕ) :
    (schurWalkPolynomial w R h C D x y E n i j).coeff k =
      ∑ b : HarmonicInterior h, ∑ a : HarmonicInterior h, ∑ p : Fin n → HarmonicInterior h,
        if schurWalkOrder h i j n a b p = k then schurWalkWeight w R h C D x y E i j n a b p
        else 0 := by
  simp only [schurWalkPolynomial, Matrix.mul_apply]
  simp_rw [power_eq_harmonicWalk_sum, graded_harmonicWalk_coeff, Finset.mul_sum,
    Finset.sum_mul, finsetSum_coeff, schurLeftPolynomial, schurRightPolynomial,
    monomial_mul_monomial, coeff_monomial, schurWalkOrder, schurWalkWeight]
  rfl

theorem schurWalkOrder_eq (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (n : ℕ) (i j : Fin 2) (a b : HarmonicInterior h) (p : Fin n → HarmonicInterior h)
    (hp : schurWalkWeight w R h C D x y E i j n a b p ≠ 0) :
    (schurWalkOrder h i j n a b p : ℤ) =
      resonantHarmonic h i-resonantHarmonic h j +
        2*(schurWalkBackward h i j n a b p : ℤ) := by
  have hn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).2
  have horder := harmonicWalk_exact_order Subtype.val _ a b n p hn
  simp only [schurWalkOrder, schurWalkBackward, Nat.cast_add]
  rw [horder]
  omega

theorem schurWalkPolynomial_leading_forward (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E : ℝ) (n : ℕ) (i j : Fin 2) (k : ℕ)
    (hk : (k : ℤ) = resonantHarmonic h i-resonantHarmonic h j) :
    (schurWalkPolynomial w R h C D x y E n i j).coeff k =
      ∑ b : HarmonicInterior h, ∑ a : HarmonicInterior h, ∑ p : Fin n → HarmonicInterior h,
        if schurWalkBackward h i j n a b p = 0 then schurWalkWeight w R h C D x y E i j n a b p
        else 0 := by
  rw [schurWalkPolynomial_coeff]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro p _
  by_cases hz : schurWalkWeight w R h C D x y E i j n a b p = 0
  · simp [hz]
  · have he := schurWalkOrder_eq w R h C D x y E n i j a b p hz
    have hi : schurWalkOrder h i j n a b p = k ↔ schurWalkBackward h i j n a b p = 0 := by omega
    simp only [hi]

theorem schurWalkPolynomial_forbidden_orders (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E : ℝ) (n : ℕ) (i j : Fin 2) (k : ℕ)
    (hk : (k : ℤ) < resonantHarmonic h i-resonantHarmonic h j ∨
      (k : ℤ) = resonantHarmonic h i-resonantHarmonic h j+1) :
    (schurWalkPolynomial w R h C D x y E n i j).coeff k = 0 := by
  rw [schurWalkPolynomial_coeff]
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro p _
  split_ifs with he
  · by_contra hn
    have hw := schurWalkOrder_eq w R h C D x y E n i j a b p hn
    omega
  · rfl

#print axioms schurWalkPolynomial_leading_forward
#print axioms schurWalkPolynomial_forbidden_orders

open Filter Topology
open scoped Matrix.Norms.Operator

def finiteSchurPolynomial (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) (N : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ[X] :=
  gradedHarmonicMatrix (resonantHarmonic h) (resonantBlock w R h C D x y 1) +
    ∑ n ∈ Finset.range N, schurWalkPolynomial w R h C D x y E n

private theorem graded_resonant_eval (w : ℝ) (R : ℤ) (h : ℕ) (C D x y s : ℝ) :
    (gradedHarmonicMatrix (resonantHarmonic h) (resonantBlock w R h C D x y 1)).map
      (evalRingHom (s : ℂ)) = resonantBlock w R h C D x y s := by
  ext i j
  change (monomial _ _).eval _ = harmonicEntry w R h C D x y s _ _
  rw [eval_monomial, harmonicEntry_grading w R h C D x y s]
  exact mul_comm _ _

/-- Actual finite Schur expansion, with every retained power represented
by a polynomial walk term and the remaining matrix inverse left in the
remainder. The last factor on the right is the endpoint coupling. -/
theorem finiteSchurPolynomial_eval_add_tail (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (N : ℕ) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0 : ℝ)),
      let U := (interiorDetuning w R h C D x y p.1 0)⁻¹
      let Q := U * (interiorHarmonicMatrix w R h C D x y p.2 - interiorHarmonicMatrix w R h C D x y 0)
      effectiveResonantBlock w R h C D x y p.1 p.2 =
        (finiteSchurPolynomial w R h C D x y p.1 N).map (evalRingHom (p.2 : ℂ)) +
          interiorToResonant w R h C D x y p.2 * Q^N *
            (interiorDetuning w R h C D x y p.1 p.2)⁻¹ * resonantToInterior w R h C D x y p.2 := by
  dsimp only
  filter_upwards [interior_detuning_neumann α hα R h C D x y hC,
    interior_detuning_truncate α hα R h C D x y hC N] with p hn ht
  obtain ⟨hu, _, _⟩ := hn
  simp only [← Matrix.nonsing_inv_eq_ringInverse] at ht
  conv_lhs => rw [effectiveResonantBlock, ht]
  change _ = (evalRingHom (p.2 : ℂ)).mapMatrix (finiteSchurPolynomial _ R h C D x y p.1 N) + _
  simp only [finiteSchurPolynomial, map_add, map_sum, RingHom.mapMatrix_apply,
    graded_resonant_eval, schurWalkPolynomial_eval _ R h C D x y p.1 p.2 _ hu]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc, add_assoc]

#print axioms finiteSchurPolynomial_eval_add_tail


/-- The off-diagonal finite expansion has no powers below h, and no
power h+1. The direct crossing is retained at h when it exists. -/
theorem finiteSchur_offDiagonal_forbidden (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E : ℝ) (N k : ℕ) (hk : k < h ∨ k = h+1) :
    (finiteSchurPolynomial w R h C D x y E N 1 0).coeff k = 0 := by
  have hd : resonantHarmonic h 1-resonantHarmonic h 0 = (h : ℤ) := by
    simp [resonantHarmonic]
  have hd' : (resonantHarmonic h 1-resonantHarmonic h 0).natAbs = h := by simp [hd]
  have hk' : (k : ℤ) < resonantHarmonic h 1-resonantHarmonic h 0 ∨
      (k : ℤ) = resonantHarmonic h 1-resonantHarmonic h 0+1 := by
    rw [hd]
    omega
  simp only [finiteSchurPolynomial, Matrix.add_apply, gradedHarmonicMatrix, coeff_add,
    Matrix.sum_apply, finsetSum_coeff, coeff_monomial, hd']
  simp only [ite_eq_right (by omega : h ≠ k), zero_add]
  exact Finset.sum_eq_zero fun n _ =>
    schurWalkPolynomial_forbidden_orders w R h C D x y E n 1 0 k hk'

#print axioms finiteSchur_offDiagonal_forbidden

/-- The finite off-diagonal polynomial is a leading term at order h
plus terms divisible by the order h+2 power of the restoring parameter. -/
theorem finiteSchur_offDiagonal_factor (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E : ℝ) (N : ℕ) :
    let F := finiteSchurPolynomial w R h C D x y E N 1 0
    ∃ H : ℂ[X], F = monomial h (F.coeff h) + X^(h+2)*H := by
  dsimp only
  let F := finiteSchurPolynomial w R h C D x y E N 1 0
  have hd : X^(h+2) ∣ F-monomial h (F.coeff h) := by
    rw [X_pow_dvd_iff]
    intro k hk
    simp only [coeff_sub, coeff_monomial]
    by_cases he : h = k
    · subst k
      simp
    · rw [ite_eq_right he, sub_zero]
      exact finiteSchur_offDiagonal_forbidden w R h C D x y E N k (by omega)
  obtain ⟨H,hH⟩ := hd
  refine ⟨H,?_⟩
  exact (sub_eq_iff_eq_add.mp hH).trans (add_comm _ _)

#print axioms finiteSchur_offDiagonal_factor

theorem schurWalkBackward_eq_zero_iff (h : ℕ) (i j : Fin 2) (n : ℕ)
    (a b : HarmonicInterior h) (p : Fin n → HarmonicInterior h) :
    schurWalkBackward h i j n a b p = 0 ↔
      a.val ≤ resonantHarmonic h i ∧
        harmonicWalkForward Subtype.val a n p ∧ resonantHarmonic h j ≤ b.val := by
  simp only [schurWalkBackward, Nat.add_eq_zero_iff, Int.toNat_eq_zero, sub_nonpos,
    harmonicWalkBackward_eq_zero_iff, and_assoc]


/-- The finite correction to the diagonal coefficient begins at order
two, since a walk must leave the resonant harmonic and return. -/
theorem finiteSchur_diagonal_factor (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E : ℝ) (N : ℕ) :
    ∃ H : ℂ[X], finiteSchurPolynomial w R h C D x y E N 0 0 =
      Polynomial.C (rowFreeEnergy w R h C 0 : ℂ) + X^2*H := by
  let F := finiteSchurPolynomial w R h C D x y E N 0 0
  let c : ℂ := rowFreeEnergy w R h C 0
  have hr : resonantHarmonic h (0 : Fin 2) = 0 := by simp [resonantHarmonic]
  have hbase : (gradedHarmonicMatrix (resonantHarmonic h)
      (resonantBlock w R h C D x y 1)) 0 0 = Polynomial.C c := by
    simp [gradedHarmonicMatrix, resonantBlock, hr, harmonicEntry, c]
  have hzero (n : ℕ) : (schurWalkPolynomial w R h C D x y E n 0 0).coeff 0 = 0 := by
    rw [schurWalkPolynomial_coeff]
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro p _
    have ha := (Finset.mem_filter.mp a.property).2.1
    have hh : schurWalkOrder h 0 0 n a b p ≠ 0 := by
      unfold schurWalkOrder
      rw [hr]
      omega
    simp only [ite_eq_right hh]
  have hone (n : ℕ) : (schurWalkPolynomial w R h C D x y E n 0 0).coeff 1 = 0 :=
    schurWalkPolynomial_forbidden_orders w R h C D x y E n 0 0 1 (by simp)
  have hdiv : X^2 ∣ F - Polynomial.C c := by
    rw [X_pow_dvd_iff]
    intro k hk
    simp only [F, finiteSchurPolynomial, Matrix.add_apply, Matrix.sum_apply, hbase, add_sub_cancel_left,
      finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro n _
    have h01 : k = 0 ∨ k = 1 := by omega
    rcases h01 with rfl | rfl
    · exact hzero n
    · exact hone n
  obtain ⟨H,hH⟩ := hdiv
  exact ⟨H,(sub_eq_iff_eq_add.mp hH).trans (add_comm _ _)⟩

#print axioms finiteSchur_diagonal_factor

end ExtendedHarper
