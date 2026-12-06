import ExtendedHarper.JacobiSturmRecurrence
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! A generic nonzero-minor energy admits the usual finite Jacobi LDL
elimination. Negative pivots are precisely the Sturm sign changes. -/

noncomputable section
open Matrix Finset
namespace ExtendedHarper
set_option maxHeartbeats 1800000

def jacobiPivot (a b : ℕ → ℝ) (E : ℝ) (n : ℕ) : ℝ :=
  jacobiLeadingMinor a b E (n+1) / jacobiLeadingMinor a b E n

theorem jacobiPivot_zero (a b : ℕ → ℝ) (E : ℝ) :
    jacobiPivot a b E 0 = E-b 0 := by simp [jacobiPivot,jacobiLeadingMinor_zero,jacobiLeadingMinor_one]

theorem jacobiPivot_ne_zero (a b : ℕ → ℝ) (E : ℝ) (h : ∀ n, jacobiLeadingMinor a b E n ≠ 0)
    (n : ℕ) : jacobiPivot a b E n ≠ 0 := div_ne_zero (h _) (h _)

theorem jacobiPivot_succ (a b : ℕ → ℝ) (E : ℝ) (h : ∀ n, jacobiLeadingMinor a b E n ≠ 0)
    (n : ℕ) : jacobiPivot a b E (n+1) = E-b (n+1)-(a n)^2 / jacobiPivot a b E n := by
  rw [jacobiPivot,jacobiLeadingMinor_succ_succ,jacobiPivot]
  field_simp [h]

theorem jacobiPivot_negative_iff (a b : ℕ → ℝ) (E : ℝ)
    (ha : ∀ n, 0 < a n) (n : ℕ) :
    jacobiPivot a b E n < 0 ↔
      (jacobiDirichletResponse a b E (n+1) < 0 ∧ 0 < jacobiDirichletResponse a b E n) ∨
      (0 < jacobiDirichletResponse a b E (n+1) ∧ jacobiDirichletResponse a b E n < 0) := by
  have h₀ := jacobiDirichletResponse_sign a b E ha n
  have h₁ := jacobiDirichletResponse_sign a b E ha (n+1)
  rw [h₀.1,h₀.2,h₁.1,h₁.2,jacobiPivot,div_neg_iff,or_comm]

/-- Unit lower bidiagonal factor. The entry linking i+1 to i is c i. -/
def jacobiBidiagonal (c : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Reflection.tilingMatrix (fun _ => 1) (fun _ => 0) c 0 N

theorem jacobiBidiagonal_det (c : ℕ → ℝ) (N : ℕ) :
    (jacobiBidiagonal c N).det = 1 := by
  rw [jacobiBidiagonal,Reflection.tilingMatrix_det]
  simp only [zero_mul,neg_zero]
  have he (n r : ℕ) : Reflection.tilingWeight (K := ℝ) (fun _ => 1) (fun _ => 0) r n = 1 := by
    induction n using Nat.twoStepInduction generalizing r with
    | zero => rfl
    | one => rfl
    | more n _ ih => simp only [Reflection.tilingWeight,one_mul,zero_mul,add_zero,ih]
  exact he N 0

theorem jacobiBidiagonal_apply (c : ℕ → ℝ) (N : ℕ) (i j : Fin N) :
    jacobiBidiagonal c N i j = if i = j then 1 else if i.val = j.val+1 then c j.val else 0 := by
  unfold jacobiBidiagonal Reflection.tilingMatrix
  simp only [Matrix.of_apply,zero_add]
  by_cases h : i = j
  · subst j; simp
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp only [ite_eq_right h,ite_eq_right hn]
    by_cases h' : i.val = j.val+1
    · have h'' : j.val ≠ i.val+1 := by omega
      rw [ite_eq_right h'',ite_eq_left h']
    · simp [h']

private theorem weightedBidiagonal_sum (c : ℕ → ℝ) (N : ℕ) (j : Fin N)
    (f : Fin N → ℝ) :
    (∑ k : Fin N, f k*jacobiBidiagonal c N j k) =
      f j + if h : 0 < j.val then f ⟨j.val-1,by omega⟩ * c (j.val-1) else 0 := by
  classical
  by_cases h : 0 < j.val
  · let p : Fin N := ⟨j.val-1,by omega⟩
    have hp : p ≠ j := by intro he; have hh := congrArg Fin.val he; dsimp [p] at hh; omega
    have he (k : Fin N) :
        jacobiBidiagonal c N j k = (if k = j then 1 else 0) +
          (if k = p then c p.val else 0) := by
      rw [jacobiBidiagonal_apply]
      by_cases hj : k = j
      · subst k
        simp [hp.symm]
      · have he : j.val = k.val+1 ↔ k = p := by
          rw [← Fin.val_inj]
          dsimp [p]
          omega
        have hj' : j ≠ k := Ne.symm hj
        rw [ite_eq_right hj',ite_eq_right hj,zero_add]
        by_cases hh : k = p
        · subst k
          rw [ite_eq_left (he.mpr rfl),ite_eq_left rfl]
        · rw [ite_eq_right (fun h => hh (he.mp h)),ite_eq_right hh]
    simp_rw [he,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
    simp [h,p]
  · have hzero : j.val = 0 := by omega
    have he (k : Fin N) : j.val ≠ k.val+1 := by omega
    simp only [jacobiBidiagonal_apply,he,ite_false,dite_eq_right h,add_zero,mul_ite,mul_zero,mul_one]
    simp [eq_comm]

/-- The entries of L D Lᵀ, written in the same finite three-diagonal form. -/
theorem jacobiBidiagonal_gram (c d : ℕ → ℝ) (N : ℕ) :
    jacobiBidiagonal c N * diagonal (fun j : Fin N => d j.val) * (jacobiBidiagonal c N)ᵀ =
      Reflection.tilingMatrix (fun j => d j + if j = 0 then 0 else (c (j-1))^2*d (j-1))
        (fun j => c j*d j) (fun j => c j*d j) 0 N := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  rw [weightedBidiagonal_sum]
  simp only [Reflection.tilingMatrix,Matrix.of_apply,zero_add]
  by_cases he : i = j
  · subst i
    rw [jacobiBidiagonal_apply,ite_eq_left rfl,one_mul,ite_eq_left rfl]
    by_cases hj : 0 < j.val
    · rw [dite_eq_left hj,ite_eq_right (Nat.ne_of_gt hj),jacobiBidiagonal_apply]
      have hn : j ≠ (⟨j.val-1,by omega⟩ : Fin N) := by
        intro he
        have he' := congrArg Fin.val he
        change j.val = j.val-1 at he'
        omega
      rw [ite_eq_right hn]
      change d j.val + (if j.val = j.val-1+1 then c (j.val-1) else 0)*d (j.val-1)*c (j.val-1) = _
      rw [ite_eq_left (by omega)]
      ring
    · rw [dite_eq_right hj,ite_eq_left (by omega : j.val = 0)]
  · have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
    rw [ite_eq_right hne,jacobiBidiagonal_apply,ite_eq_right he]
    by_cases hj : 0 < j.val
    · rw [dite_eq_left hj,jacobiBidiagonal_apply]
      let p : Fin N := ⟨j.val-1,by omega⟩
      change (if i.val = j.val+1 then c j.val else 0)*d j.val +
        (if i = p then 1 else if i.val = p.val+1 then c p.val else 0)*d p.val*c p.val = _
      have hnp : i.val ≠ p.val+1 := by dsimp [p]; omega
      rw [ite_eq_right hnp]
      by_cases hi : i = p
      · subst i
        have hn : p.val ≠ j.val+1 := by dsimp [p]; omega
        rw [ite_eq_left rfl,ite_eq_right hn,ite_eq_left (show j.val = p.val+1 by dsimp [p]; omega)]
        ring
      · have hni : j.val ≠ i.val+1 := by
          intro hh
          apply hi
          apply Fin.ext
          dsimp [p]
          omega
        rw [ite_eq_right hni,ite_eq_right hi,zero_mul,zero_mul,add_zero]
        split_ifs <;> simp
    · have hz : j.val = 0 := by omega
      rw [dite_eq_right hj,add_zero,ite_eq_right (show j.val ≠ i.val+1 by omega)]
      split_ifs <;> simp

theorem jacobiFinite_LDL (a b : ℕ → ℝ) (E : ℝ)
    (h : ∀ n, jacobiLeadingMinor a b E n ≠ 0) (N : ℕ) :
    (diagonal (fun _ : Fin N => E)-realJacobiFiniteMatrix a b N) =
      jacobiBidiagonal (fun n => -a n/jacobiPivot a b E n) N *
        diagonal (fun j : Fin N => jacobiPivot a b E j.val) *
          (jacobiBidiagonal (fun n => -a n/jacobiPivot a b E n) N)ᵀ := by
  rw [jacobiBidiagonal_gram]
  have hd (j : ℕ) : jacobiPivot a b E j +
      (if j = 0 then 0 else (-a (j-1)/jacobiPivot a b E (j-1))^2*jacobiPivot a b E (j-1)) =
        E-b j := by
    cases j with
    | zero => simp [jacobiPivot_zero]
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,jacobiPivot_succ a b E h]
      field_simp [jacobiPivot_ne_zero a b E h]
      ring
  have ho (j : ℕ) : (-a j/jacobiPivot a b E j)*jacobiPivot a b E j = -a j :=
    div_mul_cancel₀ _ (jacobiPivot_ne_zero a b E h j)
  simp_rw [hd,ho]
  ext i j
  simp only [realJacobiFiniteMatrix,Reflection.tilingMatrix,Matrix.of_apply,Matrix.sub_apply,zero_add]
  by_cases he : i = j
  · subst j
    simp
  · have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp only [Matrix.diagonal_apply_ne _ he,ite_eq_right hne,zero_sub]
    split_ifs <;> simp

#print axioms jacobiFinite_LDL
end ExtendedHarper
