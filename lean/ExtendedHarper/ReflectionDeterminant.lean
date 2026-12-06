import ExtendedHarper.IrrationalReflection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots

/-! Manuscript Lemma 3.1, determinant step (paper.tex lines 260–272).
The signed numerator uses the tridiagonal matrix on intervals, triangularized
by the columns of inverse powers of the marked phases. -/

noncomputable section

namespace ExtendedHarper.Reflection

open Matrix Finset

variable {K : Type*} [Field K] {h : ℕ}

def intervalPrev (i : Fin h) : Fin h := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩
def intervalNext (i : Fin h) : Fin h :=
  if hn : i.val + 1 < h then ⟨i.val + 1, hn⟩ else i

/-- The paper's matrix B. At an exterior edge the corresponding coefficient is
zero, so the arbitrary clamped index makes no contribution. -/
def intervalMatrix (z : Fin h → K) (a b u v y : K) :
    Matrix (Fin h) (Fin h) K :=
  .of fun i j => (if j = i then y + (u+v)*z i else 0) +
    (if j = intervalPrev i then u*(a-z i) else 0) +
    (if j = intervalNext i then v*(b-z i) else 0)

private def triangularMatrix (z : Fin h → K) (q u v y : K) :
    Matrix (Fin h) (Fin h) K :=
  .of fun i j => (if i = j then y + u*z j + v/(z j) else 0) +
    (if i = intervalPrev j then (u+v)-u*q^j.val-v*(q⁻¹)^j.val else 0)

private theorem triangularMatrix_upper (z : Fin h → K) (q u v y : K) :
    (triangularMatrix z q u v y).IsUpperTriangular := by
  intro i j hij
  have hin : i ≠ j := ne_of_gt hij
  have hip : i ≠ intervalPrev j := by
    intro hh
    have he := congrArg Fin.val hh
    dsimp [intervalPrev] at he
    change j.val < i.val at hij
    omega
  simp [triangularMatrix, hin, hip]

private theorem triangularMatrix_diag (z : Fin h → K) (q u v y : K) (j : Fin h) :
    triangularMatrix z q u v y j j = y + u*z j + v/(z j) := by
  by_cases hj : j.val = 0
  · simp [triangularMatrix, hj]
  · have hne : j ≠ intervalPrev j := by
      intro hh
      have he := congrArg Fin.val hh
      dsimp [intervalPrev] at he
      omega
    simp [triangularMatrix, hne]

private theorem interval_mul_vandermonde (z : Fin h → K) (a b q u v y : K)
    (hz : ∀ i, z i = a*q^i.val) (hnz : ∀ i, z i ≠ 0)
    (hr : ∀ j, b*(q⁻¹)^j.val = (z j)⁻¹)
    (hL : ∀ i, i.val = 0 → z i = a)
    (hR : ∀ i, ¬i.val + 1 < h → z i = b)
    (hq : q ≠ 0) :
    intervalMatrix z a b u v y * Matrix.vandermonde (fun i => (z i)⁻¹) =
      Matrix.vandermonde (fun i => (z i)⁻¹) * triangularMatrix z q u v y := by
  ext i j
  simp only [Matrix.mul_apply, intervalMatrix, triangularMatrix, Matrix.of_apply,
    Matrix.vandermonde_apply, add_mul, mul_add, Finset.sum_add_distrib,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hleft : u*(a-z i)*((z (intervalPrev i))⁻¹)^j.val =
      u*(a-z i)*(q^j.val*((z i)⁻¹)^j.val) := by
    by_cases hi : i.val = 0
    · simp [hL i hi]
    · have hp : z (intervalPrev i) * q = z i := by
        rw [hz (intervalPrev i), hz i, mul_assoc, ← pow_succ]
        congr 2
        dsimp [intervalPrev]
        omega
      have hp' : (z (intervalPrev i))⁻¹ = q*(z i)⁻¹ := by
        rw [← hp]
        have hnp := hnz (intervalPrev i)
        field_simp
      rw [hp', mul_pow]
  have hright : v*(b-z i)*((z (intervalNext i))⁻¹)^j.val =
      v*(b-z i)*((q⁻¹)^j.val*((z i)⁻¹)^j.val) := by
    by_cases hi : i.val + 1 < h
    · have hn : z (intervalNext i) = z i*q := by
        rw [hz (intervalNext i), hz i, mul_assoc, ← pow_succ]
        simp [intervalNext, hi]
      have hn' : (z (intervalNext i))⁻¹ = q⁻¹ * (z i)⁻¹ := by
        rw [hn]
        have hni := hnz i
        field_simp
      rw [hn', mul_pow]
    · simp [hR i hi]
  have hprev : ((z i)⁻¹)^(intervalPrev j).val * ((u+v)-u*q^j.val-v*(q⁻¹)^j.val) =
      (z i)*((z i)⁻¹)^j.val * ((u+v)-u*q^j.val-v*(q⁻¹)^j.val) := by
    by_cases hj : j.val = 0
    · simp [hj]
    · have hsucc : (intervalPrev j).val + 1 = j.val := by dsimp [intervalPrev]; omega
      have hc : z i * ((z i)⁻¹)^j.val = ((z i)⁻¹)^(intervalPrev j).val := by
        rw [← hsucc, pow_succ, mul_comm _ ((z i)⁻¹), ← mul_assoc,
          mul_inv_cancel₀ (hnz i), one_mul]
      rw [hc]
  rw [hleft, hright, hprev, div_eq_mul_inv, ← hr j]
  conv_rhs => rw [hz j]
  ring

/-- Uniqueness of interpolation gives independence of the reciprocal-power
columns: a relation would be a polynomial of degree below the number of
distinct inverse phase points, vanishing at all of them. -/
theorem intervalReciprocalColumns_injective (z : Fin h → K) (hinj : Function.Injective z) :
    Function.Injective (Matrix.vandermonde (fun i => (z i)⁻¹)).mulVec := by
  classical
  intro f g hfg
  by_cases hh : h = 0
  · subst h
    exact funext fun i => Fin.elim0 i
  let P : Polynomial K := ∑ j : Fin h, Polynomial.monomial j.val (f j-g j)
  have hPdeg : P.natDegree < Fintype.card (Fin h) := by
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := h-1) ?_) (by omega)
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  have hzP (i : Fin h) : P.eval ((z i)⁻¹) = 0 := by
    have hi := congrFun hfg i
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] at hi
    unfold P
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, sub_mul]
    rw [Finset.sum_sub_distrib]
    simp_rw [mul_comm (f _) _, mul_comm (g _) _]
    exact sub_eq_zero.mpr hi
  have hP₀ : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (inv_injective.comp hinj) hzP hPdeg
  ext i
  have hc : P.coeff i.val = f i-g i := by
    unfold P
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hji' : j.val ≠ i.val := fun hji' => hji (Fin.ext hji')
      simp [Polynomial.coeff_monomial,hji']
    · simp
  rw [hP₀, Polynomial.coeff_zero] at hc
  exact sub_eq_zero.mp hc.symm

/-- Equation (3.5): the signed determinant is the product of the marked factors,
not merely a modulus identity. No distinct-root assumption on u and v. -/
theorem intervalMatrix_det (z : Fin h → K) (a b q u v y : K)
    (hz : ∀ i, z i = a*q^i.val) (hnz : ∀ i, z i ≠ 0)
    (hinj : Function.Injective z) (hr : ∀ j, b*(q⁻¹)^j.val = (z j)⁻¹)
    (hL : ∀ i, i.val = 0 → z i = a)
    (hR : ∀ i, ¬i.val + 1 < h → z i = b) (hq : q ≠ 0) :
    (intervalMatrix z a b u v y).det = ∏ j, (y + u*z j + v/(z j)) := by
  have hv := interval_mul_vandermonde z a b q u v y hz hnz hr hL hR hq
  have hd := congrArg Matrix.det hv
  rw [Matrix.det_mul, Matrix.det_mul,
    mul_comm (Matrix.vandermonde (fun i => (z i)⁻¹)).det (triangularMatrix z q u v y).det] at hd
  have hdet : (Matrix.vandermonde (fun i => (z i)⁻¹)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (intervalReciprocalColumns_injective z hinj)))
  rw [mul_right_cancel₀ hdet hd, Matrix.det_of_isUpperTriangular (triangularMatrix_upper ..)]
  exact Finset.prod_congr rfl fun j _ => triangularMatrix_diag z q u v y j

#print axioms intervalMatrix_det


private theorem pow_injective_of_nonroot (q : K) (hq : q ≠ 0)
    (hroot : ∀ n : ℕ, 0 < n → q^n ≠ 1) : Function.Injective (fun n : ℕ => q^n) := by
  intro a b hab
  rcases lt_trichotomy a b with h | h | h
  · exfalso
    apply hroot (b-a) (Nat.sub_pos_of_lt h)
    apply mul_left_cancel₀ (pow_ne_zero a hq)
    rw [← pow_add, Nat.add_sub_of_le h.le, mul_one]
    exact hab.symm
  · exact h
  · exfalso
    apply hroot (a-b) (Nat.sub_pos_of_lt h)
    apply mul_left_cancel₀ (pow_ne_zero b hq)
    rw [← pow_add, Nat.add_sub_of_le h.le, mul_one]
    exact hab

theorem intervalMatrix_geometric_det (a q u v y : K) (ha : a ≠ 0) (hq : q ≠ 0)
    (hroot : ∀ n : ℕ, 0 < n → q^n ≠ 1) (hres : a^2*q^(h-1) = 1) :
    let z : Fin h → K := fun j => a*q^j.val
    (intervalMatrix z a a⁻¹ u v y).det = ∏ j, (y + u*z j + v/(z j)) := by
  dsimp only
  apply intervalMatrix_det (q := q)
  · intro i
    rfl
  · intro i
    exact mul_ne_zero ha (pow_ne_zero _ hq)
  · intro i j hij
    exact Fin.ext ((pow_injective_of_nonroot q hq hroot) (mul_left_cancel₀ ha hij))
  · intro j
    rw [inv_pow]
    have hqj : q^j.val ≠ 0 := pow_ne_zero _ hq
    field_simp
  · intro j hj
    rw [hj, pow_zero, mul_one]
  · intro j hj
    have hj' : j.val = h-1 := by omega
    rw [hj']
    rw [← one_div]
    apply (eq_div_iff ha).2
    calc
      a*q^(h-1)*a = a^2*q^(h-1) := by ring
      _ = 1 := hres
  · exact hq

/-- Vandermonde step in the actual irrational-field normalization of §3.2. -/
theorem physical_intervalMatrix_det (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (u v y : ℂ) :
    let w := Real.pi * α
    let q := phase (2*w)
    let k := phase (R*Real.pi - h*w)
    let a := phase w * k
    let z : Fin h → ℂ := fun j => a*q^j.val
    (intervalMatrix z a a⁻¹ u v y).det = ∏ j : Fin h, physicalFactor q k (phase w) u v y j.val := by
  dsimp only
  set w := Real.pi * α
  set q := phase (2*w)
  set k := phase (R*Real.pi-h*w)
  set a := phase w * k with ha_def
  have hq : q ≠ 0 := phase_ne_zero _
  have ha : a ≠ 0 := mul_ne_zero (phase_ne_zero _) (phase_ne_zero _)
  have hroot (n : ℕ) (hn : 0 < n) : q^n ≠ 1 := by
    change phase (2*(Real.pi*α)) ^ n ≠ 1
    rw [← mul_assoc]
    exact phase_pow_ne_one_of_irrational α hα n hn
  have hη : (phase w)^2 = q := by rw [phase_pow]; norm_num [q]
  have har : a^2*q^(h-1) = 1 := by
    rw [show a^2 = (phase w)^2*k^2 by rw [ha_def, mul_pow], hη]
    have hqh : q * q^(h-1) = q^h := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
    rw [mul_comm q (k^2), mul_assoc, hqh]
    exact resonant_phase w R h
  rw [intervalMatrix_geometric_det a q u v y ha hq hroot har]
  exact Finset.prod_congr rfl (fun i _ => by simp [physicalFactor, ha_def, mul_assoc])

#print axioms physical_intervalMatrix_det

end ExtendedHarper.Reflection
