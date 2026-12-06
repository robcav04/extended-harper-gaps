import ExtendedHarper.ReflectionTilings
import ExtendedHarper.RestoringSymmetries
import Mathlib.Algebra.BigOperators.Intervals

/-! The second equality in (3.5): opposite midpoint angles are paired
and the odd central factor is retained with its sign. -/

noncomputable section

namespace ExtendedHarper.Reflection

open Finset
open scoped BigOperators

def midpointAngle (w : ℝ) (R : ℤ) (h j : ℕ) : ℝ :=
  (R : ℝ)*Real.pi + (2*(j : ℝ)+1-(h : ℝ))*w

def restoredMark (x y P θ : ℝ) : ℝ :=
  x^2 + y^2 + 2*x*y*Real.cos θ - 4*P*(Real.sin θ)^2

private theorem midpoint_pair_relation (w : ℝ) (R : ℤ) (h j : ℕ) (hj : j < h) :
    midpointAngle w R h (h-1-j) = -midpointAngle w R h j + R*(2*Real.pi) := by
  have hn : h-1-j+j+1 = h := by omega
  have hr : ((h-1-j : ℕ) : ℝ) + j+1 = h := by exact_mod_cast hn
  unfold midpointAngle
  linear_combination 2*w*hr

theorem midpoint_pair_phase (w : ℝ) (R : ℤ) (h j : ℕ) (hj : j < h) :
    phase (midpointAngle w R h (h-1-j)) = phase (-midpointAngle w R h j) := by
  rw [midpoint_pair_relation w R h j hj, phase_add, phase_int_twopi, mul_one]

private theorem midpoint_pair_mark (w : ℝ) (R : ℤ) (h j : ℕ) (hj : j < h) (x y P : ℝ) :
    restoredMark x y P (midpointAngle w R h (h-1-j)) =
      restoredMark x y P (midpointAngle w R h j) := by
  unfold restoredMark
  rw [midpoint_pair_relation w R h j hj, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  simp

private theorem phase_int_pi (R : ℤ) : phase (R*Real.pi) = (-1 : ℂ)^R := by
  unfold phase
  push_cast
  rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private theorem phase_int_pi_inv (R : ℤ) : (phase (R*Real.pi))⁻¹ = phase (R*Real.pi) := by
  rw [phase_inv]
  have he : R*Real.pi = -(R*Real.pi)+R*(2*Real.pi) := by ring
  nth_rw 2 [he]
  rw [phase_add, phase_int_twopi, mul_one]

private theorem midpoint_centre (w : ℝ) (R : ℤ) (h : ℕ) (hh : h % 2 = 1) :
    midpointAngle w R h (h/2) = R*Real.pi := by
  have hn : 2*(h/2)+1 = h := by omega
  have hr : 2*((h/2 : ℕ) : ℝ)+1 = h := by exact_mod_cast hn
  unfold midpointAngle
  rw [sub_eq_zero.mpr hr, zero_mul, add_zero]

private theorem prod_range_pairs {M : Type*} [CommMonoid M] (f : ℕ → M) (h : ℕ) :
    (∏ j ∈ range h, f j) =
      f (h/2)^(h%2) * ∏ j ∈ range (h/2), f j * f (h-1-j) := by
  set k := h/2
  set r := h%2
  have hh : k+r+k = h := by omega
  have hr : r = 0 ∨ r = 1 := by omega
  have hsplit : (∏ j ∈ range h, f j) =
      ((∏ j ∈ range k, f j) * (∏ j ∈ range r, f (k+j))) *
        ∏ j ∈ range k, f (k+r+j) := by
    conv_lhs => rw [← hh, prod_range_add, prod_range_add f k r]
  rw [hsplit, ← prod_range_reflect (fun j => f (k+r+j)) k]
  have hm : (∏ j ∈ range r, f (k+j)) = f k ^ r := by
    rcases hr with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hm, mul_comm (∏ j ∈ range k, f j) (f k ^ r), mul_assoc, ← prod_mul_distrib]
  apply congrArg (f k ^ r * ·)
  apply prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show k+r+(k-1-j) = h-1-j by omega]

theorem midpoint_pair_factor (w : ℝ) (R : ℤ) (h j : ℕ) (hj : j < h)
    (x y P : ℝ) (u v : ℂ) (hs : u+v = (x : ℂ)) (hp : u*v = (P : ℂ)) :
    markFactor u v y (midpointAngle w R h j) * markFactor u v y (midpointAngle w R h (h-1-j)) =
      (restoredMark x y P (midpointAngle w R h j) : ℂ) := by
  have hm : markFactor u v y (midpointAngle w R h (h-1-j)) =
      markFactor u v y (-midpointAngle w R h j) := by
    unfold markFactor
    rw [midpoint_pair_phase w R h j hj]
  rw [hm, paired_mark, hs]
  push_cast [restoredMark]
  linear_combination -4 * Complex.sin (midpointAngle w R h j) ^ 2 * hp

private theorem centre_factor (w : ℝ) (R : ℤ) (h : ℕ) (hh : h % 2 = 1)
    (x y : ℝ) (u v : ℂ) (hs : u+v = (x : ℂ)) :
    markFactor u v y (midpointAngle w R h (h/2)) =
      (y : ℂ) + (-1 : ℂ)^R*(x : ℂ) := by
  rw [midpoint_centre w R h hh, markFactor, div_eq_mul_inv, phase_int_pi_inv, phase_int_pi, ← hs]
  ring

theorem midpoint_factor_product (w : ℝ) (R : ℤ) (h : ℕ)
    (x y P : ℝ) (u v : ℂ) (hs : u+v = (x : ℂ)) (hp : u*v = (P : ℂ)) :
    (∏ j : Fin h, markFactor u v y (midpointAngle w R h j.val)) =
      ((y : ℂ) + (-1 : ℂ)^R*(x : ℂ))^(h%2) *
        ∏ j ∈ range (h/2), (restoredMark x y P (midpointAngle w R h j) : ℂ) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => markFactor u v y (midpointAngle w R h j)) h,
    prod_range_pairs]
  congr 1
  · have hh : h%2 = 0 ∨ h%2 = 1 := by omega
    rcases hh with h0 | h1
    · simp [h0]
    · rw [centre_factor w R h h1 x y u v hs]
  · apply prod_congr rfl
    intro j hj
    apply midpoint_pair_factor w R h j _ x y P u v hs hp
    have := mem_range.mp hj
    omega

#print axioms midpoint_factor_product

theorem physicalFactor_eq_midpointFactor (w : ℝ) (R : ℤ) (h j : ℕ) (u v y : ℂ) :
    physicalFactor (phase (2*w)) (phase (R*Real.pi-h*w)) (phase w) u v y j =
      markFactor u v y (midpointAngle w R h j) := by
  unfold physicalFactor markFactor
  dsimp only
  rw [phase_pow, ← phase_add, ← phase_add]
  have hh : w + (R*Real.pi-h*w+(j : ℝ)*(2*w)) = midpointAngle w R h j := by
    unfold midpointAngle
    ring
  rw [hh]

theorem midpoint_factor_product_ne_zero_iff (w : ℝ) (R : ℤ) (h : ℕ)
    (x y P : ℝ) (u v : ℂ) (hs : u+v = (x : ℂ)) (hp : u*v = (P : ℂ)) :
    (∏ j : Fin h, markFactor u v y (midpointAngle w R h j.val)) ≠ 0 ↔
      ∀ j < h, restoredMark x y P (midpointAngle w R h j) ≠ 0 := by
  rw [Fin.prod_univ_eq_prod_range (fun j => markFactor u v y (midpointAngle w R h j)) h,
    Finset.prod_ne_zero_iff]
  constructor
  · intro hn j hj
    have hh : h-1-j < h := by omega
    have hm := mul_ne_zero (hn j (mem_range.mpr hj)) (hn _ (mem_range.mpr hh))
    rw [midpoint_pair_factor w R h j hj x y P u v hs hp] at hm
    exact_mod_cast hm
  · intro hn j hj
    have hj' := mem_range.mp hj
    have hh := midpoint_pair_factor w R h j hj' x y P u v hs hp
    intro hz
    rw [hz, zero_mul] at hh
    have he : restoredMark x y P (midpointAngle w R h j) = 0 := by exact_mod_cast hh.symm
    exact hn j hj' he

theorem intermediate_detuning_product_ne_zero (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (c : ℂ) (hc : c ≠ 0) :
    let w := Real.pi * α
    let q := phase (2*w)
    let k := phase (R*Real.pi-h*w)
    (∏ j ∈ range (h-1), (freeEnergy q k c 0 - freeEnergy q k c (j+1))) ≠ 0 := by
  dsimp only
  set w := Real.pi*α
  set q := phase (2*w)
  set k := phase (R*Real.pi-h*w)
  apply prod_ne_zero_iff.mpr
  intro j hj
  have hj' := mem_range.mp hj
  apply detuning_ne_zero q k c h (j+1) (phase_ne_zero _) (phase_ne_zero _) hc
    (resonant_phase w R h)
  · intro n hn
    change phase (2*(Real.pi*α)) ^ n ≠ 1
    rw [← mul_assoc]
    exact phase_pow_ne_one_of_irrational α hα n hn
  · omega
  · omega

/-- Both equalities of (3.5), with the denominator and numerator from the
actual determinant path, including the signed middle factor. -/
theorem manuscript_paired_reflection_formula (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hc : (C : ℂ) ≠ 0) (u v : ℂ)
    (huv : u*v = ((C*D : ℝ) : ℂ)) (hs : u+v = (x : ℂ)) :
    let w := Real.pi * α
    let q := phase (2*w)
    let k := phase (R*Real.pi-h*w)
    let η := phase w
    let Z := fun j : ℕ => η*k*q^j
    let δ := fun j : ℕ => freeEnergy q k (C : ℂ) 0 - freeEnergy q k (C : ℂ) j
    let den := ∏ j ∈ range (h-1), δ (j+1)
    tilingWeight (fun j => (y : ℂ)+(x : ℂ)*Z j)
      (fun j => (D : ℂ)*(k*q^(j+1))*δ (j+1)) 0 h / den =
      (((y : ℂ)+(-1 : ℂ)^R*(x : ℂ))^(h%2) *
        ∏ j ∈ range (h/2), (restoredMark x y (C*D) (midpointAngle w R h j) : ℂ)) / den := by
  dsimp only
  have hp := manuscript_forward_tiling_formula α hα R h hh (C : ℂ) (D : ℂ) u v y hc
    (by simpa only [Complex.ofReal_mul] using huv)
  dsimp only at hp
  rw [hs] at hp
  rw [hp]
  simp_rw [physicalFactor_eq_midpointFactor]
  rw [midpoint_factor_product _ R h x y (C*D) u v hs huv]

/-- At irrational flux the determinant amplitude is nonzero exactly when
every printed mark is nonzero. -/
theorem manuscript_reflection_ne_zero_iff (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hc : (C : ℂ) ≠ 0) (u v : ℂ)
    (huv : u*v = ((C*D : ℝ) : ℂ)) (hs : u+v = (x : ℂ)) :
    let w := Real.pi * α
    let q := phase (2*w)
    let k := phase (R*Real.pi-h*w)
    let η := phase w
    let Z := fun j : ℕ => η*k*q^j
    let δ := fun j : ℕ => freeEnergy q k (C : ℂ) 0 - freeEnergy q k (C : ℂ) j
    let den := ∏ j ∈ range (h-1), δ (j+1)
    tilingWeight (fun j => (y : ℂ)+(x : ℂ)*Z j)
      (fun j => (D : ℂ)*(k*q^(j+1))*δ (j+1)) 0 h / den ≠ 0 ↔
      ∀ j < h, restoredMark x y (C*D) (midpointAngle w R h j) ≠ 0 := by
  dsimp only
  have hp := manuscript_forward_tiling_formula α hα R h hh (C : ℂ) (D : ℂ) u v y hc
    (by simpa only [Complex.ofReal_mul] using huv)
  dsimp only at hp
  rw [hs] at hp
  rw [hp, div_ne_zero_iff]
  simp_rw [physicalFactor_eq_midpointFactor]
  rw [midpoint_factor_product_ne_zero_iff _ R h x y (C*D) u v hs huv]
  exact and_iff_left (intermediate_detuning_product_ne_zero α hα R h C hc)

#print axioms manuscript_paired_reflection_formula
#print axioms manuscript_reflection_ne_zero_iff

/-- The angles of the determinant are the angles in Theorem 1.1,
with exactly the manuscript's integer and flux normalization. -/
theorem midpointAngle_eq_markAngle (α : ℝ) (label : ℤ × ℤ) (j : ℕ) :
    midpointAngle (Real.pi*α) (1-label.1) label.2.natAbs j = markAngle α label j := by
  unfold midpointAngle markAngle
  push_cast
  ring

theorem restoredMark_eq_original (t : Hoppings) (x y θ : ℝ)
    (hS : x^2+y^2 = t.east^2+t.north^2+(t.southeast+t.northeast)^2-(magnitude t)^2)
    (hT : x*y = (t.east*t.north*(t.southeast+t.northeast))/magnitude t) :
    restoredMark x y (restoringC t*restoringD t) θ = mark t θ := by
  rw [mark_eq_restored t x y θ hS hT]
  unfold restoredMark
  ring

#print axioms midpointAngle_eq_markAngle

/-- The two roots used in (3.5) always exist, including the repeated
and nonreal cases. -/
theorem exists_reflection_roots (x P : ℝ) :
    ∃ u v : ℂ, u+v = (x : ℂ) ∧ u*v = (P : ℂ) := by
  let Δ := x^2-4*P
  have he : ∃ d : ℂ, d^2 = (Δ : ℂ) := by
    by_cases h : 0 ≤ Δ
    · exact ⟨(Real.sqrt Δ : ℂ), by exact_mod_cast Real.sq_sqrt h⟩
    · have hs : ((Real.sqrt (-Δ) : ℝ) : ℂ)^2 = ((-Δ : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (neg_nonneg.mpr (le_of_not_ge h))
      refine ⟨(Real.sqrt (-Δ) : ℂ)*Complex.I,?_⟩
      rw [mul_pow, hs, Complex.I_sq, Complex.ofReal_neg]
      ring
  obtain ⟨d,hd⟩ := he
  refine ⟨((x : ℂ)+d)/2, ((x : ℂ)-d)/2, by ring,?_⟩
  have hp : d^2 = (x : ℂ)^2 - 4*(P : ℂ) := by simpa only [Δ, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat] using hd
  linear_combination -hp/4

#print axioms exists_reflection_roots

end ExtendedHarper.Reflection
