import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Signed reflection product

The substitution X ↦ qX implements the finite magnetic shift algebra.
Everything used at order h involves only the first h+1 coefficients; the
power series are a convenient notation for these finite computations.

The independent cross-check uses the factor move developed in
gap-leads-review report A (lead 2.1), report B (lead 1), and ws-iapo7y §7.
-/

noncomputable section
open PowerSeries
open scoped PowerSeries

namespace ExtendedHarper.Reflection

variable {K : Type*} [Field K]

def binom (b : K) : K⟦X⟧ := 1 + C b * X

def gaugeCoeff (q b : K) : ℕ → K
  | 0 => 1
  | n + 1 => (b * q ^ n * gaugeCoeff q b n) / (1 - q ^ (n + 1))

def gauge (q b : K) : K⟦X⟧ := PowerSeries.mk (gaugeCoeff q b)

@[simp] theorem gauge_coeff_zero (q b : K) : coeff 0 (gauge q b) = 1 := by
  simp [gauge, gaugeCoeff]

@[simp] theorem constantCoeff_rescale (q : K) (f : K⟦X⟧) :
    constantCoeff (rescale q f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

@[simp] theorem gauge_constantCoeff (q b : K) : constantCoeff (gauge q b) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, gauge_coeff_zero]

theorem gauge_eq (q b : K) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    gauge q b = binom b * rescale q (gauge q b) := by
  ext n
  cases n with
  | zero => simp [binom, add_mul, mul_assoc]
  | succ n =>
      simp only [binom, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul,
        coeff_succ_X_mul, coeff_rescale, gauge, coeff_mk]
      rw [gaugeCoeff]
      have hd : 1 - q ^ (n + 1) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (hq (n + 1) (Nat.succ_pos n)))
      field_simp
      ring

theorem gauge_rescale_inv (q b : K) (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    rescale q⁻¹ (gauge q b) = binom (b * q⁻¹) * gauge q b := by
  conv_lhs => rw [gauge_eq q b hq]
  rw [map_mul, rescale_rescale, mul_inv_cancel₀ hq0, rescale_one, RingHom.id_apply]
  have hC (x : K) : rescale q⁻¹ (C x) = C x := by
    ext n
    cases n <;> simp [coeff_C]
  simp only [binom, map_add, map_one, map_mul, hC, rescale_X]
  rw [← mul_assoc, ← map_mul]

/-- The forward word: on the forward wave there may be a step of length two. -/
def raw (q k c a b y : K) (f : K⟦X⟧) : K⟦X⟧ :=
  C (c * k) * binom a * binom b * rescale q f +
    C (c * k⁻¹) * rescale q⁻¹ f + C y * X * f

/-- After moving one bond factor to the return wave, only single steps remain. -/
def single (q k c a b y : K) (f : K⟦X⟧) : K⟦X⟧ :=
  C (c * k) * binom a * rescale q f +
    C (c * k⁻¹) * binom (b * q⁻¹) * rescale q⁻¹ f + C y * X * f

theorem raw_mul_gauge (q k c a b y : K) (f : K⟦X⟧) (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    raw q k c a b y (gauge q b * f) = gauge q b * single q k c a b y f := by
  simp only [raw, single, map_mul, gauge_rescale_inv q b hq0 hq]
  calc
    _ = C (c*k) * binom a * (binom b * rescale q (gauge q b)) * rescale q f +
        C (c*k⁻¹) * binom (b*q⁻¹) * gauge q b * rescale q⁻¹ f +
        C y * X * (gauge q b * f) := by simp only [map_mul]; ring
    _ = _ := by rw [← gauge_eq q b hq]; simp only [map_mul]; ring

def freeEnergy (q k c : K) (n : ℕ) : K :=
  c * k * q ^ n + c * k⁻¹ * (q⁻¹) ^ n

def transmittedBond (q k c a b y : K) (n : ℕ) : K :=
  c * k * a * q ^ n + c * k⁻¹ * (b * q⁻¹) * (q⁻¹) ^ n + y

theorem coeff_single_zero (q k c a b y : K) (f : K⟦X⟧) :
    coeff 0 (single q k c a b y f) = freeEnergy q k c 0 * coeff 0 f := by
  simp [single, binom, freeEnergy, add_mul, mul_assoc]

theorem coeff_single_succ (q k c a b y : K) (f : K⟦X⟧) (n : ℕ) :
    coeff (n + 1) (single q k c a b y f) =
      freeEnergy q k c (n + 1) * coeff (n + 1) f +
        transmittedBond q k c a b y n * coeff n f := by
  simp only [single, binom, freeEnergy, transmittedBond, mul_add, add_mul, one_mul,
    map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_rescale]
  ring

theorem coeff_mul_eq_of_lower_zero (g r : K⟦X⟧) (n : ℕ)
    (hg : coeff 0 g = 1) (hr : ∀ j < n, coeff j r = 0) :
    coeff n (g * r) = coeff n r := by
  classical
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0,n)]
  · simp [hg]
  · rintro ⟨i,j⟩ hij hne
    have hs : i + j = n := Finset.mem_antidiagonal.mp hij
    have hi : 0 < i := by
      by_contra! hi
      have hi' : i = 0 := by omega
      have hj' : j = n := by omega
      exact hne (by simp [hi',hj'])
    rw [hr j (by omega), mul_zero]
  · simp


theorem coeff_raw_of_lower_zero (q k c a b y : K) (f : K⟦X⟧) (n : ℕ)
    (hf : ∀ j < n, coeff j f = 0) :
    coeff n (raw q k c a b y f) = freeEnergy q k c n * coeff n f := by
  have hx (d : ℕ) (hd : 0 < d) :
      coeff n ((X : K⟦X⟧) ^ d * rescale q f) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_rescale, hf _ (by omega), mul_zero]
    · rfl
  have hy : coeff n ((X : K⟦X⟧) ^ 1 * f) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · exact hf _ (by omega)
    · rfl
  rw [show raw q k c a b y f =
      C (c*k) * rescale q f + C (c*k⁻¹) * rescale q⁻¹ f +
      C (c*k*(a+b)) * (X ^ 1 * rescale q f) +
      C (c*k*a*b) * (X ^ 2 * rescale q f) + C y * (X ^ 1 * f) by
        simp only [raw, binom, map_add, map_mul, pow_one]
        ring]
  simp only [map_add, coeff_C_mul, coeff_rescale, hx 1 (by decide), hx 2 (by decide),
    hy, mul_zero, add_zero, freeEnergy]
  ring

def residual (L : K⟦X⟧ → K⟦X⟧) (E : K) (f : K⟦X⟧) : K⟦X⟧ := L f - C E * f

theorem raw_residual_mul_gauge (q k c a b y E : K) (f : K⟦X⟧) (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    residual (raw q k c a b y) E (gauge q b * f) =
      gauge q b * residual (single q k c a b y) E f := by
  unfold residual
  rw [raw_mul_gauge q k c a b y f hq0 hq]
  ring

def tune (D W : ℕ → K) (E : K) : ℕ → K
  | 0 => 1
  | n + 1 => (W n * tune D W E n) / (E - D (n + 1))

theorem tune_product (D W : ℕ → K) (E : K) (n : ℕ) :
    tune D W E n =
      (∏ j ∈ Finset.range n, W j) / (∏ j ∈ Finset.range n, (E - D (j + 1))) := by
  induction n with
  | zero => simp [tune]
  | succ n ih =>
      rw [tune, ih, Finset.prod_range_succ, Finset.prod_range_succ]
      rw [mul_div_assoc, div_div]
      ring

theorem entry_residual_agrees (q k c a b y E : K) (f g : K⟦X⟧) (h : ℕ)
    (h0 : coeff 0 f = coeff 0 g)
    (hE : freeEnergy q k c h = E)
    (hd : ∀ n, 0 < n → n < h → E - freeEnergy q k c n ≠ 0)
    (hf : ∀ j < h, coeff j (residual (raw q k c a b y) E f) = 0)
    (hg : ∀ j < h, coeff j (residual (raw q k c a b y) E g) = 0) :
    coeff h (residual (raw q k c a b y) E f) =
      coeff h (residual (raw q k c a b y) E g) := by
  let d := f - g
  have hlin : residual (raw q k c a b y) E d =
      residual (raw q k c a b y) E f - residual (raw q k c a b y) E g := by
    simp only [d, residual, raw, map_sub]
    ring
  have hdz (j : ℕ) (hj : j < h) : coeff j d = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
        by_cases h' : j = 0
        · subst j
          simpa only [d, map_sub, sub_eq_zero] using h0
        · have h := coeff_raw_of_lower_zero q k c a b y d j
              (fun i hi => ih i hi (lt_trans hi hj))
          have hr : coeff j (residual (raw q k c a b y) E d) = 0 := by
            simp [hlin, hf j hj, hg j hj]
          simp only [residual, map_sub, coeff_C_mul, h, ← sub_mul] at hr
          exact (mul_eq_zero.mp hr).resolve_left
            (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (hd j (Nat.pos_of_ne_zero h') hj))))
  have hlast := coeff_raw_of_lower_zero q k c a b y d h hdz
  have hr : coeff h (residual (raw q k c a b y) E d) = 0 := by
    simp only [residual, map_sub, coeff_C_mul, hlast, hE, sub_self]
  simpa only [hlin, map_sub, sub_eq_zero] using hr

/-- The signed exit coefficient of the full single/double forward expansion.
No positivity or ordering condition is imposed on the two bond roots. -/
theorem signed_reflection_product (q k c a b y E : K) (f : K⟦X⟧)
    (h : ℕ) (hh : 0 < h) (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hentry : freeEnergy q k c 0 = E) (hexit : freeEnergy q k c h = E)
    (hd : ∀ n, 0 < n → n < h → E - freeEnergy q k c n ≠ 0)
    (hf0 : coeff 0 f = 1)
    (hf : ∀ j < h, coeff j (residual (raw q k c a b y) E f) = 0) :
    coeff h (residual (raw q k c a b y) E f) =
      (∏ j ∈ Finset.range h, transmittedBond q k c a b y j) /
        (∏ j ∈ Finset.range (h - 1), (E - freeEnergy q k c (j+1))) := by
  let D := freeEnergy q k c
  let W := transmittedBond q k c a b y
  let T : K⟦X⟧ := PowerSeries.mk (tune D W E)
  have hT0 : coeff 0 T = 1 := by simp [T, tune]
  let r := residual (single q k c a b y) E T
  have hr (j : ℕ) (hj : j < h) : coeff j r = 0 := by
    cases j with
    | zero => simp only [r, residual, map_sub, coeff_single_zero, hentry, coeff_C_mul, sub_self]
    | succ j =>
        simp only [r, residual, map_sub, coeff_C_mul, coeff_single_succ, T, coeff_mk]
        have hn : E - D (j+1) ≠ 0 := hd _ (Nat.succ_pos _) hj
        change D (j+1) * (W j * tune D W E j / (E - D (j+1))) +
            W j * tune D W E j - E * (W j * tune D W E j / (E - D (j+1))) = 0
        field_simp
        ring
  have hg (j : ℕ) (hj : j < h) :
      coeff j (residual (raw q k c a b y) E (gauge q b * T)) = 0 := by
    rw [raw_residual_mul_gauge q k c a b y E T hq0 hq,
      coeff_mul_eq_of_lower_zero _ _ _ (gauge_coeff_zero q b)
        (fun i hi => hr i (lt_trans hi hj))]
    exact hr j hj
  have h0 : coeff 0 f = coeff 0 (gauge q b * T) := by
    rw [hf0, coeff_mul_eq_of_lower_zero _ _ _ (gauge_coeff_zero q b)
      (fun i hi => (Nat.not_lt_zero i hi).elim), hT0]
  rw [entry_residual_agrees q k c a b y E f (gauge q b * T) h h0 hexit hd hf hg,
    raw_residual_mul_gauge q k c a b y E T hq0 hq,
    coeff_mul_eq_of_lower_zero _ _ _ (gauge_coeff_zero q b) hr]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  change coeff (j+1) (residual (single q k c a b y) E T) = _
  simp only [residual, map_sub, coeff_C_mul, coeff_single_succ, hexit, T, coeff_mk,
    add_sub_cancel_left]
  rw [tune_product, Finset.prod_range_succ, mul_div_assoc]
  simp only [W, D, Nat.succ_sub_one]
  ring

#print axioms signed_reflection_product

end ExtendedHarper.Reflection
