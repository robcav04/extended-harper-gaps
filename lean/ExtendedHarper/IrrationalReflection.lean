import ExtendedHarper.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
open PowerSeries
open scoped PowerSeries

namespace ExtendedHarper.Reflection

def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem phase_ne_zero (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_pow (t : ℝ) (n : ℕ) : phase t ^ n = phase (n * t) := by
  rw [phase, ← Complex.exp_nat_mul]
  simp [phase, mul_assoc]

theorem phase_int_twopi (r : ℤ) : phase (r * (2 * Real.pi)) = 1 := by
  rw [phase, Complex.exp_eq_one_iff]
  refine ⟨r, ?_⟩
  push_cast
  ring

theorem phase_pow_ne_one_of_irrational (α : ℝ) (hα : Irrational α)
    (n : ℕ) (hn : 0 < n) : phase (2 * Real.pi * α) ^ n ≠ 1 := by
  intro he
  rw [phase_pow, phase] at he
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
  have hi := congrArg Complex.im hm
  simp [Complex.mul_im, Complex.mul_re] at hi
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (irrational_iff_ne_rational α).mp hα m (n : ℤ) hz
  push_cast
  apply (eq_div_iff hnR).2
  apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
  linear_combination hi

variable {K : Type*} [Field K]

/-- In physical normalization η is exp(iw), q=η² and k is exp(ik₀).
This is the one-step factor on link j in the printed signed product. -/
def physicalFactor (q k η u v y : K) (j : ℕ) : K :=
  let z := η * (k * q ^ j)
  y + u*z + v/z

theorem transmittedBond_physical (q k c η u v y : K) (j : ℕ)
    (hc : c ≠ 0) (hη : η ≠ 0) (hq : q = η^2) (hk : k ≠ 0) :
    transmittedBond q k c (u*η/c) (v*η/c) y j =
      physicalFactor q k η u v y j := by
  subst q
  unfold transmittedBond physicalFactor
  rw [inv_pow]
  field_simp
  ring

theorem energy_factor (q k c : K) (j : ℕ) (hq : q ≠ 0) (hk : k ≠ 0) (hc : c ≠ 0) :
    (q^j - 1)*(k^2*q^j - 1) =
      (freeEnergy q k c j - freeEnergy q k c 0)*(k*q^j)/c := by
  unfold freeEnergy
  rw [pow_zero, pow_zero, inv_pow]
  field_simp
  ring

theorem resonant_exit (q k c : K) (h : ℕ) (hq : q ≠ 0) (hk : k ≠ 0) (hc : c ≠ 0)
    (hr : k^2*q^h = 1) : freeEnergy q k c h = freeEnergy q k c 0 := by
  have hz := energy_factor q k c h hq hk hc
  rw [hr, sub_self, mul_zero, eq_comm] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hc)).resolve_right
    (mul_ne_zero hk (pow_ne_zero _ hq)))

theorem detuning_ne_zero (q k c : K) (h j : ℕ)
    (hq : q ≠ 0) (hk : k ≠ 0) (hc : c ≠ 0) (hr : k^2*q^h = 1)
    (hroot : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hj : 0 < j) (hjl : j < h) :
    freeEnergy q k c 0 - freeEnergy q k c j ≠ 0 := by
  intro he
  have hz := energy_factor q k c j hq hk hc
  rw [sub_eq_zero.mp he, sub_self, zero_mul, zero_div] at hz
  have ha := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hroot j hj))
  have hk2 : k^2 ≠ 0 := pow_ne_zero _ hk
  have heq : q^h = q^j :=
    mul_left_cancel₀ hk2 (hr.trans (sub_eq_zero.mp ha).symm)
  have hx : q^j * q^(h-j) = q^j * 1 := by
    rw [← pow_add, Nat.add_sub_of_le hjl.le, mul_one, heq]
  exact hroot (h-j) (Nat.sub_pos_of_lt hjl) (mul_left_cancel₀ (pow_ne_zero _ hq) hx)

theorem resonant_phase (w : ℝ) (R : ℤ) (h : ℕ) :
    phase (R * Real.pi - h * w)^2 * phase (2*w)^h = 1 := by
  rw [phase_pow, phase_pow, ← phase_add]
  convert phase_int_twopi R using 2
  ring

/-- The full signed product in the paper's irrational-field variables.
Only the entrance and intermediate forward equations are premises on f;
its arbitrary coefficient at the resonant exit cannot affect the result. -/
theorem signed_product_irrational (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (c u v y : ℂ) (hc : c ≠ 0)
    (f : ℂ⟦X⟧) :
    let w := Real.pi * α
    let q := phase (2*w)
    let k := phase (R*Real.pi - h*w)
    let η := phase w
    let E := freeEnergy q k c 0
    let r := residual (raw q k c (u*η/c) (v*η/c) y) E f
    coeff 0 f = 1 → (∀ j < h, coeff j r = 0) →
      coeff h r =
        (∏ j ∈ Finset.range h, physicalFactor q k η u v y j) /
        (∏ j ∈ Finset.range (h-1), (E - freeEnergy q k c (j+1))) := by
  dsimp only
  set w := Real.pi * α
  set q := phase (2*w)
  set k := phase (R*Real.pi - h*w)
  set η := phase w
  have hq : q ≠ 0 := phase_ne_zero _
  have hk : k ≠ 0 := phase_ne_zero _
  have hη : η ≠ 0 := phase_ne_zero _
  have hr : k^2*q^h = 1 := resonant_phase w R h
  have hηq : q = η^2 := by
    change phase (2*w) = phase w ^ 2
    rw [phase_pow]
    norm_num
  have hroot (n : ℕ) (hn : 0 < n) : q^n ≠ 1 := by
    change phase (2*(Real.pi*α)) ^ n ≠ 1
    rw [← mul_assoc]
    exact phase_pow_ne_one_of_irrational α hα n hn
  intro hf0 hf
  rw [signed_reflection_product _ _ _ _ _ _ _ f h hh hq hroot rfl
    (resonant_exit q k c h hq hk hc hr)
    (fun n hn hnl => detuning_ne_zero q k c h n hq hk hc hr hroot hn hnl) hf0 hf]
  simp only [transmittedBond_physical q k c η u v y _ hc hη hηq hk]

#print axioms signed_product_irrational


/-- The literal single/double-hop word, before naming the bond roots. -/
def paperForward (q k c η x y d : ℂ) (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  (C (c*k) + C (x*η*k)*X + C (d*η^2*k)*X^2) * rescale q f +
    C (c*k⁻¹) * rescale q⁻¹ f + C y * X * f

theorem raw_eq_paperForward (q k c η u v y d : ℂ) (f : ℂ⟦X⟧)
    (hc : c ≠ 0) (hd : u*v = c*d) :
    raw q k c (u*η/c) (v*η/c) y f = paperForward q k c η (u+v) y d f := by
  have hfirst : (c*k) * (u*η/c + v*η/c) = (u+v)*η*k := by
    field_simp
  have hsecond : (c*k) * (u*η/c) * (v*η/c) = d*η^2*k := by
    calc
      _ = (u*v)*(η^2*k/c) := by field_simp
      _ = _ := by rw [hd]; field_simp
  calc
    _ = (C (c*k) + C ((c*k) * (u*η/c + v*η/c))*X +
        C ((c*k) * (u*η/c) * (v*η/c))*X^2) * rescale q f +
        C (c*k⁻¹) * rescale q⁻¹ f + C y * X * f := by
      simp only [raw, binom, map_add, map_mul]
      ring
    _ = _ := by rw [hfirst, hsecond]; rfl

theorem phase_inv (θ : ℝ) : (phase θ)⁻¹ = phase (-θ) := by
  simp [phase, ← Complex.exp_neg, neg_mul]

theorem phase_add_inverse (θ : ℝ) : phase θ + (phase θ)⁻¹ = 2*(Real.cos θ : ℂ) := by
  rw [phase_inv, phase, phase, Complex.ofReal_neg,
    ← Complex.two_cos, Complex.ofReal_cos]

theorem phase_sub_inverse (θ : ℝ) :
    phase θ - (phase θ)⁻¹ = (2*(Real.sin θ : ℂ))*Complex.I := by
  rw [phase_inv, phase, phase, Complex.ofReal_neg, Complex.exp_mul_I,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  ring

def markFactor (u v y : ℂ) (θ : ℝ) : ℂ :=
  y + u*phase θ + v / phase θ

/-- An opposite-angle pair contributes exactly the paper's real mark,
expressed in the restoring coordinates x=u+v and cd=u*v. -/
theorem paired_mark (u v y : ℂ) (θ : ℝ) :
    markFactor u v y θ * markFactor u v y (-θ) =
      (u+v)^2 + y^2 + 2*(u+v)*y*(Real.cos θ : ℂ) -
        4*u*v*(Real.sin θ : ℂ)^2 := by
  have hz := phase_ne_zero θ
  have hs : (phase θ - (phase θ)⁻¹)^2 = -4*(Real.sin θ : ℂ)^2 := by
    rw [phase_sub_inverse, mul_pow, Complex.I_sq]
    ring
  calc
    _ = (u+v)^2 + y^2 + (u+v)*y*(phase θ + (phase θ)⁻¹) +
        u*v*(phase θ - (phase θ)⁻¹)^2 := by
      rw [markFactor, markFactor, ← phase_inv]
      field_simp
      ring
    _ = _ := by rw [phase_add_inverse, hs]; ring

#print axioms paired_mark

end ExtendedHarper.Reflection
