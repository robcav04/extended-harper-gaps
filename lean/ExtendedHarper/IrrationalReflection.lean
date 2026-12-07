import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Real.Irrational
import ExtendedHarper.Reflection

/-! Unit phases `e^{iθ}`, the forward crossing `L(θ)` (`markFactor`) and the pairing of
opposite midpoint angles in the test polynomial (Lemma 3.1). -/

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

variable {K : Type*} [Field K]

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

end ExtendedHarper.Reflection
