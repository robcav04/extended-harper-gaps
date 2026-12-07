import ExtendedHarper.ForwardResponse
import ExtendedHarper.ReflectionPairs

/-! The two routes for `h = 2` and the binomial factorisation of `L(θ)` (§3.1). -/

noncomputable section
namespace ExtendedHarper

private theorem weakExample_phase_int_pi (R : ℤ) :
    Reflection.phase (R * Real.pi) = (-1 : ℂ)^R := by
  unfold Reflection.phase
  push_cast
  rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- The detuning at the sole intermediate harmonic when h=2. -/
theorem weakReflection_two_detuning (w : ℝ) (R : ℤ) (C : ℝ) :
    rowFreeEnergy w R 2 C 0-rowFreeEnergy w R 2 C 1 =
      -4*(-1 : ℝ)^R*C*(Real.sin w)^2 := by
  unfold rowFreeEnergy harmonicMomentum
  norm_num
  rw [show (R:ℝ)*Real.pi + -(2*w) = (R:ℝ)*Real.pi-2*w by ring]
  rw [Real.cos_int_mul_pi_sub, Real.cos_int_mul_pi, Real.cos_two_mul']
  linear_combination 2*C*(-1 : ℝ)^R * (Real.sin_sq_add_cos_sq w)

/-- Putting the two paths over the detuning gives the printed mark. -/
theorem weakReflection_two_common_numerator (w : ℝ) (R : ℤ) (C D x y : ℝ) :
    harmonicSingle w R 2 x y 1 0 * harmonicSingle w R 2 x y 1 1 +
      harmonicDouble w R 2 D 1 0 * harmonicDetuning w R 2 C (rowFreeEnergy w R 2 C 0) 1 =
      (Reflection.restoredMark x y (C*D) (R*Real.pi+w) : ℂ) := by
  have h0 : harmonicMomentum w R 2 0 + w = R * Real.pi + (-w) := by
    unfold harmonicMomentum
    push_cast
    ring
  have h1 : harmonicMomentum w R 2 1 + w = R * Real.pi + w := by
    unfold harmonicMomentum
    push_cast
    ring
  have h2 : harmonicMomentum w R 2 0 + 2*w = R * Real.pi := by
    unfold harmonicMomentum
    push_cast
    ring
  have hpow : ((-1 : ℂ)^R)^2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm R _, zpow_mul]
    norm_num
  have hi := Reflection.phase_inv w
  have hz : Reflection.phase (-w) * Reflection.phase w = 1 := by
    rw [← Reflection.phase_add]
    simp [Reflection.phase]
  have hplus : Reflection.phase (-w) + Reflection.phase w = 2*(Real.cos w : ℂ) := by
    rw [← hi,add_comm]
    exact Reflection.phase_add_inverse w
  norm_num [harmonicSingle,harmonicDouble,harmonicDetuning]
  rw [h0,h1,h2,Reflection.phase_add,Reflection.phase_add,weakExample_phase_int_pi,
    ← Complex.ofReal_sub,weakReflection_two_detuning,Reflection.restoredMark,Real.cos_add,
    Real.sin_add,Real.cos_int_mul_pi,Real.sin_int_mul_pi]
  push_cast
  simp only [zero_mul,sub_zero,zero_add]
  let ε := (-1 : ℂ)^R
  calc
    _ = (y : ℂ)^2 + (x : ℂ)^2 * ε^2 * (Reflection.phase (-w) * Reflection.phase w) +
        (x : ℂ)*y*ε*(Reflection.phase (-w) + Reflection.phase w) -
        4*ε^2*C*D*(Real.sin w : ℂ)^2 := by rw [← Complex.ofReal_sin]; dsimp [ε]; ring
    _ = _ := by rw [hz,hplus]; dsimp [ε]; rw [← Complex.ofReal_cos,← Complex.ofReal_sin]; ring_nf; rw [hpow]; ring

/-- The two printed binomial factors with r₊+r₋=y and r₊r₋=uv. -/
theorem weakReflection_two_binomials (y u v z rp rm : ℂ)
    (hs : rp+rm=y) (hp : rp*rm=u*v)
    (hz : z ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    y+u*z+v/z = (v/z)*(1+u*z/rp)*(1+u*z/rm) := by
  have hrp : rp ≠ 0 := fun h => mul_ne_zero hu hv (by rw [← hp,h,zero_mul])
  have hrm : rm ≠ 0 := fun h => mul_ne_zero hu hv (by rw [← hp,h,mul_zero])
  field_simp
  rw [← hs]
  linear_combination (z * (rp+rm+u*z))*hp

open scoped Function

end ExtendedHarper
