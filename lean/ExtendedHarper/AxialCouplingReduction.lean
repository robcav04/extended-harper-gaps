import ExtendedHarper.JMPhysicalAcceleration
import ExtendedHarper.AxialSignReduction
import ExtendedHarper.JMRegions
import ExtendedHarper.DividedTransfer

/-! Theorem 4.1, Step 3, case i: a surviving axial hop oriented north. Jensen's formula
for the mean logarithmic bond and the root-modulus bound (2.4) also hold at the endpoint
`s = 1` of the restoring path, wherever the normalised bond is nonzero. -/

noncomputable section
namespace ExtendedHarper

open MeasureTheory Set
open scoped Matrix ComplexConjugate
local notation "T" => PhasePeriod

theorem jmAxialRadius_le {C D y s b : ℝ}
    (hb : 0 < b) (hby : b = s*|y|) (hC : 0 < C) (hD : |D| ≤ C)
    (hy : |y| ≤ C+D) (hs : s ∈ Icc 0 1) :
    ‖((1+jmDiscriminantRoot (s^2*D/b) (C/b))/2 : ℂ)‖ ≤ C/b := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  let d := jmDiscriminantRoot (s^2*D/b) (C/b)
  let u : ℂ := (1+d)/2
  obtain ⟨p,q,hS,hP⟩ := restoring_root_exists C D |y|
  have hsum : (s : ℂ)*p+(s : ℂ)*q = (b : ℂ) := by
    rw [← mul_add, hS, hby]; push_cast; ring
  have hprod : ((s : ℂ)*p)*((s : ℂ)*q) = ((s^2*D*C : ℝ) : ℂ) := by
    rw [show ((s : ℂ)*p)*((s : ℂ)*q) = (s : ℂ)^2*(p*q) by ring, hP]
    push_cast
    ring
  have hd : d^2 = 1 - 4*((s^2*D/b : ℝ) : ℂ)*((C/b : ℝ) : ℂ) :=
    jmDiscriminantRoot_sq _ _
  push_cast at hd
  have hz : (u*(b : ℂ)-(s : ℂ)*p)*(u*(b : ℂ)-(s : ℂ)*q) = 0 := by
    calc
      _ = (u*(b : ℂ))^2 - (u*(b : ℂ))*((s : ℂ)*p+(s : ℂ)*q) +
          (((s : ℂ)*p)*((s : ℂ)*q)) := by ring
      _ = 0 := by
        rw [hsum, hprod]
        dsimp only [u]
        push_cast
        have hd' := hd
        field_simp at hd'
        linear_combination hd'/4
  have hm := axial_rescaled_roots_norm_le hC hD (by simpa using hy : |(|y|)| ≤ C+D) hs hS hP
  have hu : ‖u*(b : ℂ)‖ ≤ s*C := by
    rcases mul_eq_zero.mp hz with h|h
    · rw [sub_eq_zero.mp h]; exact (le_max_left _ _).trans hm
    · rw [sub_eq_zero.mp h]; exact (le_max_right _ _).trans hm
  change ‖u‖ ≤ C/b
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at hu
  exact (le_div_iff₀ hb).mpr (hu.trans (mul_le_of_le_one_left hC.le hs.2))

/-- The absolute axial hoppings from the sign gauge lie in closed III. -/
theorem jmAxial_actual_regionIII {C D x y s : ℝ} (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Icc 0 1)
    (hn : s*y ≠ 0) :
    (⟨s^2*D/|s*y|, s*|x|/|s*y|, C/|s*y|⟩ : EHCouplings).regionIII := by
  have h := restoration_regionIII hC hD hx hy hs (abs_pos.mpr hn)
  simpa only [axialCouplings, abs_mul s x, abs_of_nonneg hs.1] using h

end ExtendedHarper
