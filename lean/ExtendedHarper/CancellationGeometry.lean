import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import ExtendedHarper.ReflectionPairs

/-! Distinct paired marks give distinct parabolas in the crossing argument of §6.2, and
the graphs of distinct parabolas meet only finitely often. -/

noncomputable section
open Set Filter Topology
namespace ExtendedHarper
set_option maxHeartbeats 1600000

private theorem irrational_int_coeff {α : ℝ} (hα : Irrational α) {p q : ℤ}
    (h : (p : ℝ)*α = q) : p = 0 := by
  by_contra hne
  apply hα
  refine ⟨(q : ℚ)/(p : ℚ),?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  exact (div_eq_iff (Int.cast_ne_zero.mpr hne)).mpr (by linarith only [h, mul_comm α (p : ℝ)])

def pairedCos (α : ℝ) (R : ℤ) (h j : ℕ) : ℝ :=
  Real.cos (Reflection.midpointAngle (Real.pi*α) R h j)

theorem pairedCos_sq_lt_one {α : ℝ} (hα : Irrational α) (R : ℤ) {h j : ℕ} (hj : j < h/2) :
    pairedCos α R h j ^ 2 < 1 := by
  let θ := Reflection.midpointAngle (Real.pi*α) R h j
  have hs : Real.sin θ ≠ 0 := by
    intro hsin
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hsin
    let p : ℤ := 2*(j : ℤ)+1-(h : ℤ)
    have hp : p < 0 := by dsimp [p]; omega
    have he : (p : ℝ)*α = (k-R : ℤ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      dsimp [θ,Reflection.midpointAngle] at hk
      push_cast [p]
      linarith only [hk,show (2*(j : ℝ)+1-(h : ℝ))*α*Real.pi =
        (2*(j : ℝ)+1-(h : ℝ))*(Real.pi*α) by ring]
    exact hp.ne (irrational_int_coeff hα he)
  have hi := Real.sin_sq_add_cos_sq θ
  have hh := sq_pos_of_ne_zero hs
  change Real.cos θ ^ 2 < 1
  linarith only [hi,hh]

open Finset

end ExtendedHarper
