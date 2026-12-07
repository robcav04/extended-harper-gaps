import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import ExtendedHarper.ForwardResponse
import ExtendedHarper.HarmonicSchur

/-! Normalised even and odd standing-wave trial functions on the southeast chain, used
for the weak gap. -/

noncomputable section

namespace ExtendedHarper

open Filter Topology Asymptotics
open scoped Matrix

def labelledPositiveMomentum (α : ℝ) (n m : ℤ) : ℝ :=
  Real.pi * (1 - ((n : ℝ)+(m : ℝ)*α))

/-- The terminal harmonic carries +k if m is negative, and -k
modulo the integer-site reciprocal period if m is positive. -/
theorem labelled_terminalMomentum_wave (α : ℝ) (n m j : ℤ) :
    let R : ℤ := 1-n
    let h := m.natAbs
    let k := labelledPositiveMomentum α n m
    wave (harmonicMomentum (Real.pi*α) R h h) j =
      wave (if m ≤ 0 then k else -k) j := by
  dsimp only
  let k := labelledPositiveMomentum α n m
  let κ := harmonicMomentum (Real.pi*α) (1-n) m.natAbs m.natAbs
  change wave κ j = wave (if m ≤ 0 then k else -k) j
  by_cases hm : m ≤ 0
  · rw [ite_eq_left hm]
    congr 1
    have ha : (m.natAbs : ℤ) = -m := by omega
    have hr : (m.natAbs : ℝ) = -(m : ℝ) := by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) ha
    unfold κ k harmonicMomentum labelledPositiveMomentum
    simp only [Int.cast_sub,Int.cast_one,Int.cast_natCast,hr]
    ring
  · rw [ite_eq_right hm]
    have ha : (m.natAbs : ℤ) = m := by omega
    have hr : (m.natAbs : ℝ) = (m : ℝ) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) ha
    have hκ : κ = -k + ((1-n : ℤ) : ℝ)*(2*Real.pi) := by
      unfold κ k harmonicMomentum labelledPositiveMomentum
      simp only [Int.cast_sub,Int.cast_one,Int.cast_natCast,hr]
      ring
    rw [wave,wave,hκ,show (-k + ((1-n : ℤ) : ℝ)*(2*Real.pi))*(j : ℝ) =
      (-k)*(j : ℝ)+(((1-n)*j : ℤ) : ℝ)*(2*Real.pi) by push_cast; ring]
    rw [Reflection.phase_add,Reflection.phase_int_twopi,mul_one]

end ExtendedHarper
