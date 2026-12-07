import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fin.Tuple.Basic
import ExtendedHarper.HarmonicSchur
import ExtendedHarper.ForwardDetuning

/-! The finite forward response satisfies the directed path recurrence along the
harmonics, read from the terminal harmonic. -/

noncomputable section

namespace ExtendedHarper

open scoped Matrix BigOperators

def harmonicDetuning (w : ℝ) (R : ℤ) (h : ℕ) (C E : ℝ) (j : ℤ) : ℂ :=
  (E : ℂ)-(rowFreeEnergy w R h C j : ℂ)

open Filter Topology Asymptotics

end ExtendedHarper
