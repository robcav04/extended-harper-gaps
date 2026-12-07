import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.NumberTheory.Real.Irrational
import ExtendedHarper.Operator

/-! The statement of Theorem 1.1. The integrated density of states is defined through
continuous decreasing cutoffs at the origin; `SiteMeasure` identifies it with the
distribution function of the site spectral probability. -/

noncomputable section

namespace ExtendedHarper

/-- Fix the predicate and operator type explicitly: instance search otherwise
gets stuck at the two definitional presentations of the operator star. -/
instance planeRealCFC : ContinuousFunctionalCalculus ℝ PlaneOperator IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := PlaneOperator)

def realSpectrum (H : PlaneOperator) : Set ℝ := {E | (E : ℂ) ∈ spectrum ℂ H}

/-- A continuous upper approximation to the indicator of (-∞, E]. -/
def countCutoff (E : ℝ) (n : ℕ) (e : ℝ) : ℝ :=
  max 0 (min 1 (1 - (n + 1 : ℝ) * (e - E)))

def integratedCount (H : PlaneOperator) (E : ℝ) : ℝ :=
  ⨅ n : ℕ, (inner ℂ origin (cfc (countCutoff E n) H origin)).re

def leftEdge (H : PlaneOperator) (N : ℝ) : ℝ :=
  sInf {E | N ≤ integratedCount H E}

def rightEdge (H : PlaneOperator) (N : ℝ) : ℝ :=
  sInf {E | N < integratedCount H E}

def magnitude (t : Hoppings) : ℝ :=
  max |t.east| (max |t.north| |t.southeast + t.northeast|)

def mark (t : Hoppings) (θ : ℝ) : ℝ :=
  t.east^2 + t.north^2 + (t.southeast + t.northeast)^2 - (magnitude t)^2 +
    2 * (t.east * t.north * (t.southeast + t.northeast) / magnitude t) * Real.cos θ -
    4 * t.southeast * t.northeast * (Real.sin θ)^2

def filling (α : ℝ) (label : ℤ × ℤ) : ℝ :=
  label.1 + label.2 * α

def markAngle (α : ℝ) (label : ℤ × ℤ) (j : ℕ) : ℝ :=
  (1 - (label.1 : ℝ)) * Real.pi +
    (2 * (j : ℝ) + 1 - (label.2.natAbs : ℝ)) * (Real.pi * α)

/-- An internal open component with its two spectral endpoints. -/
def BoundedGap (H : PlaneOperator) (l r : ℝ) : Prop :=
  l < r ∧ l ∈ realSpectrum H ∧ r ∈ realSpectrum H ∧
    ∀ E, l < E → E < r → E ∉ realSpectrum H

/-- Theorem 1.1, with the test polynomial in closed form (`mark`): opening and closing
at each label, and exhaustion of the bounded gaps by the labels. -/
def GapLaw : Prop :=
  ∀ (α : ℝ), Irrational α → ∀ (t : Hoppings),
    let H := hamiltonian α t
    (∀ (label : ℤ × ℤ), 0 < filling α label → filling α label < 1 →
      (leftEdge H (filling α label) < rightEdge H (filling α label) ↔
        ∀ j < label.2.natAbs, mark t (markAngle α label j) ≠ 0)) ∧
    (∀ l r, BoundedGap H l r →
      ∃! label : ℤ × ℤ, 0 < filling α label ∧ filling α label < 1 ∧
        l = leftEdge H (filling α label) ∧ r = rightEdge H (filling α label))

end ExtendedHarper
