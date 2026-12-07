import ExtendedHarper.DiagonalJacobi
import ExtendedHarper.IrrationalReflection

/-! The row-wave expansion of §3.1: plane waves on the southeast chain and their
harmonic shifts. The waves are pointwise functions on `ℤ`, not asserted to lie in `ℓ²`.
-/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate

def harmonicMomentum (w : ℝ) (R : ℤ) (h : ℕ) (ν : ℤ) : ℝ :=
  (R : ℝ)*Real.pi + (2*(ν : ℝ)-(h : ℝ))*w

def wave (κ : ℝ) (j : ℤ) : ℂ := Reflection.phase (κ * (j : ℝ))

end ExtendedHarper
