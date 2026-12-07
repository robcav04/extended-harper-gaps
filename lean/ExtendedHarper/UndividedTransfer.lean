import Mathlib.Analysis.Analytic.Constructions
import ExtendedHarper.RationalEastBounds

/-! The analytic undivided transfer (the transfer multiplied by the bond), including the
continuous squared bond at a cut and the weighted-amplitude recurrence. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix

def complexBond (C D x s α : ℝ) (t : ℂ) : ℂ :=
  (s*x : ℝ) + C*Complex.exp (-(t+(Real.pi*α : ℝ))*Complex.I) +
    (s^2*D : ℝ)*Complex.exp ((t+(Real.pi*α : ℝ))*Complex.I)

theorem complexBond_eq_circuit (C D x s α t : ℝ) :
    complexBond C D x s α (t : ℂ) = eastCircuitBond C D x s (t+Real.pi*α) := by
  unfold complexBond eastCircuitBond Reflection.phase
  simp [Complex.ofReal_add,Complex.ofReal_neg]

end ExtendedHarper
