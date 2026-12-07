import ExtendedHarper.StandingWaveResolvent
import ExtendedHarper.FreeChainMomentum

/-! The signed midpoint measurement at the small scales of the weak gap. -/

noncomputable section

namespace ExtendedHarper

open Filter Topology Asymptotics

/-- The complex diagonal Green function of the reflected row. -/
def restoringMidpointGreen (α : ℝ) (t : Hoppings) (e : ℝ) : ℂ :=
  inner ℂ rowOrigin (resolvent (diagonalJacobiOperator α t 0) (e : ℂ) rowOrigin)

theorem restoringMidpointGreen_eq_coordinate (α : ℝ) (t : Hoppings) (e : ℝ) :
    restoringMidpointGreen α t e = Ring.inverse (rowEnergyOperator α t e) (lp.single 2 0 1) 0 := by
  unfold restoringMidpointGreen resolvent rowOrigin
  rw [lp.inner_single_left]
  simp [rowEnergyOperator]
  rfl

end ExtendedHarper
