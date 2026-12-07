import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Convex.Continuous
import ExtendedHarper.ShiftedJacobiGrowth
import ExtendedHarper.HorizontalSubmean
import ExtendedHarper.PeriodicPhysicalBloch
import ExtendedHarper.RationalBlochLog
import ExtendedHarper.PeriodRadiusContinuity
import ExtendedHarper.RationalPotentialUpper
import ExtendedHarper.ConvexShiftDerivativeBridge
import ExtendedHarper.UndividedTransfer

/-! The top Lyapunov exponent `cocycleLyapunov` of a `2 × 2` cocycle along a rotation, and
the Haar mean `cocycleDetLogMean` of the logarithm of its determinant modulus. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1000000

/-- The top Lyapunov exponent of a cocycle along the rotation by `ω`. -/
def cocycleLyapunov (A : JacobiCocycle) (ω : AddCircle PhasePeriod) : ℝ :=
  limUnder atTop (fun n : ℕ => jacobiCocycleLogMean A ω n / n)

/-- The Haar mean of the logarithm of the determinant modulus of a cocycle. -/
def cocycleDetLogMean (A : JacobiCocycle) : ℝ :=
  ∫ φ, Real.log ‖(A φ).det‖ ∂μ₀

end ExtendedHarper
