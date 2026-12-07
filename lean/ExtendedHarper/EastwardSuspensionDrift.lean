import ExtendedHarper.JacobiSuspensionPhase
import ExtendedHarper.CircleSuspensionGluing

/-! Apply the circle Schwartzman calculation to the invariant
eastward Jacobi line in a plane spectral gap. -/

noncomputable section
open Set Filter Topology Metric
namespace ExtendedHarper
set_option maxHeartbeats 1200000

def unitPhase (x : ℝ) : AddCircle PhasePeriod :=
  ((PhasePeriod*x : ℝ) : AddCircle PhasePeriod)

end ExtendedHarper
