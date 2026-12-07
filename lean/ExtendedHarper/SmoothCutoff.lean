import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.LocallyConstant.Basic
import ExtendedHarper.FermiProjection
import ExtendedHarper.GapEdges
import ExtendedHarper.TraceDerivative

/-! A smooth decreasing cutoff along a straight segment of Hamiltonians, with the trace
derivative of Proposition 5.1, Step 5; used for the Lipschitz edges of Appendix A.3. -/

noncomputable section

open Set Filter Topology
open scoped ContinuousFunctionalCalculus

namespace ExtendedHarper

local instance cutoffPlaneRealAlgebra : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator

local instance cutoffMagneticClosed (α : ℝ) : IsClosed (magneticAlgebra α : Set PlaneOperator) :=
  (magneticPolynomials α).isClosed_topologicalClosure

local instance cutoffMagneticRealAlgebra (α : ℝ) : NormedAlgebra ℝ (magneticAlgebra α) :=
  NormedAlgebra.restrictScalars ℝ ℂ (magneticAlgebra α)

local instance cutoffMagneticIsometricCFC (α : ℝ) :
    IsometricContinuousFunctionalCalculus ℝ (magneticAlgebra α) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := magneticAlgebra α)

/-- Smooth step with its transition strictly inside the linear cutoff window. -/
def smoothCountCutoff (E d : ℝ) (e : ℝ) : ℝ :=
  1 - Real.smoothTransition ((e - (E + d / 3)) / (d / 3))

end ExtendedHarper
