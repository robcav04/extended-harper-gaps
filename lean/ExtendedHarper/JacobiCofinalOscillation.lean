import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Separation.Connected
import ExtendedHarper.JacobiDirichletLift
import ExtendedHarper.FiniteJacobiMoments
import ExtendedHarper.ProjectiveLiftComparison
import ExtendedHarper.EastwardSuspensionDrift
import ExtendedHarper.JacobiSuspensionPhase
import ExtendedHarper.JacobiFiniteEmpirical
import ExtendedHarper.JacobiSiteMeasure
import ExtendedHarper.FluxSiteContinuity

/-! Choose nonzero terminal lengths at the fixed energy. Isolated zero
nodes do not force a change of the energy in the gap-label argument. -/

noncomputable section
open Filter Set Topology
namespace ExtendedHarper

/-- If a Dirichlet node vanishes, advance one site. -/
def jacobiNonzeroTerminalLength (u : ℕ → ℝ) (N : ℕ) : ℕ :=
  if u N = 0 then N+1 else N

theorem jacobiNonzeroTerminalLength_atTop (u : ℕ → ℝ) :
    Tendsto (jacobiNonzeroTerminalLength u) atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro N
  unfold jacobiNonzeroTerminalLength
  split <;> simp

theorem jacobiNonzeroTerminalLength_nonzero (u : ℕ → ℝ)
    (hu : ∀ N, u N = 0 → u (N+1) ≠ 0) (N : ℕ) :
    u (jacobiNonzeroTerminalLength u N) ≠ 0 := by
  unfold jacobiNonzeroTerminalLength
  split
  · exact hu N (by assumption)
  · assumption

end ExtendedHarper
