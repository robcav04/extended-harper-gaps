import ExtendedHarper.NearRationalPhases
import ExtendedHarper.CocyclePolynomialDegree
import ExtendedHarper.ShiftedJacobiGrowth
import ExtendedHarper.NormalizedGrowthLevelSet
import ExtendedHarper.AvalancheLongScaleStep
import ExtendedHarper.ShiftedAvalancheStep
import ExtendedHarper.CocycleLyapunov

/-! The terminal continued-fraction case: at exact rational frequency the
phase displacement is zero and one can take the long step to infinity. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1100000

theorem finiteGrowth_detOne_tendsto (A : JacobiCocycle) (ω : 𝕋) (hc : Continuous A)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) :
    Tendsto (finiteGrowth A ω) atTop (𝓝 (cocycleLyapunov A ω)) := by
  have hd (φ : 𝕋) : (A φ).det ≠ 0 := norm_ne_zero_iff.mp (by rw [hdet]; norm_num)
  have hdi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ := by
    simp only [hdet,Real.log_one]
    exact integrable_const _
  obtain ⟨l,hl⟩ := shiftedCocycle_growth_limit A ω hc (Eventually.of_forall hd) hdi
  have he := hl.limUnder_eq
  change cocycleLyapunov A ω = l at he
  rw [he]
  exact hl

end ExtendedHarper
