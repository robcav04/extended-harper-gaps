import ExtendedHarper.UndividedTransfer
import ExtendedHarper.UndividedLyapunov

/-! The complexified transfer on each shifted circle and its finite
phase-averaged growth limit throughout the thin strip. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem shiftedCocycle_growth_limit (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) (ha : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => jacobiCocycleLogMean A ω n / n) atTop (𝓝 L) := by
  have hs := jacobiCocycleLogMean_subadditive A ω
    (jacobiCocycleProduct_log_norm_integrable A ω hc ha hi)
    (fun n => (jacobiCocycleProduct_det_ae_ne_zero A ω ha n).mono
      (fun φ h he => h (by rw [he, Matrix.det_zero])))
  exact ⟨hs.lim, hs.tendsto_lim (jacobiCocycleLogMean_div_bddBelow A ω hc ha hi)⟩

end ExtendedHarper
