import ExtendedHarper.CocyclePolynomialDegree
import ExtendedHarper.AvalancheScaleStep

/-! Exact polynomial tests for the two sides of a normalized finite-growth bound. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
set_option maxHeartbeats 800000

theorem normalizedLevelTest_nonneg_iff (A : JacobiCocycle) (θ : 𝕋)
    (hn : (A θ).det ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ normalizedLevelTest A r θ ↔ r ≤ ‖avalancheNormalize (A θ)‖ := by
  rw [normalizedLevelTest,sub_nonneg,← mul_pow]
  exact (normalized_norm_level_iff hn hr).1.symm

theorem normalizedLevelTest_nonpos_iff (A : JacobiCocycle) (θ : 𝕋)
    (hn : (A θ).det ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    normalizedLevelTest A r θ ≤ 0 ↔ ‖avalancheNormalize (A θ)‖ ≤ r := by
  rw [normalizedLevelTest,sub_nonpos,← mul_pow]
  exact (normalized_norm_level_iff hn hr).2.symm

end ExtendedHarper
