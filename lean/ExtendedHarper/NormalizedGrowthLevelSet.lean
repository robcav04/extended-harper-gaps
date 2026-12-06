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

theorem abs_pointGrowth_le_iff_polynomial_signs (A : JacobiCocycle) (ω : 𝕋)
    (hn : ∀ θ, (A θ).det ≠ 0) {n : ℕ} (hn₀ : 0 < n)
    (θ : 𝕋) {l κ : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ l-κ) :
    |pointGrowth (avalancheNormalize ∘ A) ω n θ-l| ≤ κ ↔
      0 ≤ normalizedLevelTest (jacobiCocycleProduct A ω n) (Real.exp ((n : ℝ)*(l-κ))) θ ∧
      normalizedLevelTest (jacobiCocycleProduct A ω n) (Real.exp ((n : ℝ)*(l+κ))) θ ≤ 0 := by
  let B := jacobiCocycleProduct A ω n
  have hd : (B θ).det ≠ 0 := jacobiCocycleProduct_det_ne_zero A ω hn n θ
  have hex (x : ℝ) (hx : 0 ≤ x) : 1 ≤ Real.exp ((n : ℝ)*x) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hs := normalizedLevelTest_nonneg_iff B θ hd (hex (l-κ) hl)
  have hpos : 0 < ‖avalancheNormalize (B θ)‖ :=
    zero_lt_one.trans_le (matrix_two_normalized_gramTrace hd).1
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hL : l-κ ≤ pointGrowth (avalancheNormalize ∘ A) ω n θ ↔
      0 ≤ normalizedLevelTest B (Real.exp ((n : ℝ)*(l-κ))) θ := by
    rw [hs]
    unfold pointGrowth
    rw [← avalancheNormalize_product A ω n θ,le_div_iff₀ hp,mul_comm (l-κ)]
    exact Real.le_log_iff_exp_le hpos
  have hh : 0 ≤ l+κ := by linarith
  have hU : pointGrowth (avalancheNormalize ∘ A) ω n θ ≤ l+κ ↔
    normalizedLevelTest B (Real.exp ((n : ℝ)*(l+κ))) θ ≤ 0 := by
    rw [normalizedLevelTest_nonpos_iff B θ hd (hex _ hh)]
    unfold pointGrowth
    rw [← avalancheNormalize_product A ω n θ,div_le_iff₀ hp,mul_comm (l+κ)]
    exact Real.log_le_iff_le_exp hpos
  rw [← hL,← hU,abs_le]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

#print axioms abs_pointGrowth_le_iff_polynomial_signs
end ExtendedHarper
