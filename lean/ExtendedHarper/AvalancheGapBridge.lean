import ExtendedHarper.AvalancheGapArithmetic
import ExtendedHarper.NearRationalPhases
import ExtendedHarper.CocyclePolynomialDegree
import ExtendedHarper.ShiftedJacobiGrowth
import ExtendedHarper.NormalizedGrowthLevelSet
import ExtendedHarper.AvalancheLongScaleStep
import ExtendedHarper.ShiftedAvalancheStep
import ExtendedHarper.AvalancheScaleInduction

/-! The intermediate near-rational bridge and its two endpoints
in the huge denominator gap case. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter
open Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1150000

theorem avalanche_bridge_of_pair {L : ℕ → ℝ} {N T : ℕ} {e : ℝ}
    (h : |L T+L N-2*L (N+N)| ≤ e ∧ |L (T+T)+L N-2*L (N+N)| ≤ e) :
    AvalancheScaleBridge L N T e := by
  unfold AvalancheScaleBridge avalancheScaleCenter
  constructor
  · convert h.1 using 2 <;> ring
  · convert h.2 using 2 <;> ring

/-- Case I: a single fixed-approximant window reaches the next denominator
when its size is at most exponential in the previous denominator. -/
theorem finiteGrowth_moderateGap_bridge {K κ c d : ℝ} (hK : 2 ≤ K)
    (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1) (hd : 0 < d) (hd₁ : d ≤ 1) (hck : 8*d ≤ c*κ)
    (G M : ℕ) (hG : 0 < G) :
    ∃ W > 0, ∀ᶠ q : ℕ in atTop,
      ∀ (A : JacobiCocycle) (ω : 𝕋), Continuous A →
      (∀ φ, ‖(A φ).det‖ = 1) → (∀ φ, ‖A φ‖ ≤ K) →
      ∀ {q' N : ℕ}, q ≤ N → (N : ℝ) ≤ (M : ℝ)*(q : ℝ) →
      Real.exp (q : ℝ) < (q' : ℝ) → (q' : ℝ) ≤ Real.exp (10*(q : ℝ)) →
      100*κ ≤ finiteGrowth A ω N →
      (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N) →
      110*κ ≤ avalancheScaleCenter (finiteGrowth A ω) N →
      (∀ n ≥ N, (μ₀).real (badGrowth A ω n κ) ≤ Real.exp (-c*κ*(q : ℝ))) →
      AvalancheScaleBridge (finiteGrowth A ω) N (G*q') (W*Real.exp (-d*(q : ℝ)/2)) := by
  obtain ⟨W,hW,hw⟩ := finiteGrowth_exponential_short_window hK hκ hc hc₁ hd hck (B := 12)
  let L := Real.log (8*K)+5*Real.log K
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
  refine ⟨W+2*L,by linarith,?_⟩
  filter_upwards [hw,avalanche_moderate_gap_scale G M hG] with q hqWin hqAr
  intro A ω hA hdet hAn q' N hqN hN hgap hgap' hp hf hh hbad
  obtain ⟨hT,hT',hsize⟩ := hqAr hqN hN hgap hgap'
  have hg := avalanche_bridge_of_pair (hqWin A ω hA hdet hAn hqN hT hT' hp hf hh hbad)
  have he : Real.exp (-(q : ℝ)/2) ≤ Real.exp (-d*(q : ℝ)/2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hd₁ (Nat.cast_nonneg (α := ℝ) q)
    linarith only [h]
  have hR : 2*L*(N : ℝ)/((G*q' : ℕ) : ℝ) ≤ 2*L*Real.exp (-d*(q : ℝ)/2) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hsize.trans he) (by positivity)
  have hF : W*Real.exp (-d*(q : ℝ)/2)+2*L*(N : ℝ)/((G*q' : ℕ) : ℝ) ≤
      (W+2*L)*Real.exp (-d*(q : ℝ)/2) :=
    (add_le_add le_rfl hR).trans_eq (by ring)
  exact ⟨hg.1.trans hF,hg.2.trans hF⟩

end ExtendedHarper
