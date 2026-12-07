import ExtendedHarper.JMRegularProjectors
import ExtendedHarper.AnalyticDetSquareRoot

/-! Uniform bounded-strip control for the exact trace-free exponential
variations in the regular analytic SL(2,ℂ) argument. -/

noncomputable section
namespace ExtendedHarper
open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator

/-- Right exponential variation, preserving determinant one without a
parameter-dependent square-root choice. -/
def jmStripExpPerturbation (A W : ℂ → TransferMatrix) (t z : ℂ) : TransferMatrix :=
  A z * NormedSpace.exp (t • W z)

theorem jmStripExpPerturbation_analytic {S : Set ℂ} {A W : ℂ → TransferMatrix}
    (hA : AnalyticOnNhd ℂ A S) (hW : AnalyticOnNhd ℂ W S) (t : ℂ) :
    AnalyticOnNhd ℂ (jmStripExpPerturbation A W t) S := by
  intro z hz
  exact (hA z hz).mul ((NormedSpace.exp_analytic (𝕂 := ℂ) (t • W z)).comp (f := fun x => t • W x)
    ((hW z hz).const_smul (c := t)))

theorem jmStripExpPerturbation_periodic {S : Set ℂ} {p : ℂ} {A W : ℂ → TransferMatrix}
    (hA : ∀ z ∈ S, A (z+p) = A z) (hW : ∀ z ∈ S, W (z+p) = W z) (t : ℂ) :
    ∀ z ∈ S, jmStripExpPerturbation A W t (z+p) =
      jmStripExpPerturbation A W t z := by
  intro z hz
  simp only [jmStripExpPerturbation, hA z hz, hW z hz]

theorem jmStripExpPerturbation_det {S : Set ℂ} {A W : ℂ → TransferMatrix}
    (hA : ∀ z ∈ S, (A z).det = 1) (hW : ∀ z ∈ S, (W z).trace = 0) (t : ℂ) :
    ∀ z ∈ S, (jmStripExpPerturbation A W t z).det = 1 := by
  intro z hz
  rw [jmStripExpPerturbation, Matrix.det_mul, hA z hz,
    jm_det_exp_trace_zero _ (hW z hz), mul_one]

/-- A uniform local bound for the exponential on the whole matrix space.
The radius is independent of the direction of the perturbation. -/
theorem jm_exp_sub_one_norm_le_locally :
    ∃ ρ > (0 : ℝ), ∀ X : TransferMatrix, ‖X‖ < ρ →
      ‖NormedSpace.exp X - 1‖ ≤ 2 * ‖X‖ := by
  have h := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := TransferMatrix)).isLittleO
  have h₁ := h.bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨ρ,hρ,hbound⟩ := Metric.eventually_nhds_iff.mp h₁
  refine ⟨ρ,hρ,fun X hX => ?_⟩
  have he := hbound (show dist X (0 : TransferMatrix) < ρ by simpa using hX)
  simp only [NormedSpace.exp_zero, sub_zero, one_apply_eq_self, one_mul] at he
  calc
    ‖NormedSpace.exp X - 1‖ ≤ ‖NormedSpace.exp X - 1 - X‖ + ‖X‖ := by
      simpa only [sub_add_cancel] using norm_add_le (NormedSpace.exp X - 1 - X) X
    _ ≤ 2 * ‖X‖ := by linarith

/-- The linear strip-sup bound and an absolute bound. The same parameter
radius works for every pair of maps with the given pointwise bounds,
including on an open or unbounded horizontal strip. -/
theorem jmStripExpPerturbation_uniform_local (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ δ > (0 : ℝ), ∀ {S : Set ℂ} {A W : ℂ → TransferMatrix},
      (∀ z ∈ S, ‖A z‖ ≤ M) → (∀ z ∈ S, ‖W z‖ ≤ B) →
      ∀ t : ℂ, ‖t‖ < δ → ∀ z ∈ S,
        ‖jmStripExpPerturbation A W t z - A z‖ ≤ (2*M*B)*‖t‖ ∧
        ‖jmStripExpPerturbation A W t z‖ ≤ M + (2*M*B)*‖t‖ := by
  obtain ⟨ρ,hρ,hExp⟩ := jm_exp_sub_one_norm_le_locally
  refine ⟨ρ/(B+1), div_pos hρ (by linarith), fun {S A W} hA hW t ht z hz => ?_⟩
  have hX : ‖t • W z‖ < ρ := by
    rw [norm_smul]
    have hh := (lt_div_iff₀ (show 0 < B+1 by linarith)).mp ht
    calc
      ‖t‖*‖W z‖ ≤ ‖t‖*B := mul_le_mul_of_nonneg_left (hW z hz) (norm_nonneg _)
      _ ≤ ‖t‖*(B+1) := by linarith [norm_nonneg t]
      _ < ρ := hh
  have hdiff : ‖jmStripExpPerturbation A W t z - A z‖ ≤ (2*M*B)*‖t‖ := by
    rw [jmStripExpPerturbation, show A z * NormedSpace.exp (t • W z) - A z =
      A z * (NormedSpace.exp (t • W z) - 1) by rw [mul_sub, mul_one]]
    have hh := hExp _ hX
    rw [norm_smul] at hh
    calc
      _ ≤ ‖A z‖ * ‖NormedSpace.exp (t • W z) - 1‖ := norm_mul_le _ _
      _ ≤ M * (2*(‖t‖*‖W z‖)) := mul_le_mul (hA z hz) hh (norm_nonneg _) hM
      _ ≤ (2*M*B)*‖t‖ := by
        have hf := mul_le_mul_of_nonneg_left (hW z hz) (show 0 ≤ M*(2*‖t‖) by positivity)
        linarith only [hf]
  refine ⟨hdiff,?_⟩
  calc
    _ ≤ ‖jmStripExpPerturbation A W t z - A z‖ + ‖A z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (jmStripExpPerturbation A W t z - A z) (A z)
    _ ≤ _ := by linarith [hA z hz]

/-- Exact analytic SL(2) perturbations with arbitrary uniform closeness
and a fixed absolute norm bound throughout the strip. -/
theorem jmStripExpPerturbation_uniform
    (l r M B ε : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {A W : ℂ → TransferMatrix},
      AnalyticOnNhd ℂ A (analyticDetStrip l r) →
      AnalyticOnNhd ℂ W (analyticDetStrip l r) →
      (∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) →
      (∀ z ∈ analyticDetStrip l r, W (z+(PhasePeriod : ℂ)) = W z) →
      (∀ z ∈ analyticDetStrip l r, (A z).det = 1) →
      (∀ z ∈ analyticDetStrip l r, (W z).trace = 0) →
      (∀ z ∈ analyticDetStrip l r, ‖A z‖ ≤ M) →
      (∀ z ∈ analyticDetStrip l r, ‖W z‖ ≤ B) →
      ∀ t : ℂ, ‖t‖ < δ →
      AnalyticOnNhd ℂ (jmStripExpPerturbation A W t) (analyticDetStrip l r) ∧
      (∀ z ∈ analyticDetStrip l r, jmStripExpPerturbation A W t (z+(PhasePeriod : ℂ)) =
        jmStripExpPerturbation A W t z) ∧
      (∀ z ∈ analyticDetStrip l r, (jmStripExpPerturbation A W t z).det = 1) ∧
      (∀ z ∈ analyticDetStrip l r, ‖jmStripExpPerturbation A W t z - A z‖ < ε) ∧
      (∀ z ∈ analyticDetStrip l r, ‖jmStripExpPerturbation A W t z‖ ≤ M+ε) := by
  obtain ⟨ρ,hρ,hh⟩ := jmStripExpPerturbation_uniform_local M B hM hB
  have hden : 0 < 2*M*B+1 := by positivity
  refine ⟨min ρ (ε/(2*M*B+1)), lt_min hρ (div_pos hε hden),
    fun {A W} hA hW hAp hWp hAd hWt hAb hWb t ht => ?_⟩
  have he : (2*M*B)*‖t‖ < ε := by
    have he' := (lt_div_iff₀ hden).mp (ht.trans_le (min_le_right _ _))
    linarith [norm_nonneg t]
  have hb := hh hAb hWb t (ht.trans_le (min_le_left _ _))
  exact ⟨jmStripExpPerturbation_analytic hA hW t,
    jmStripExpPerturbation_periodic hAp hWp t,
    jmStripExpPerturbation_det hAd hWt t,
    fun z hz => (hb z hz).1.trans_lt he,
    fun z hz => (hb z hz).2.trans (add_le_add_right he.le M)⟩

end ExtendedHarper
