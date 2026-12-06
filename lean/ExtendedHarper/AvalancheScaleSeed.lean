import ExtendedHarper.AvalancheRationalTerminal
import ExtendedHarper.AvalancheScaleInduction

/-! A bounded dyadic search finds the initial almost-flat scale; finite
scale inequalities are open in the flux and energy parameters. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1000000

theorem dyadic_flat_scale {f : ℕ → ℝ} {l b ρ : ℝ} (hl : 0 < l) (hρ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    ∃ J : ℕ, ∀ N : ℕ, 0 < N → (∀ n > 0, l ≤ f n ∧ f n ≤ b) →
      ∃ j < J, ρ*f (2^j*N) < f ((2^j*N)+(2^j*N)) := by
  have hlim : Tendsto (fun j : ℕ => ρ^j*b) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁).mul_const b
  obtain ⟨J,hJ⟩ := (hlim.eventually (gt_mem_nhds hl)).exists
  refine ⟨J,?_⟩
  intro N hN hb
  by_contra! hnone
  have hu (j : ℕ) (hj : j ≤ J) : f (2^j*N) ≤ ρ^j*b := by
    induction j with
    | zero => simpa using (hb N hN).2
    | succ j ih =>
      have h := hnone j (by omega)
      rw [← two_mul,← mul_assoc,← pow_succ'] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) hρ.le).trans_eq (by rw [pow_succ',mul_assoc]))
  exact (not_lt_of_ge ((hb _ (Nat.mul_pos (by positivity) hN)).1.trans (hu J le_rfl))) hJ

theorem continuous_finiteGrowth_family {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] (A : P → JacobiCocycle) (ω : P → 𝕋)
    (hA : Continuous (Function.uncurry A)) (hω : Continuous ω)
    (hdet : ∀ p θ, (A p θ).det ≠ 0) (n : ℕ) :
    Continuous (fun p => finiteGrowth (A p) (ω p) n) := by
  have hprod : Continuous (fun w : P × 𝕋 => jacobiCocycleProduct (A w.1) (ω w.1) n w.2) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      exact (hA.comp (continuous_fst.prodMk (continuous_snd.add
        ((hω.comp continuous_fst).const_smul n)))).mul ih
  have hp : Continuous (fun w : P × 𝕋 => Real.log ‖jacobiCocycleProduct (A w.1) (ω w.1) n w.2‖) := by
    apply hprod.norm.log
    intro w h
    exact jacobiCocycleProduct_det_ne_zero _ _ (hdet w.1) n w.2 (by rw [norm_eq_zero.mp h,Matrix.det_zero])
  unfold finiteGrowth jacobiCocycleLogMean
  apply Continuous.div_const
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ₀) hp (isCompact_univ (X := 𝕋))

theorem cocycleLyapunov_le_finiteGrowth_detOne (A : JacobiCocycle) (ω : 𝕋) (hc : Continuous A)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) {n : ℕ} (hn : 0 < n) :
    cocycleLyapunov A ω ≤ finiteGrowth A ω n := by
  have hd (φ : 𝕋) : (A φ).det ≠ 0 := norm_ne_zero_iff.mp (by rw [hdet]; norm_num)
  have hdi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ := by
    simp only [hdet,Real.log_one]
    exact integrable_const _
  have hp := jacobiCocycleProduct_log_norm_integrable A ω hc (Eventually.of_forall hd) hdi
  have hs := jacobiCocycleLogMean_subadditive A ω hp (fun n =>
    Eventually.of_forall (fun φ hz => jacobiCocycleProduct_det_ne_zero A ω hd n φ
      (by rw [hz,Matrix.det_zero])))
  have hb := jacobiCocycleLogMean_div_bddBelow A ω hc (Eventually.of_forall hd) hdi
  have he : cocycleLyapunov A ω = hs.lim := (hs.tendsto_lim hb).limUnder_eq
  rw [he]
  exact hs.lim_le_div hb hn.ne'

#print axioms dyadic_flat_scale
#print axioms continuous_finiteGrowth_family
end ExtendedHarper
