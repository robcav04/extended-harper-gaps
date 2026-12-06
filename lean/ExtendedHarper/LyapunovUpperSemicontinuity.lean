import ExtendedHarper.RationalThoulessReal
import Mathlib.Topology.Semicontinuity.Defs

/-! The upper-semicontinuity half of the analytic Lyapunov input,
via log-norm clipping and the subadditive finite-scale bounds. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1200000

private theorem upperSemicontinuous_phase_logNorm (P : (ℝ × ℂ) × AddCircle PhasePeriod → TransferMatrix)
    (hP : Continuous P)
    (hNZ : ∀ v, ∀ᵐ φ ∂μ₀, P (v,φ) ≠ 0)
    (hInt : ∀ v, Integrable (fun φ => Real.log ‖P (v,φ)‖) μ₀) :
    UpperSemicontinuous (fun v => ∫ φ, Real.log ‖P (v,φ)‖ ∂μ₀) := by
  let g (n : ℕ) (v : ℝ × ℂ) (φ : AddCircle PhasePeriod) :=
    Real.log (max (verticalHeight n) ‖P (v,φ)‖)
  have hg (n : ℕ) : Continuous (Function.uncurry (g n)) := by
    exact (continuous_const.max hP.norm).log
      (fun w => ((verticalHeight_pos n).trans_le (le_max_left _ _)).ne')
  have hgI (n) (v) : Integrable (g n v) μ₀ :=
    ((hg n).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hG (n : ℕ) : Continuous (fun v => ∫ φ, g n v φ ∂μ₀) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ₀) (hg n)
        (isCompact_univ (X := AddCircle PhasePeriod)))
  have hle (n) (v) : (∫ φ, Real.log ‖P (v,φ)‖ ∂μ₀) ≤ ∫ φ, g n v φ ∂μ₀ := by
    apply integral_mono_ae (hInt v) (hgI n v)
    filter_upwards [hNZ v] with φ hφ
    exact Real.log_le_log (norm_pos_iff.mpr hφ) (le_max_right _ _)
  rw [upperSemicontinuous_iff]
  intro v
  rw [upperSemicontinuousAt_iff]
  intro b hb
  have hcφ : Continuous (fun φ : AddCircle PhasePeriod => ‖P (v,φ)‖) :=
    hP.norm.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ψ,_,hψ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcφ.continuousOn
  let B := Real.log (max 1 ‖P (v,ψ)‖)
  have hB : 0 ≤ B := Real.log_nonneg (le_max_left _ _)
  have ht : Tendsto (fun n => ∫ φ, g n v φ ∂μ₀) atTop (𝓝 (∫ φ, Real.log ‖P (v,φ)‖ ∂μ₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun φ => |Real.log ‖P (v,φ)‖|+B)
      (fun n => (hgI n v).aestronglyMeasurable) ((hInt v).abs.add (integrable_const B)) ?_ ?_
    · intro n
      filter_upwards [hNZ v] with φ hφ
      have hn : verticalHeight n ≤ 1 := (verticalHeight_antitone (Nat.zero_le n)).trans (by simp [verticalHeight])
      have hlo := Real.log_le_log (norm_pos_iff.mpr hφ) (le_max_right (verticalHeight n) _)
      have hhi : g n v φ ≤ B := Real.log_le_log ((verticalHeight_pos n).trans_le (le_max_left _ _))
        (max_le_max hn (hψ (Set.mem_univ _)))
      change Real.log ‖P (v,φ)‖ ≤ g n v φ at hlo
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [neg_abs_le (Real.log ‖P (v,φ)‖),abs_nonneg (Real.log ‖P (v,φ)‖)]
    · filter_upwards [hNZ v] with φ hφ
      have hh := verticalHeight_tendsto.max (tendsto_const_nhds (x := ‖P (v,φ)‖))
      rw [max_eq_right (norm_nonneg _)] at hh
      exact hh.log (norm_ne_zero_iff.mpr hφ)
  obtain ⟨n,hn⟩ := ((tendsto_order.mp ht).2 b hb).exists
  exact (((hG n).continuousAt.tendsto).eventually (gt_mem_nhds hn)).mono
    fun w hw => (hle n w).trans_lt hw

private theorem continuous_undividedCircleTransfer_joint (C D x y s : ℝ) :
    Continuous (fun w : (ℝ × ℂ) × AddCircle PhasePeriod => undividedCircleTransfer C D x y s w.1.1 w.1.2 w.2) := by
  have hs : Continuous (fun w : (ℝ × ℂ) × AddCircle PhasePeriod =>
      (eastwardSiteEnergy w.1.1 (restoringHops C D x y s) w.2 0 : ℂ)) := by
    unfold eastwardSiteEnergy eastwardWeight intMagneticPhase
    fun_prop
  have hb : Continuous (fun w : (ℝ × ℂ) × AddCircle PhasePeriod =>
      restoringCircleBond C D x s w.1.1 w.2) := by
    unfold restoringCircleBond eastwardBond eastwardWeight intMagneticPhase
    fun_prop
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · exact continuous_fst.snd.sub hs
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp (hb.norm.pow 2)
  · exact continuous_const

private theorem continuous_physicalProduct_joint (C D x y s : ℝ) (n : ℕ) :
    Continuous (fun w : (ℝ × ℂ) × AddCircle PhasePeriod => jacobiCocycleProduct
      (undividedCircleTransfer C D x y s w.1.1 w.1.2) (longitudinalRotation w.1.1 1) n w.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [jacobiCocycleProduct,longitudinalRotation_nat_smul]
    have hrot : Continuous (fun w : (ℝ × ℂ) × AddCircle PhasePeriod => longitudinalRotation w.1.1 (n : ℤ)) := by
      unfold longitudinalRotation
      exact (AddCircle.continuous_mk' PhasePeriod).comp (by fun_prop)
    exact ((continuous_undividedCircleTransfer_joint C D x y s).comp
      (continuous_fst.prodMk (continuous_snd.add hrot))).mul ih

theorem upperSemicontinuous_undividedLyapunov {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    UpperSemicontinuous (fun v : ℝ × ℂ => undividedLyapunov hC D x y s v.1 v.2) := by
  rw [upperSemicontinuous_iff]
  intro v
  rw [upperSemicontinuousAt_iff]
  intro b hb
  let a (v : ℝ × ℂ) (n : ℕ) := jacobiCocycleLogMean (undividedCircleTransfer C D x y s v.1 v.2)
    (longitudinalRotation v.1 1) n
  have ht := tendsto_undividedLyapunov hC D x y s v.1 v.2
  obtain ⟨n,hn,hnb⟩ := ((eventually_ge_atTop (1 : ℕ)).and ((tendsto_order.mp ht).2 b hb)).exists
  let A (v : ℝ × ℂ) := undividedCircleTransfer C D x y s v.1 v.2
  let ω (v : ℝ × ℂ) := longitudinalRotation v.1 1
  have hA (v) : Continuous (A v) := undividedCircleTransfer_continuous C D x y s v.1 v.2
  have hAd (v) : ∀ᵐ φ ∂μ₀, (A v φ).det ≠ 0 := undividedCircleTransfer_det_ae_ne_zero hC D x y s v.1 v.2
  have hAi (v) : Integrable (fun φ => Real.log ‖(A v φ).det‖) μ₀ :=
    undividedCircleTransfer_log_det_integrable C D x y s v.1 v.2
  have hlog : UpperSemicontinuous (fun w => a w n) := by
    apply upperSemicontinuous_phase_logNorm
      (fun w => jacobiCocycleProduct (A w.1) (ω w.1) n w.2)
      (continuous_physicalProduct_joint C D x y s n)
    · intro w
      filter_upwards [jacobiCocycleProduct_det_ae_ne_zero (A w) (ω w) (hAd w) n] with φ hφ
      intro hz
      exact hφ (by rw [hz, Matrix.det_zero])
    · exact fun w => jacobiCocycleProduct_log_norm_integrable (A w) (ω w) (hA w) (hAd w) (hAi w) n
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn |>.bot_lt
  have he : a v n < b*(n : ℝ) := (div_lt_iff₀ hnR).mp hnb
  filter_upwards [upperSemicontinuous_iff.mp hlog v _ he] with w hw
  have hL := (undividedSubadditive hC D x y s w.1 w.2).lim_le_div
    (jacobiCocycleLogMean_div_bddBelow (A w) (ω w) (hA w) (hAd w) (hAi w)) (Nat.one_le_iff_ne_zero.mp hn)
  exact hL.trans_lt ((div_lt_iff₀ hnR).mpr hw)

#print axioms upperSemicontinuous_undividedLyapunov
end ExtendedHarper
