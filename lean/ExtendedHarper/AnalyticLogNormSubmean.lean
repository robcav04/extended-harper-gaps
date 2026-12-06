import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Circle submean inequality for analytic log norms, including at
zeros by positive clipping. The norming functional reduces the
inequality to scalar Jensen. -/

noncomputable section
namespace ExtendedHarper
open Complex Metric Set Real Filter Function MeromorphicOn

private theorem scalar_lognorm_le_circleAverage {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g univ)
    {c : ℂ} (hgc : g c ≠ 0) {R : ℝ} (hR : 0 < R) :
    Real.log ‖g c‖ ≤ circleAverage (fun u => Real.log ‖g u‖) c R := by
  let B := closedBall c |R|
  have hB : AnalyticOnNhd ℂ g B := hg.mono (subset_univ _)
  rw [hB.circleAverage_log_norm hR.ne' hgc]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ B
  · by_cases he : u = c
    · subst u
      rw [AnalyticOnNhd.divisor_apply hB hu,(hg c (mem_univ c)).analyticOrderAt_eq_zero.mpr hgc]
      simp
    · apply mul_nonneg (by exact_mod_cast (AnalyticOnNhd.divisor_nonneg hB) u)
      apply Real.log_nonneg
      have hp : 0 < ‖c-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
      rw [← div_eq_mul_inv,le_div_iff₀ hp,one_mul]
      simpa [B,mem_closedBall,abs_of_pos hR,dist_eq_norm'] using hu
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu, Int.cast_zero,zero_mul]

theorem analytic_logNorm_clip_circle_submean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} (hF : AnalyticOnNhd ℂ F univ) {η R : ℝ} (hη : 0 < η) (hR : 0 < R)
    (c : ℂ) :
    Real.log (max η ‖F c‖) ≤ circleAverage (fun u => Real.log (max η ‖F u‖)) c R := by
  let U (u : ℂ) := Real.log (max η ‖F u‖)
  have hU : Continuous U :=
    (continuous_const.max (continuousOn_univ.mp hF.continuousOn).norm).log
      (fun _ => (hη.trans_le (le_max_left _ _)).ne')
  have hUI : CircleIntegrable U c R := hU.continuousOn.circleIntegrable hR.le
  by_cases h : ‖F c‖ ≤ η
  · change Real.log (max η ‖F c‖) ≤ circleAverage U c R
    rw [max_eq_left h, ← circleAverage_const (Real.log η) c R]
    exact circleAverage_mono (continuousOn_const.circleIntegrable hR.le) hUI
      (fun u _ => Real.log_le_log hη (le_max_left _ _))
  have hc : ‖F c‖ ≠ 0 := (hη.trans (lt_of_not_ge h)).ne'
  obtain ⟨g,hg,hgc⟩ := exists_dual_vector ℂ (F c) hc
  let f (u : ℂ) := g (F u)
  have hf : AnalyticOnNhd ℂ f univ := fun u hu => (g.analyticAt (F u)).comp (hF u hu)
  have hfc : f c ≠ 0 := by
    change g (F c) ≠ 0
    rw [hgc]
    change (algebraMap ℝ ℂ) ‖F c‖ ≠ 0
    exact (map_ne_zero _).mpr hc
  have hnorm (u : ℂ) : ‖f u‖ ≤ ‖F u‖ := by
    have hu := g.le_opNorm (F u)
    simpa only [hg,one_mul] using hu
  have hnc : ‖f c‖ = ‖F c‖ := by
    change ‖g (F c)‖ = ‖F c‖
    rw [hgc]
    simp only [norm_algebraMap',norm_norm]
  let W (u : ℂ) := if f u = 0 then Real.log η else Real.log ‖f u‖
  have hzero := hf.preimage_zero_mem_codiscrete hfc
  have heq : (fun u => Real.log ‖f u‖) =ᶠ[codiscreteWithin (sphere c |R|)] W := by
    have hb : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (sphere c |R|) :=
      (Filter.codiscreteWithin_mono (s := univ) (subset_univ _)) hzero
    filter_upwards [hb] with u hu
    have hz : f u ≠ 0 := hu
    simp only [W,ite_eq_right hz]
  have hWI : CircleIntegrable W c R :=
    ((hf.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm).congr_codiscreteWithin heq
  have hm : circleAverage W c R ≤ circleAverage U c R := by
    apply circleAverage_mono hWI hUI
    intro u _
    by_cases hu : f u = 0
    · exact (ite_eq_left hu).trans_le (Real.log_le_log hη (le_max_left _ _))
    · exact (ite_eq_right hu).trans_le (Real.log_le_log (norm_pos_iff.mpr hu) ((hnorm u).trans (le_max_right _ _)))
  rw [max_eq_right (le_of_not_ge h),← hnc]
  exact (scalar_lognorm_le_circleAverage hf hfc hR).trans
    ((circleAverage_congr_codiscreteWithin heq hR.ne').trans_le hm)

#print axioms analytic_logNorm_clip_circle_submean
end ExtendedHarper
