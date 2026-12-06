import ExtendedHarper.HorizontalSubmean
import Mathlib.Topology.Order.ProjIcc

/-! Local circle submean and horizontal log-norm convexity for a
periodic holomorphic sampling on its analytic strip. -/

noncomputable section
namespace ExtendedHarper
open Complex Metric Set Real Filter Function MeromorphicOn MeasureTheory

private theorem local_scalar_lognorm_le_circleAverage {g : ℂ → ℂ} {c : ℂ} (hgc : g c ≠ 0) {R : ℝ} (hR : 0 < R)
    (hB : AnalyticOnNhd ℂ g (closedBall c |R|)) :
    Real.log ‖g c‖ ≤ circleAverage (fun u => Real.log ‖g u‖) c R := by
  let B := closedBall c |R|
  rw [hB.circleAverage_log_norm hR.ne' hgc]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ B
  · by_cases he : u = c
    · subst u
      rw [AnalyticOnNhd.divisor_apply hB hu,(hB c hu).analyticOrderAt_eq_zero.mpr hgc]
      simp
    · apply mul_nonneg (by exact_mod_cast (AnalyticOnNhd.divisor_nonneg hB) u)
      apply Real.log_nonneg
      have hp : 0 < ‖c-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
      rw [← div_eq_mul_inv,le_div_iff₀ hp,one_mul]
      simpa [B,mem_closedBall,abs_of_pos hR,dist_eq_norm'] using hu
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu, Int.cast_zero,zero_mul]

theorem analytic_logNorm_clip_circle_submean_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {η R : ℝ} (hη : 0 < η) (hR : 0 < R)
    (c : ℂ) (hF : AnalyticOnNhd ℂ F (closedBall c |R|)) :
    Real.log (max η ‖F c‖) ≤ circleAverage (fun u => Real.log (max η ‖F u‖)) c R := by
  let U (u : ℂ) := Real.log (max η ‖F u‖)
  let B := closedBall c |R|
  have hsB : sphere c |R| ⊆ B := sphere_subset_closedBall
  have hcB : c ∈ B := mem_closedBall_self (abs_nonneg R)
  have hU : ContinuousOn U B :=
    (continuous_max.comp_continuousOn (continuousOn_const.prodMk hF.continuousOn.norm)).log
      (fun _ _ => (hη.trans_le (le_max_left _ _)).ne')
  have hUI : CircleIntegrable U c R :=
    (show ContinuousOn U (sphere c R) from by simpa only [abs_of_pos hR] using hU.mono hsB).circleIntegrable hR.le
  by_cases h : ‖F c‖ ≤ η
  · change Real.log (max η ‖F c‖) ≤ circleAverage U c R
    rw [max_eq_left h, ← circleAverage_const (Real.log η) c R]
    exact circleAverage_mono (continuousOn_const.circleIntegrable hR.le) hUI
      (fun u _ => Real.log_le_log hη (le_max_left _ _))
  have hc : ‖F c‖ ≠ 0 := (hη.trans (lt_of_not_ge h)).ne'
  obtain ⟨g,hg,hgc⟩ := exists_dual_vector ℂ (F c) hc
  let f (u : ℂ) := g (F u)
  have hf : AnalyticOnNhd ℂ f B := fun u hu => (g.analyticAt (F u)).comp (hF u hu)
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
  have hzB : IsConnected B := ⟨⟨c,hcB⟩,(convex_closedBall c |R|).isPreconnected⟩
  have hzero := hf.preimage_zero_mem_codiscreteWithin hfc hcB hzB
  have heq : (fun u => Real.log ‖f u‖) =ᶠ[codiscreteWithin (sphere c |R|)] W := by
    have hb : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (sphere c |R|) :=
      (Filter.codiscreteWithin_mono (s := B) hsB) hzero
    filter_upwards [hb] with u hu
    have hz : f u ≠ 0 := hu
    simp only [W,ite_eq_right hz]
  have hWI : CircleIntegrable W c R :=
    ((hf.mono hsB).meromorphicOn.circleIntegrable_log_norm).congr_codiscreteWithin heq
  have hm : circleAverage W c R ≤ circleAverage U c R := by
    apply circleAverage_mono hWI hUI
    intro u _
    by_cases hu : f u = 0
    · exact (ite_eq_left hu).trans_le (Real.log_le_log hη (le_max_left _ _))
    · exact (ite_eq_right hu).trans_le (Real.log_le_log (norm_pos_iff.mpr hu) ((hnorm u).trans (le_max_right _ _)))
  rw [max_eq_right (le_of_not_ge h),← hnc]
  exact (local_scalar_lognorm_le_circleAverage hfc hR hf).trans
    ((circleAverage_congr_codiscreteWithin heq hR.ne').trans_le hm)


private theorem im_mem_Icc_of_mem_closedBall {z c : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ closedBall c |r|) : z.im ∈ Icc (c.im-r) (c.im+r) := by
  rw [abs_of_pos hr,mem_closedBall,Complex.dist_eq] at hz
  have hi := (Complex.abs_im_le_norm (z-c)).trans hz
  rw [Complex.sub_im,abs_le] at hi
  exact ⟨by linarith [hi.1],by linarith [hi.2]⟩

theorem convexOn_horizontalPhaseMean_analytic_logNorm_clip_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E}
    {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z.im ∈ Icc a b})
    (hp : ∀ z : ℂ, z.im ∈ Icc a b → F (z+((2*Real.pi : ℝ) : ℂ)) = F z) :
    ConvexOn ℝ (Icc a b) (horizontalPhaseMean (fun z => Real.log (max η ‖F z‖))) := by
  let U (z : ℂ) := Real.log (max η ‖F z‖)
  let clamp (z : ℂ) : ℂ := (z.re : ℂ)+((projIcc a b hab z.im : ℝ) : ℂ)*Complex.I
  have hClamp : Continuous clamp := by
    have hc := continuous_subtype_val.comp ((continuous_projIcc (h := hab)).comp Complex.continuous_im)
    exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
      ((Complex.continuous_ofReal.comp hc).mul continuous_const)
  have hMem (z : ℂ) : (clamp z).im ∈ Icc a b := by
    simp [clamp,Complex.mul_im]
  have hEq (z : ℂ) (hz : z.im ∈ Icc a b) : clamp z = z := by
    apply Complex.ext
    · simp [clamp,Complex.mul_re]
    · simpa [clamp,Complex.mul_im] using congrArg Subtype.val (projIcc_of_mem hab hz)
  have hPer (z : ℂ) : clamp (z+((2*Real.pi : ℝ) : ℂ)) = clamp z+((2*Real.pi : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [clamp,Complex.mul_re,Complex.mul_im]
  have hFc : Continuous (F ∘ clamp) :=
    continuousOn_univ.mp (hF.continuousOn.comp hClamp.continuousOn (fun z _ => hMem z))
  have hU : Continuous (U ∘ clamp) :=
    (continuous_const.max hFc.norm).log (fun _ => (hη.trans_le (le_max_left _ _)).ne')
  have hv : ConvexOn ℝ (Icc a b) (horizontalPhaseMean (U ∘ clamp)) := by
    apply convexOn_horizontalPhaseMean hU (fun z => by simp only [Function.comp_apply,hPer,U,hp _ (hMem z)])
      (convex_Icc _ _)
    intro c r hr hI
    have hc : c.im ∈ Icc a b := hI ⟨by linarith,by linarith⟩
    have hBa : closedBall c |r| ⊆ {z : ℂ | z.im ∈ Icc a b} := fun z hz =>
      hI (im_mem_Icc_of_mem_closedBall hr hz)
    have hS : (U ∘ clamp) =ᶠ[codiscreteWithin (sphere c |r|)] U := by
      apply eventuallyEq_of_mem (self_mem_codiscreteWithin _)
      intro z hz
      rw [Function.comp_apply,hEq z (hBa (sphere_subset_closedBall hz))]
    rw [Function.comp_apply,hEq c hc,circleAverage_congr_codiscreteWithin hS hr.ne']
    exact analytic_logNorm_clip_circle_submean_local hη hr c (hF.mono hBa)
  apply hv.congr
  intro e he
  unfold horizontalPhaseMean
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [Function.comp_apply,hEq]
  simpa [Complex.mul_im] using he

/-- Convexity of the horizontally averaged clipped log norm on any
convex strip of holomorphy, without an entire extension hypothesis. -/
theorem convexOn_horizontalPhaseMean_analytic_logNorm_clip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E}
    {S : Set ℝ} {η : ℝ} (hS : Convex ℝ S) (hη : 0 < η)
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z.im ∈ S})
    (hp : ∀ z : ℂ, z.im ∈ S → F (z+((2*Real.pi : ℝ) : ℂ)) = F z) :
    ConvexOn ℝ S (horizontalPhaseMean (fun z => Real.log (max η ‖F z‖))) := by
  refine ⟨hS,?_⟩
  intro a ha b hb u v hu hv huv
  let A := min a b
  let B := max a b
  have hAB : A ≤ B := (min_le_left a b).trans (le_max_left a b)
  have hsub : Icc A B ⊆ S := by
    rw [← segment_eq_Icc hAB]
    exact hS.segment_subset (min_rec' (fun x => x ∈ S) ha hb) (max_rec' (fun x => x ∈ S) ha hb)
  exact (convexOn_horizontalPhaseMean_analytic_logNorm_clip_Icc hAB hη
    (hF.mono (fun _ hz => hsub hz)) (fun z hz => hp z (hsub hz))).2
      (show a ∈ Icc A B from ⟨min_le_left _ _,le_max_left _ _⟩)
      (show b ∈ Icc A B from ⟨min_le_right _ _,le_max_right _ _⟩) hu hv huv

#print axioms convexOn_horizontalPhaseMean_analytic_logNorm_clip
end ExtendedHarper
