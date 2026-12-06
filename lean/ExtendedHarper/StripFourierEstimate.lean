import ExtendedHarper.StripGreenEstimate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Fourier.AddCircle

/-! The bounded strip estimate underlying the Fourier part of the
large-deviation argument. The smooth input is expressed in terms of its
two pure second derivatives. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology
set_option maxHeartbeats 1000000

def stripRectangle (T : ℝ) (S : Set ℝ) : Set (ℝ × ℝ) :=
  Icc 0 T ×ˢ S

def stripAverage (T : ℝ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  T⁻¹ * ∫ x in 0..T, f (x,y)

set_option backward.isDefEq.respectTransparency.types false in
theorem stripAverage_hasDerivAt {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hS : IsOpen S)
    {f f₁ : ℝ × ℝ → ℝ} (hf : ContinuousOn f (stripRectangle T S))
    (hf₁ : ContinuousOn f₁ (stripRectangle T S))
    (hd : ∀ x ∈ Icc 0 T, ∀ y ∈ S, HasDerivAt (fun t => f (x,t)) (f₁ (x,y)) y)
    {y : ℝ} (hy : y ∈ S) :
    HasDerivAt (stripAverage T f) (stripAverage T f₁ y) y := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  let J := Icc (0 : ℝ) T
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hy)
  have hcl : Metric.closedBall y (r/2) ⊆ S :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  let K := J ×ˢ Metric.closedBall y (r/2)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hnon : K.Nonempty := ⟨(0,y),⟨left_mem_Icc.mpr hT.le,Metric.mem_closedBall_self (by positivity)⟩⟩
  obtain ⟨p,hp,hmax⟩ := hK.exists_isMaxOn hnon
    (hf₁.norm.mono (Set.prod_mono subset_rfl hcl))
  have hsec {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (stripRectangle T S)) {t : ℝ}
      (ht : t ∈ S) : ContinuousOn (fun x => g (x,t)) J := by
    apply hg.comp ((continuous_id.prodMk continuous_const).continuousOn)
    exact fun x hx => ⟨hx,ht⟩
  have hInt {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (stripRectangle T S)) {t : ℝ}
      (ht : t ∈ S) : Integrable (fun x => g (x,t)) μ := by
    exact (hsec hg ht).integrableOn_compact isCompact_Icc
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t x => f (x,t)) (F' := fun t x => f₁ (x,t))
    (bound := fun _ => ‖f₁ p‖) (Metric.ball_mem_nhds y (half_pos hr))
    (Filter.mem_of_superset (hS.mem_nhds hy) (fun t ht => (hInt hf ht).aestronglyMeasurable))
    (hInt hf hy) (hInt hf₁ hy).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · have hEq (g : ℝ × ℝ → ℝ) (t : ℝ) :
        (∫ x, g (x,t) ∂μ) = ∫ x in 0..T, g (x,t) := by
      rw [intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc]
    have hEqFn : (fun t => ∫ x, f (x,t) ∂μ) = (fun t => ∫ x in 0..T, f (x,t)) :=
      funext (hEq f)
    rw [hEqFn,hEq] at h
    change HasDerivAt (fun t => T⁻¹ * ∫ x in 0..T, f (x,t))
      (T⁻¹ * ∫ x in 0..T, f₁ (x,y)) y
    exact h.const_mul T⁻¹
  · filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Icc] with x hx
    exact fun t ht => hmax ⟨hx,Metric.ball_subset_closedBall ht⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Icc] with x hx
    exact fun t ht => hd x hx t (hcl (Metric.ball_subset_closedBall ht))

private theorem stripAverage_abs_le {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ}
    {y M : ℝ} (hf : ContinuousOn (fun x => f (x,y)) (Icc 0 T))
    (hM : ∀ x ∈ Icc 0 T, |f (x,y)| ≤ M) :
    |stripAverage T f y| ≤ M := by
  unfold stripAverage
  rw [abs_mul,abs_of_pos (inv_pos.mpr hT)]
  have hf' : IntervalIntegrable (fun x => |f (x,y)|) volume 0 T :=
    (by simpa only [uIcc_of_le hT.le] using hf.abs : ContinuousOn _ (uIcc 0 T)).intervalIntegrable
  have h := (by simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (f := fun x => f (x,y)) hT.le) :
      |∫ x in 0..T, f (x,y)| ≤ ∫ x in 0..T, |f (x,y)|).trans
    (intervalIntegral.integral_mono_on hT.le hf' (intervalIntegrable_const (c := M)) hM)
  have he : (∫ _x in 0..T, M) = T*M := by simp [smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hT.le)).trans_eq
    (by rw [he,← mul_assoc,inv_mul_cancel₀ hT.ne',one_mul])


theorem stripAverage_continuousOn_Icc {T a b : ℝ} (hT : 0 < T) (hab : a ≤ b)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (stripRectangle T (Icc a b))) :
    ContinuousOn (stripAverage T f) (Icc a b) := by
  let clipX := projIcc 0 T hT.le
  let clipY := projIcc a b hab
  let H (y x : ℝ) := f ((clipX x : ℝ),(clipY y : ℝ))
  have hc : Continuous (Function.uncurry H) := by
    apply hf.comp_continuous
      (((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst))
    intro p
    exact ⟨(clipX p.2).property,(clipY p.1).property⟩
  have hav : Continuous (fun y => T⁻¹ * ∫ x in Icc 0 T, H y x) :=
    continuous_const.mul (continuous_parametric_integral_of_continuous hc isCompact_Icc)
  apply hav.continuousOn.congr
  intro y hy
  unfold stripAverage
  rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hx' := congrArg Subtype.val (projIcc_val hT.le ⟨x,hx⟩)
  have hy' := congrArg Subtype.val (projIcc_val hab ⟨y,hy⟩)
  change (clipX x : ℝ) = x at hx'
  change (clipY y : ℝ) = y at hy'
  simp only [H,hx',hy']

private theorem stripAverage_mulWeight {T : ℝ} (hT : 0 < T)
    {f : ℝ × ℝ → ℝ} {y : ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn (fun x => f (x,y)) (Icc 0 T))
    (hgc : ContinuousOn g (Icc 0 T))
    (hle : ∀ x ∈ Icc 0 T, |f (x,y)| ≤ g x) :
    |stripAverage T f y| ≤ stripAverage T (fun p => g p.1) y := by
  unfold stripAverage
  rw [abs_mul,abs_of_pos (inv_pos.mpr hT)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hT.le)
  have hf' : IntervalIntegrable (fun x => |f (x,y)|) volume 0 T :=
    (by simpa only [uIcc_of_le hT.le] using hf.abs : ContinuousOn _ (uIcc 0 T)).intervalIntegrable
  have hg' : IntervalIntegrable g volume 0 T :=
    (by simpa only [uIcc_of_le hT.le] using hgc : ContinuousOn _ (uIcc 0 T)).intervalIntegrable
  exact (by simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (f := fun t => f (t,y)) hT.le) :
      |∫ t in 0..T, f (t,y)| ≤ ∫ t in 0..T, |f (t,y)|).trans
    (intervalIntegral.integral_mono_on hT.le hf' hg' hle)

structure SmoothStrip (T : ℝ) (S : Set ℝ) (f : ℝ × ℝ → ℝ) where
  dx : ℝ × ℝ → ℝ
  dy : ℝ × ℝ → ℝ
  dxx : ℝ × ℝ → ℝ
  dyy : ℝ × ℝ → ℝ
  f_cont : ContinuousOn f (stripRectangle T S)
  dx_cont : ContinuousOn dx (stripRectangle T S)
  dy_cont : ContinuousOn dy (stripRectangle T S)
  dxx_cont : ContinuousOn dxx (stripRectangle T S)
  dyy_cont : ContinuousOn dyy (stripRectangle T S)
  has_dx : ∀ x ∈ Icc 0 T, ∀ y ∈ S, HasDerivAt (fun t => f (t,y)) (dx (x,y)) x
  has_dxx : ∀ x ∈ Icc 0 T, ∀ y ∈ S, HasDerivAt (fun t => dx (t,y)) (dxx (x,y)) x
  has_dy : ∀ x ∈ Icc 0 T, ∀ y ∈ S, HasDerivAt (fun t => f (x,t)) (dy (x,y)) y
  has_dyy : ∀ x ∈ Icc 0 T, ∀ y ∈ S, HasDerivAt (fun t => dy (x,t)) (dyy (x,y)) y
  seam_f : ∀ y ∈ S, f (T,y) = f (0,y)
  seam_dx : ∀ y ∈ S, dx (T,y) = dx (0,y)

private theorem continuousOn_strip_slice {T : ℝ} {S : Set ℝ}
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (stripRectangle T S)) {y : ℝ} (hy : y ∈ S) :
    ContinuousOn (fun x => f (x,y)) (Icc 0 T) :=
  hf.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun _ hx => ⟨hx,hy⟩)

private theorem strip_forcing_eq {T k : ℝ} (hT : 0 < T)
    {S : Set ℝ} {f : ℝ × ℝ → ℝ} (hf : SmoothStrip T S f)
    {w w₁ : ℝ → ℝ} (hw : ∀ x, HasDerivAt w (w₁ x) x)
    (hw₁ : ∀ x, HasDerivAt w₁ (-k^2*w x) x)
    (hwe : w T = w 0) (hwe₁ : w₁ T = w₁ 0) {y : ℝ} (hy : y ∈ S) :
    stripAverage T (fun p => w p.1 * hf.dyy p) y -
      k^2*stripAverage T (fun p => w p.1 * f p) y =
        stripAverage T (fun p => w p.1*(hf.dxx p + hf.dyy p)) y := by
  have hcw : Continuous w := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have hcx := continuousOn_strip_slice hf.dxx_cont hy
  have hcy := continuousOn_strip_slice hf.dyy_cont hy
  have hcf := continuousOn_strip_slice hf.f_cont hy
  have hInt {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 T)) : IntervalIntegrable g volume 0 T :=
    (by simpa only [uIcc_of_le hT.le] using hc : ContinuousOn g (uIcc 0 T)).intervalIntegrable
  have hW := interval_wronskian_integral (Λ := -k^2) hT.le
    (u := fun x => f (x,y)) (u₁ := fun x => hf.dx (x,y)) (u₂ := fun x => hf.dxx (x,y))
    (fun x hx => hf.has_dx x hx y hy) (fun x hx => hf.has_dxx x hx y hy)
    (fun x _ => hw x) (fun x _ => hw₁ x)
    (hInt (hcw.continuousOn.mul (hcx.sub (continuousOn_const.mul hcf))))
  rw [hwe,hwe₁,hf.seam_f y hy,hf.seam_dx y hy,sub_self] at hW
  have hiX : IntervalIntegrable (fun x => w x*hf.dxx (x,y)) volume 0 T :=
    hInt (hcw.continuousOn.mul hcx)
  have hiY : IntervalIntegrable (fun x => w x*hf.dyy (x,y)) volume 0 T :=
    hInt (hcw.continuousOn.mul hcy)
  have hiF : IntervalIntegrable (fun x => w x*f (x,y)) volume 0 T :=
    hInt (hcw.continuousOn.mul hcf)
  have hiF' : IntervalIntegrable (fun x => (-k^2)*(w x*f (x,y))) volume 0 T :=
    hiF.const_mul _
  have hfx : (∫ x in 0..T, w x * hf.dxx (x,y)) =
      -(k^2 * ∫ x in 0..T, w x * f (x,y)) := by
    have he : (fun x => w x*(hf.dxx (x,y)-(-k^2)*f (x,y))) =
        (fun x => w x * hf.dxx (x,y) - (-k^2)*(w x*f (x,y))) := by
      funext x
      ring
    rw [he,intervalIntegral.integral_sub hiX hiF',intervalIntegral.integral_const_mul] at hW
    linarith
  have hh : (fun x => w x*(hf.dxx (x,y) + hf.dyy (x,y))) =
      (fun x => w x*hf.dxx (x,y)+w x*hf.dyy (x,y)) := funext (fun _ => mul_add _ _ _)
  unfold stripAverage
  rw [hh,intervalIntegral.integral_add hiX hiY,hfx]
  ring

/-- On a smooth subharmonic strip, every bounded horizontal eigenmode
decays like the reciprocal of its frequency at the center. The constant
depends only on the sup bound and on the strip width. -/
theorem strip_mode_center_estimate {T k d M : ℝ} (hT : 0 < T)
    (hk : 0 < k) (hd : 0 < d) {S : Set ℝ} (hS : IsOpen S)
    (hsub : Icc (-2*d) (2*d) ⊆ S)
    {f : ℝ × ℝ → ℝ} (hf : SmoothStrip T S f)
    (hM : ∀ p ∈ stripRectangle T (Icc (-2*d) (2*d)), |f p| ≤ M)
    (hLap : ∀ p ∈ stripRectangle T (Icc (-2*d) (2*d)), 0 ≤ hf.dxx p + hf.dyy p)
    {w w₁ : ℝ → ℝ} (hw : ∀ x, HasDerivAt w (w₁ x) x)
    (hw₁ : ∀ x, HasDerivAt w₁ (-k^2*w x) x)
    (hwe : w T = w 0) (hwe₁ : w₁ T = w₁ 0)
    (hwB : ∀ x, |w x| ≤ 1) :
    |stripAverage T (fun p => w p.1*f p) 0| ≤ 3*M/(k*d) := by
  let v := stripAverage T f
  let v₁ := stripAverage T hf.dy
  let v₂ := stripAverage T hf.dyy
  let L (p : ℝ × ℝ) := hf.dxx p + hf.dyy p
  let u := stripAverage T (fun p => w p.1*f p)
  let u₁ := stripAverage T (fun p => w p.1*hf.dy p)
  let u₂ := stripAverage T (fun p => w p.1*hf.dyy p)
  have hcw : Continuous (fun p : ℝ × ℝ => w p.1) :=
    (continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)).comp continuous_fst
  have hsub' : Icc (-d) d ⊆ Icc (-2*d) (2*d) := fun _ ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hsubR {A B : Set ℝ} (h : A ⊆ B) : stripRectangle T A ⊆ stripRectangle T B :=
    Set.prod_mono subset_rfl h
  have hi : -d ≤ d := by linarith
  have hv (y : ℝ) (hy : y ∈ S) : HasDerivAt v (v₁ y) y :=
    stripAverage_hasDerivAt hT hS hf.f_cont hf.dy_cont hf.has_dy hy
  have hv₁ (y : ℝ) (hy : y ∈ S) : HasDerivAt v₁ (v₂ y) y :=
    stripAverage_hasDerivAt hT hS hf.dy_cont hf.dyy_cont hf.has_dyy hy
  have hu (y : ℝ) (hy : y ∈ S) : HasDerivAt u (u₁ y) y :=
    stripAverage_hasDerivAt hT hS (hcw.continuousOn.mul hf.f_cont)
      (hcw.continuousOn.mul hf.dy_cont)
      (fun x hx t ht => (hf.has_dy x hx t ht).const_mul (w x)) hy
  have hu₁ (y : ℝ) (hy : y ∈ S) : HasDerivAt u₁ (u₂ y) y :=
    stripAverage_hasDerivAt hT hS (hcw.continuousOn.mul hf.dy_cont)
      (hcw.continuousOn.mul hf.dyy_cont)
      (fun x hx t ht => (hf.has_dyy x hx t ht).const_mul (w x)) hy
  have hvc : ContinuousOn v₂ (Icc (-d) d) :=
    stripAverage_continuousOn_Icc hT hi (hf.dyy_cont.mono (hsubR (hsub'.trans hsub)))
  have huc : ContinuousOn u₂ (Icc (-d) d) :=
    stripAverage_continuousOn_Icc hT hi ((hcw.continuousOn.mul hf.dyy_cont).mono
      (hsubR (hsub'.trans hsub)))
  have hL (y : ℝ) (hy : y ∈ S) : v₂ y = stripAverage T L y := by
    have h := strip_forcing_eq (k := 0) hT hf (w := fun _ => 1) (w₁ := fun _ => 0)
      (fun _ => hasDerivAt_const _ _) (fun _ => by simpa using hasDerivAt_const (c := (0 : ℝ)) _)
      rfl rfl hy
    simpa only [one_mul,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,sub_zero] using h
  have hnv (y : ℝ) (hy : y ∈ Icc (-2*d) (2*d)) : 0 ≤ v₂ y := by
    rw [hL y (hsub hy),stripAverage]
    apply mul_nonneg (inv_nonneg.mpr hT.le)
    exact intervalIntegral.integral_nonneg hT.le (fun x hx => hLap (x,y) ⟨hx,hy⟩)
  have hbv (y : ℝ) (hy : y ∈ Icc (-2*d) (2*d)) : |v y| ≤ M :=
    stripAverage_abs_le hT (continuousOn_strip_slice hf.f_cont (hsub hy))
      (fun x hx => hM (x,y) ⟨hx,hy⟩)
  have hbu (y : ℝ) (hy : y ∈ Icc (-2*d) (2*d)) : |u y| ≤ M := by
    apply stripAverage_abs_le hT
      (continuousOn_strip_slice (hcw.continuousOn.mul hf.f_cont) (hsub hy))
    intro x hx
    change |w x*f (x,y)| ≤ M
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hwB x) (abs_nonneg (f (x,y)))).trans
      (by simpa only [one_mul] using hM (x,y) ⟨hx,hy⟩)
  have hforcing (y : ℝ) (hy : y ∈ Icc (-d) d) : |u₂ y-k^2*u y| ≤ v₂ y := by
    have hy' := hsub' hy
    have hs := hsub hy'
    rw [hL y hs]
    change |stripAverage T (fun p => w p.1*hf.dyy p) y -
      k^2*stripAverage T (fun p => w p.1*f p) y| ≤ _
    rw [strip_forcing_eq hT hf hw hw₁ hwe hwe₁ hs]
    exact stripAverage_mulWeight hT
      (continuousOn_strip_slice (hcw.continuousOn.mul (hf.dxx_cont.add hf.dyy_cont)) hs)
      (continuousOn_strip_slice (hf.dxx_cont.add hf.dyy_cont) hs)
      (fun x hx => by
        change |w x*L (x,y)| ≤ L (x,y)
        have hn : 0 ≤ L (x,y) := hLap (x,y) ⟨hx,hy'⟩
        rw [abs_mul,abs_of_nonneg hn]
        exact mul_le_of_le_one_left hn (hwB x))
  have hmass := strip_convex_curvature_mass hd
    (fun y hy => hv y (hsub hy)) (fun y hy => hv₁ y (hsub hy)) hvc hnv hbv
  have he := strip_green_center_bound hd hk
    (fun y hy => hu y (hsub (hsub' hy))) (fun y hy => hu₁ y (hsub (hsub' hy)))
    huc hvc (hbu _ (hsub' (left_mem_Icc.mpr hi))) (hbu _ (hsub' (right_mem_Icc.mpr hi)))
    hforcing
  refine he.trans ((add_le_add le_rfl (div_le_div_of_nonneg_right hmass (by positivity))).trans_eq ?_)
  field_simp [hk.ne',hd.ne']
  <;> ring

#print axioms strip_mode_center_estimate

theorem strip_fourierCoeffOn_decay {d M : ℝ} (hd : 0 < d) {S : Set ℝ} (hS : IsOpen S)
    (hsub : Icc (-2*d) (2*d) ⊆ S) {f : ℝ × ℝ → ℝ}
    (hf : SmoothStrip (2*Real.pi) S f)
    (hM : ∀ p ∈ stripRectangle (2*Real.pi) (Icc (-2*d) (2*d)), |f p| ≤ M)
    (hLap : ∀ p ∈ stripRectangle (2*Real.pi) (Icc (-2*d) (2*d)), 0 ≤ hf.dxx p + hf.dyy p)
    (n : ℤ) (hn : n ≠ 0) :
    ‖fourierCoeffOn Real.two_pi_pos (fun x => (f (x,0) : ℂ)) n‖ ≤ 6*M/((n.natAbs : ℝ)*d) := by
  let T := 2*Real.pi
  let a := ((-n : ℤ) : ℝ)
  let k := (n.natAbs : ℝ)
  let wc (x : ℝ) := Real.cos (a*x)
  let ws (x : ℝ) := Real.sin (a*x)
  let wc₁ (x : ℝ) := -a*ws x
  let ws₁ (x : ℝ) := a*wc x
  have hT : 0 < T := Real.two_pi_pos
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Int.natAbs_pos.mpr hn
  have ha2 : a^2 = k^2 := by
    obtain ⟨j,rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [a,k]
  have ha (x : ℝ) : HasDerivAt (fun z : ℝ => a*z) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hdc (x : ℝ) : HasDerivAt wc (wc₁ x) x := by
    convert (Real.hasDerivAt_cos (a*x)).comp x (ha x) using 1
    · rfl
    · change -a * Real.sin (a*x) = -Real.sin (a*x) * a
      ring
  have hds (x : ℝ) : HasDerivAt ws (ws₁ x) x := by
    convert (Real.hasDerivAt_sin (a*x)).comp x (ha x) using 1
    · rfl
    · change a * Real.cos (a*x) = Real.cos (a*x) * a
      ring
  have hddc (x : ℝ) : HasDerivAt wc₁ (-k^2*wc x) x := by
    convert (hds x).const_mul (-a) using 1
    rw [← ha2]
    simp only [ws₁]
    ring
  have hdds (x : ℝ) : HasDerivAt ws₁ (-k^2*ws x) x := by
    convert (hdc x).const_mul a using 1
    rw [← ha2]
    simp only [wc₁]
    ring
  have hce : wc T = wc 0 := by
    simp [wc,a,T,Real.cos_int_mul_two_pi]
  have hse : ws T = ws 0 := by
    have he := Real.sin_int_mul_two_pi_sub (0 : ℝ) (-n)
    simpa only [sub_zero,Real.sin_zero,neg_zero,ws,a,T,mul_zero] using he
  have hcb := strip_mode_center_estimate hT hk hd hS hsub hf hM hLap hdc hddc hce
    (by simp only [wc₁,hse]) (fun x => Real.abs_cos_le_one (a*x))
  have hsb := strip_mode_center_estimate hT hk hd hS hsub hf hM hLap hds hdds hse
    (by simp only [ws₁,hce]) (fun x => Real.abs_sin_le_one (a*x))
  let F (x : ℝ) : ℂ := Complex.exp ((a*x : ℝ) * Complex.I) * (f (x,0) : ℂ)
  have hfc : ContinuousOn (fun x => f (x,0)) (Icc 0 T) :=
    continuousOn_strip_slice hf.f_cont (hsub ⟨by linarith,by linarith⟩)
  have hFi : IntervalIntegrable F volume 0 T := by
    have hExp : Continuous (fun x : ℝ => Complex.exp ((a*x : ℝ)*Complex.I)) := by fun_prop
    have hFc : ContinuousOn F (Icc 0 T) :=
      hExp.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hfc)
    exact (by simpa only [uIcc_of_le hT.le] using hFc : ContinuousOn _ (uIcc 0 T)).intervalIntegrable
  have hFourier : fourierCoeffOn hT (fun x => (f (x,0) : ℂ)) n =
      (((T⁻¹ : ℝ) : ℂ) * ∫ x in 0..T, F x) := by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero,one_div,Complex.real_smul]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [fourier_coe_apply,smul_eq_mul]
    unfold F a
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [T,sub_zero,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
    field_simp
    <;> ring
  have hr : (fourierCoeffOn hT (fun x => (f (x,0) : ℂ)) n).re =
      stripAverage T (fun p => wc p.1*f p) 0 := by
    rw [hFourier, Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,stripAverage]
    have hh : (∫ x in 0..T, F x).re = ∫ x in 0..T, (F x).re :=
      (intervalIntegral.intervalIntegral_re hFi).symm
    rw [hh]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    change (Complex.exp ((a*x : ℝ)*Complex.I) * (f (x,0) : ℂ)).re =
      Real.cos (a*x)*f (x,0)
    rw [Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hi : (fourierCoeffOn hT (fun x => (f (x,0) : ℂ)) n).im =
      stripAverage T (fun p => ws p.1*f p) 0 := by
    rw [hFourier, Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,stripAverage]
    have hh : (∫ x in 0..T, F x).im = ∫ x in 0..T, (F x).im :=
      (intervalIntegral.intervalIntegral_im hFi).symm
    rw [hh]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    change (Complex.exp ((a*x : ℝ)*Complex.I) * (f (x,0) : ℂ)).im =
      Real.sin (a*x)*f (x,0)
    rw [Complex.mul_im,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  change ‖fourierCoeffOn hT (fun x => (f (x,0) : ℂ)) n‖ ≤ 6*M/(k*d)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hr,hi]
  exact (add_le_add hcb hsb).trans_eq (by ring)

#print axioms strip_fourierCoeffOn_decay
end ExtendedHarper
