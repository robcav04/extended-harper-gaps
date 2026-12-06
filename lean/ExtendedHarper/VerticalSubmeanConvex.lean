import ExtendedHarper.AnalyticLogNormSubmean
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A function constant along horizontal lines and satisfying the
circle submean inequality is convex in its vertical coordinate.
A strict quadratic perturbation gives the one-dimensional maximum
principle used here. -/

noncomputable section
namespace ExtendedHarper
open Complex Metric Set Real
open scoped Topology

theorem circleAverage_im_quadratic (c : ℂ) (R A B D : ℝ) :
    circleAverage (fun z => A*z.im^2+B*z.im+D) c R =
      A*c.im^2+B*c.im+D+A*R^2/2 := by
  have hmap (θ : ℝ) : (circleMap c R θ).im = c.im+R*Real.sin θ := by
    simp [circleMap,Complex.exp_ofReal_mul_I,Complex.mul_im,Complex.add_im,- Complex.ofReal_sin]
  let k₀ := A*c.im^2+B*c.im+D
  let k₁ := 2*A*c.im*R+B*R
  let k₂ := A*R^2
  have he (θ : ℝ) :
      A*(circleMap c R θ).im^2+B*(circleMap c R θ).im+D =
        k₀+k₁*Real.sin θ+k₂*Real.sin θ^2 := by
    rw [hmap]
    unfold k₀ k₁ k₂
    ring
  have hSin : IntervalIntegrable Real.sin MeasureTheory.volume 0 (2*Real.pi) :=
    Real.continuous_sin.intervalIntegrable _ _
  have hSin₂ : IntervalIntegrable (fun θ => Real.sin θ^2) MeasureTheory.volume 0 (2*Real.pi) :=
    (Real.continuous_sin.pow 2).intervalIntegrable _ _
  unfold circleAverage
  simp_rw [he]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hSin.const_mul _)) (hSin₂.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (hSin.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_sin,integral_sin_sq,intervalIntegral.integral_const]
  simp only [Real.cos_zero,Real.cos_two_pi,sub_self,mul_zero,add_zero,
    Real.sin_zero,Real.sin_two_pi,zero_mul,sub_zero,smul_eq_mul]
  unfold k₀ k₂
  field_simp [Real.pi_ne_zero]
  ring

theorem convexOn_of_vertical_circle_submean {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hs : ∀ c : ℂ, ∀ r > 0, Icc (c.im-r) (c.im+r) ⊆ S →
      f c.im ≤ circleAverage (fun z => f z.im) c r) :
    ConvexOn ℝ S f := by
  have hsec (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
      ∀ x ∈ Icc a b, f x ≤ f a+(f b-f a)/(b-a)*(x-a) := by
    let d := (f b-f a)/(b-a)
    let l (x : ℝ) := f a+d*(x-a)
    have hla : l a = f a := by simp [l]
    have hlb : l b = f b := by dsimp [l,d]; field_simp [sub_ne_zero.mpr hab.ne']; ring
    have hsub : Icc a b ⊆ S := by
      rw [← segment_eq_Icc hab.le]
      exact hS.segment_subset ha hb
    intro x hx
    by_contra! hgt
    have hg : 0 < f x-l x := sub_pos.mpr hgt
    let ε := (f x-l x)/(2*(1+|(x-a)*(x-b)|))
    have hε : 0 < ε := div_pos hg (by positivity)
    have hεx : ε*|(x-a)*(x-b)| < f x-l x := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hg.le (abs_nonneg ((x-a)*(x-b)))]
    let V (t : ℝ) := f t-l t+ε*(t-a)*(t-b)
    have hV : Continuous V := by unfold V l; fun_prop
    have hVx : 0 < V x := by
      have h := mul_le_mul_of_nonneg_left (neg_abs_le ((x-a)*(x-b))) hε.le
      dsimp only [V]
      nlinarith
    obtain ⟨m,hm,hmv⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hV.continuousOn
    have hVm : 0 < V m := hVx.trans_le (hmv hx)
    have hma : a < m := lt_of_le_of_ne hm.1 (by
      intro h; subst m; simp [V,hla] at hVm)
    have hmb : m < b := lt_of_le_of_ne hm.2 (by
      intro h; subst m; simp [V,hlb] at hVm)
    let r := min (m-a) (b-m) / 2
    have hr : 0 < r := div_pos (lt_min (sub_pos.mpr hma) (sub_pos.mpr hmb)) (by norm_num)
    have hra : 2*r ≤ m-a := by dsimp [r]; linarith [min_le_left (m-a) (b-m)]
    have hrb : 2*r ≤ b-m := by dsimp [r]; linarith [min_le_right (m-a) (b-m)]
    let c := (m : ℂ)*Complex.I
    have hc : c.im = m := by simp [c,Complex.mul_im]
    have hrS : Icc (c.im-r) (c.im+r) ⊆ S := by
      rw [hc]
      exact (Icc_subset_Icc (by linarith) (by linarith)).trans hsub
    let A := ε
    let B := -d-ε*(a+b)
    let D := d*a-f a+ε*a*b
    have hrepr (u : ℂ) : V u.im = f u.im+(A*u.im^2+B*u.im+D) := by
      unfold V l A B D
      ring
    have hmavg : circleAverage (fun z => V z.im) c r ≤ V m := by
      apply circleAverage_mono_on_of_le_circle
        ((hV.comp Complex.continuous_im).continuousOn.circleIntegrable hr.le)
      intro u hu
      rw [abs_of_pos hr,mem_sphere,Complex.dist_eq] at hu
      have hi := Complex.abs_im_le_norm (u-c)
      rw [Complex.sub_im,hc,hu,abs_le] at hi
      exact hmv ⟨by linarith [hi.1],by linarith [hi.2]⟩
    have hVi : Continuous (fun z : ℂ => A*z.im^2+B*z.im+D) := by fun_prop
    have hfi : CircleIntegrable (fun z : ℂ => f z.im) c r :=
      (hf.comp Complex.continuous_im).continuousOn.circleIntegrable hr.le
    rw [show (fun z : ℂ => V z.im) = _ from funext hrepr,
      circleAverage_fun_add hfi (hVi.continuousOn.circleIntegrable hr.le),
      circleAverage_im_quadratic] at hmavg
    have hphase := hs c r hr hrS
    have hv := hrepr c
    rw [hc] at hmavg hphase hv
    have hstrict : 0 < A*r^2/2 := by exact div_pos (mul_pos hε (sq_pos_of_pos hr)) (by norm_num)
    linarith
  refine convexOn_iff_pairwise_pos.mpr ⟨hS,?_⟩
  intro a ha b hb hab u v hu hv huv
  have hcalc (a b u v : ℝ) (hab : a < b) (huv : u+v = 1) :
      f a+(f b-f a)/(b-a)*((u*a+v*b)-a) = u*f a+v*f b := by
    have hk : u*a+v*b-a = v*(b-a) := by linear_combination a*huv
    have hcancel : (f b-f a)/(b-a)*(v*(b-a)) = (f b-f a)*v := by
      field_simp [sub_ne_zero.mpr hab.ne']
    rw [hk,hcancel]
    linear_combination -(f a)*huv
  have hmem (a b u v : ℝ) (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v = 1) :
      u*a+v*b ∈ Icc a b := by
    refine ⟨?_,?_⟩
    · nlinarith [mul_nonneg hv (sub_nonneg.mpr hab),congrArg (fun k => k*a) huv]
    · nlinarith [mul_nonneg hu (sub_nonneg.mpr hab),congrArg (fun k => k*b) huv]
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hab with h | h
  · have hx := hmem a b u v h.le hu.le hv.le huv
    exact (hsec a b ha hb h _ hx).trans_eq (hcalc a b u v h huv)
  · have hx := hmem b a v u h.le hv.le hu.le (by linarith)
    simpa only [add_comm] using
      (hsec b a hb ha h _ hx).trans_eq (hcalc b a v u h (by linarith))

#print axioms convexOn_of_vertical_circle_submean
end ExtendedHarper
