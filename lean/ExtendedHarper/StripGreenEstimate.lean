import ExtendedHarper.HorizontalSubmean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Convex.Deriv

/-! The one-dimensional Dirichlet Green estimate for a nonzero horizontal
Fourier mode on a strip. The forcing is controlled in mass, not in sup norm. -/

noncomputable section
namespace ExtendedHarper
open Set MeasureTheory
set_option maxHeartbeats 800000

theorem interval_wronskian_integral {a b Λ : ℝ} (hab : a ≤ b)
    {u u₁ u₂ w w₁ : ℝ → ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (hu₁ : ∀ t ∈ Icc a b, HasDerivAt u₁ (u₂ t) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w₁ t) t)
    (hw₁ : ∀ t ∈ Icc a b, HasDerivAt w₁ (Λ*w t) t)
    (hi : IntervalIntegrable (fun t => w t*(u₂ t-Λ*u t)) volume a b) :
    (∫ t in a..b, w t*(u₂ t-Λ*u t)) =
      (w b*u₁ b-w₁ b*u b)-(w a*u₁ a-w₁ a*u a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro t ht
  rw [uIcc_of_le hab] at ht
  convert ((hw t ht).mul (hu₁ t ht)).sub ((hw₁ t ht).mul (hu t ht)) using 1
  ring

private theorem integral_sinh_forcing_bound {a b d k : ℝ} (hab : a ≤ b)
    {u u₂ g w : ℝ → ℝ} (hcont : ContinuousOn (fun t => w t*(u₂ t-k^2*u t)) (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hw : ∀ t ∈ Icc a b, 0 ≤ w t ∧ w t ≤ Real.cosh (k*d))
    (hforce : ∀ t ∈ Icc a b, |u₂ t-k^2*u t| ≤ g t) :
    |∫ t in a..b, w t*(u₂ t-k^2*u t)| ≤ Real.cosh (k*d)*(∫ t in a..b, g t) := by
  have hu' : IntervalIntegrable (fun t => |w t*(u₂ t-k^2*u t)|) volume a b :=
    (by simpa only [uIcc_of_le hab] using hcont.abs : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hg' : IntervalIntegrable g volume a b :=
    (by simpa only [uIcc_of_le hab] using hg : ContinuousOn _ (uIcc a b)).intervalIntegrable
  refine (by simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (f := fun t => w t*(u₂ t-k^2*u t)) hab) :
      |∫ t in a..b, w t*(u₂ t-k^2*u t)| ≤ ∫ t in a..b, |w t*(u₂ t-k^2*u t)|).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab hu' (hg'.const_mul _) ?_
  intro t ht
  have hh := hw t ht
  simp only [abs_mul,abs_of_nonneg hh.1]
  exact mul_le_mul hh.2 (hforce t ht) (abs_nonneg _) (Real.cosh_pos _).le

/-- A symmetric strip with boundary values bounded by M and integrable
majorant g for the forcing yields a bound of order 1/k at the center. -/
theorem strip_green_center_bound {d k M : ℝ} (hd : 0 < d) (hk : 0 < k)
    {u u₁ u₂ g : ℝ → ℝ}
    (hu : ∀ t ∈ Icc (-d) d, HasDerivAt u (u₁ t) t)
    (hu₁ : ∀ t ∈ Icc (-d) d, HasDerivAt u₁ (u₂ t) t)
    (hu₂ : ContinuousOn u₂ (Icc (-d) d))
    (hg : ContinuousOn g (Icc (-d) d))
    (hbd₁ : |u (-d)| ≤ M) (hbd₂ : |u d| ≤ M)
    (hforce : ∀ t ∈ Icc (-d) d, |u₂ t-k^2*u t| ≤ g t) :
    |u 0| ≤ M/(k*d) + (∫ t in -d..d, g t)/(2*k) := by
  let wL (t : ℝ) := Real.sinh (k*(t+d))
  let wR (t : ℝ) := Real.sinh (k*(d-t))
  let wL₁ (t : ℝ) := k*Real.cosh (k*(t+d))
  let wR₁ (t : ℝ) := -k*Real.cosh (k*(d-t))
  let c := Real.cosh (k*d)
  have hc : 0 < c := Real.cosh_pos _
  have hcd : k*d ≤ c := by
    have h1 := Real.self_le_sinh_iff.mpr (mul_nonneg hk.le hd.le)
    have h2 := Real.cosh_sq_sub_sinh_sq (k*d)
    have h3 : 0 ≤ Real.sinh (k*d) := Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le hd.le)
    exact h1.trans (le_of_sq_le_sq (by linarith) hc.le)
  have hwL (t : ℝ) : HasDerivAt wL (wL₁ t) t := by
    have h := (hasDerivAt_id t).add_const d |>.const_mul k
    convert (Real.hasDerivAt_sinh (k*(t+d))).comp t h using 1 <;>
      simp [wL,wL₁,Function.comp_def,mul_comm]
  have hwR (t : ℝ) : HasDerivAt wR (wR₁ t) t := by
    have h := (hasDerivAt_id t).const_sub d |>.const_mul k
    convert (Real.hasDerivAt_sinh (k*(d-t))).comp t h using 1 <;>
      simp [wR,wR₁] <;> first | rfl | ring
  have hwL₁ (t : ℝ) : HasDerivAt wL₁ (k^2*wL t) t := by
    have h := (hasDerivAt_id t).add_const d |>.const_mul k
    convert ((Real.hasDerivAt_cosh (k*(t+d))).comp t h).const_mul k using 1 <;>
      simp [wL,wL₁] <;> ring
  have hwR₁ (t : ℝ) : HasDerivAt wR₁ (k^2*wR t) t := by
    have h := (hasDerivAt_id t).const_sub d |>.const_mul k
    convert ((Real.hasDerivAt_cosh (k*(d-t))).comp t h).const_mul (-k) using 1 <;>
      simp [wR,wR₁] <;> first | rfl | ring
  have hsubL : Icc (-d) 0 ⊆ Icc (-d) d := Icc_subset_Icc_right hd.le
  have hsubR : Icc 0 d ⊆ Icc (-d) d := Icc_subset_Icc_left (neg_nonpos.mpr hd.le)
  have habL : -d ≤ 0 := neg_nonpos.mpr hd.le
  have hcontu : ContinuousOn u (Icc (-d) d) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hcont {w : ℝ → ℝ} (hw : Continuous w) :
      ContinuousOn (fun t => w t*(u₂ t-k^2*u t)) (Icc (-d) d) :=
    hw.continuousOn.mul (hu₂.sub (continuousOn_const.mul hcontu))
  have hCL : ContinuousOn (fun t => wL t*(u₂ t-k^2*u t)) (Icc (-d) 0) :=
    (hcont (continuous_iff_continuousAt.mpr (fun t => (hwL t).continuousAt))).mono hsubL
  have hCR : ContinuousOn (fun t => wR t*(u₂ t-k^2*u t)) (Icc 0 d) :=
    (hcont (continuous_iff_continuousAt.mpr (fun t => (hwR t).continuousAt))).mono hsubR
  have hiL : IntervalIntegrable (fun t => wL t*(u₂ t-k^2*u t)) volume (-d) 0 :=
    (by simpa only [uIcc_of_le habL] using hCL : ContinuousOn _ (uIcc (-d) 0)).intervalIntegrable
  have hiR : IntervalIntegrable (fun t => wR t*(u₂ t-k^2*u t)) volume 0 d :=
    (by simpa only [uIcc_of_le hd.le] using hCR : ContinuousOn _ (uIcc 0 d)).intervalIntegrable
  let JL := ∫ t in -d..0, wL t*(u₂ t-k^2*u t)
  let JR := ∫ t in 0..d, wR t*(u₂ t-k^2*u t)
  have hL := interval_wronskian_integral habL (fun t ht => hu t (hsubL ht))
    (fun t ht => hu₁ t (hsubL ht)) (fun t _ => hwL t) (fun t _ => hwL₁ t) hiL
  have hR := interval_wronskian_integral hd.le (fun t ht => hu t (hsubR ht))
    (fun t ht => hu₁ t (hsubR ht)) (fun t _ => hwR t) (fun t _ => hwR₁ t) hiR
  have he : JL+JR = k*(u (-d)+u d)-2*k*c*u 0 := by
    unfold JL JR c
    rw [hL,hR]
    simp [wL,wR,wL₁,wR₁]
    ring
  have hsc : Real.sinh (k*d) ≤ c := le_of_sq_le_sq
    (by linarith [Real.cosh_sq_sub_sinh_sq (k*d)]) hc.le
  have hJL := integral_sinh_forcing_bound (d := d) habL hCL (hg.mono hsubL)
    (fun t ht => ⟨Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le (by linarith [ht.1])),
      (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hk.le)).trans hsc⟩)
    (fun t ht => hforce t (hsubL ht))
  have hJR := integral_sinh_forcing_bound (d := d) hd.le hCR (hg.mono hsubR)
    (fun t ht => ⟨Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le (by linarith [ht.2])),
      (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hk.le)).trans hsc⟩)
    (fun t ht => hforce t (hsubR ht))
  let mass := ∫ t in -d..d, g t
  have hm : (∫ t in -d..0, g t)+(∫ t in 0..d,g t) = mass :=
    intervalIntegral.integral_add_adjacent_intervals
      ((by simpa only [uIcc_of_le habL] using hg.mono hsubL : ContinuousOn g (uIcc (-d) 0)).intervalIntegrable)
      ((by simpa only [uIcc_of_le hd.le] using hg.mono hsubR : ContinuousOn g (uIcc 0 d)).intervalIntegrable)
  have hJ : |JL+JR| ≤ c*mass := calc
    _ ≤ |JL|+|JR| := abs_add_le _ _
    _ ≤ c*(∫ t in -d..0, g t)+c*(∫ t in 0..d, g t) := add_le_add hJL hJR
    _ = _ := by rw [← mul_add,hm]
  have hh : (2*k*c)*|u 0| ≤ 2*k*M+c*mass := by
    have hrew : 2*k*c*u 0 = k*(u (-d)+u d)-(JL+JR) := by linarith only [he]
    rw [← abs_of_nonneg (show 0 ≤ 2*k*c by positivity), ← abs_mul,hrew]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hk]
    have hbb := (abs_add_le (u (-d)) (u d)).trans (add_le_add hbd₁ hbd₂)
    calc
      _ ≤ k*(M+M)+c*mass := add_le_add (mul_le_mul_of_nonneg_left hbb hk.le) hJ
      _ = _ := by ring
  have hn : |u 0| ≤ M/c + mass/(2*k) := by
    have hquot : |u 0| ≤ (2*k*M+c*mass)/(2*k*c) :=
      (le_div_iff₀ (show 0 < 2*k*c by positivity)).mpr (by rw [mul_comm]; exact hh)
    refine hquot.trans_eq ?_
    field_simp [hk.ne',hc.ne']
    <;> ring
  exact hn.trans (add_le_add (div_le_div_of_nonneg_left ((abs_nonneg _).trans hbd₁)
    (mul_pos hk hd) hcd) le_rfl)

#print axioms strip_green_center_bound

/-- The positive curvature of the horizontal mean has bounded mass on the
central strip, from the two exterior secants. -/
theorem strip_convex_curvature_mass {d M : ℝ} (hd : 0 < d) {u u₁ u₂ : ℝ → ℝ}
    (hu : ∀ t ∈ Icc (-2*d) (2*d), HasDerivAt u (u₁ t) t)
    (hu₁ : ∀ t ∈ Icc (-2*d) (2*d), HasDerivAt u₁ (u₂ t) t)
    (hu₂ : ContinuousOn u₂ (Icc (-d) d))
    (hn : ∀ t ∈ Icc (-2*d) (2*d), 0 ≤ u₂ t)
    (hb : ∀ t ∈ Icc (-2*d) (2*d), |u t| ≤ M) :
    (∫ t in -d..d, u₂ t) ≤ 4*M/d := by
  let I := Icc (-2*d) (2*d)
  have hconv : ConvexOn ℝ I u := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := u₁) (f'' := u₂) (convex_Icc _ _)
      (fun t ht => (hu t ht).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · exact fun t ht => (hu t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => (hu₁ t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => hn t (interior_subset ht)
  have hdm : -d ∈ I := ⟨by linarith,by linarith⟩
  have hdp : d ∈ I := ⟨by linarith,by linarith⟩
  have hD : -2*d ≤ 2*d := by linarith
  have hDm : -2*d ∈ I := left_mem_Icc.mpr hD
  have hDp : 2*d ∈ I := right_mem_Icc.mpr hD
  have hR := hconv.deriv_le_slope hdp hDp (by linarith) (hu d hdp).differentiableAt
  have hL := hconv.slope_le_deriv hDm hdm (by linarith) (hu (-d) hdm).differentiableAt
  rw [(hu d hdp).deriv] at hR
  rw [(hu (-d) hdm).deriv] at hL
  rw [slope_def_field,show 2*d-d = d by ring] at hR
  rw [slope_def_field,show -d-(-2*d) = d by ring] at hL
  have hnumR : u (2*d)-u d ≤ 2*M := by
    linarith [(abs_le.mp (hb d hdp)).1,(abs_le.mp (hb (2*d) hDp)).2]
  have hnumL : -2*M ≤ u (-d)-u (-2*d) := by
    linarith [(abs_le.mp (hb (-d) hdm)).1,(abs_le.mp (hb (-2*d) hDm)).2]
  have hR' : u₁ d ≤ (2*M)/d := hR.trans (div_le_div_of_nonneg_right hnumR hd.le)
  have hL' : (-2*M)/d ≤ u₁ (-d) := (div_le_div_of_nonneg_right hnumL hd.le).trans hL
  have hi : -d ≤ d := by linarith
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hu₁ t (by
      rw [uIcc_of_le hi] at ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩))
    ((by simpa only [uIcc_of_le hi] using hu₂ : ContinuousOn u₂ (uIcc (-d) d)).intervalIntegrable)
  rw [he]
  exact (sub_le_sub hR' hL').trans_eq (by ring)

#print axioms strip_convex_curvature_mass
end ExtendedHarper
