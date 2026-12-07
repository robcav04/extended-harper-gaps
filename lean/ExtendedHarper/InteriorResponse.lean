import ExtendedHarper.VacancyMode
import ExtendedHarper.ResponseComplexBranch

/-! The norm of the plane response at every interior scaled energy of the weak gap, not
only at the vacancy (Corollary A.3). -/

noncomputable section
namespace ExtendedHarper

open Filter Set Topology MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

theorem interiorProfile_norm (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (e μ v a₀ a b M r : ℝ) (hv : 0 < v) (ha₀ : 0 ≤ a₀) (haa : a₀ < a) (ha : a < 1)
    (hb : 0 < b) (hr : 0 < r)
    (hball : ∀ x : ℝ, |x| ≤ a₀ → ∀ z ∈ Metric.closedBall (x : ℂ) r,
      |z.re| ≤ a ∧ |z.im| ≤ b)
    (hres : ∀ z : ℂ, |z.re| ≤ a → |z.im| ≤ b →
      (e : ℂ)+(μ : ℂ)*z ∉ spectrum ℂ H)
    (havg : ∀ z : ℂ, |z.re| ≤ a → |z.im| ≤ b →
      ‖originTrace (resolvent H ((e : ℂ)+(μ : ℂ)*z)) -
        (-z/((v : ℂ)*responseBranch z))‖ ≤ M) :
    ∀ X : ℝ, |X| ≤ a₀ →
      let Y := Real.sqrt (1-X^2)
      let E := e+μ*X
      |planeRealGreen H E+X/(v*Y)| ≤ M ∧
      |v*μ*‖resolvent H (E : ℂ) origin‖^2-1/Y^3| ≤ v*(M/r) := by
  intro X hX
  let Y := Real.sqrt (1-X^2)
  let E := e+μ*X
  let G (x : ℝ) := planeRealGreen H (e+μ*x)
  let F (z : ℂ) := originTrace (resolvent H ((e : ℂ)+(μ : ℂ)*z)) +
    z/((v : ℂ)*responseBranch z)
  have hXa : |X| < 1 := (hX.trans_lt haa).trans ha
  have hpos : 0 < 1-X^2 := by nlinarith [sq_abs X,abs_nonneg X]
  have hY : 0 < Y := Real.sqrt_pos.mpr hpos
  have hF_real (x : ℝ) (hx : |x| < 1) :
      (F x).re = G x + x/(v*Real.sqrt (1-x^2)) := by
    unfold F G planeRealGreen
    rw [responseBranch_real x hx, ← Complex.ofReal_mul μ x, ← Complex.ofReal_add e,
      ← Complex.ofReal_mul v, ← Complex.ofReal_div, Complex.add_re, Complex.ofReal_re]
  have hF (z : ℂ) (hz : z ∈ Metric.closedBall (X : ℂ) r) : ‖F z‖ ≤ M := by
    obtain ⟨hzR,hzI⟩ := hball X hX z hz
    simpa only [F,neg_div,sub_neg_eq_add] using havg z hzR hzI
  have hFd : DifferentiableOn ℂ F (Metric.closedBall (X : ℂ) r) := by
    intro z hz
    obtain ⟨hzR,hzI⟩ := hball X hX z hz
    have hzS := hres z hzR hzI
    have hd := spectrum.hasDerivAt_resolvent_const_left (spectrum.notMem_iff.mp hzS)
    have harg : DifferentiableAt ℂ (fun q : ℂ => (e : ℂ)+(μ : ℂ)*q) z := by fun_prop
    have hdi : DifferentiableAt ℂ (fun y : ℂ => originTrace (resolvent H y))
        ((e : ℂ)+(μ : ℂ)*z) := originTrace.differentiableAt.comp _ hd.differentiableAt
    have hbranch := (responseBranch_analytic z (hzR.trans_lt ha)).differentiableAt
    have hR := (responseBranch_rectangle z (ha₀.trans haa.le) ha hb.le hzR hzI)
    have hYn : responseBranch z ≠ 0 := by
      intro he
      have h := hR.2.1.trans_le hR.2.2.1
      rw [he,Complex.zero_re] at h
      exact (lt_irrefl 0) h
    apply DifferentiableAt.differentiableWithinAt
    exact (hdi.comp z harg).add (differentiableAt_id.div
      (hbranch.const_mul (v : ℂ))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne') hYn))
  obtain ⟨k,hk,hkb⟩ := weakVacancy_real_derivative_error hr hFd
    (fun z hz => hF z (Metric.sphere_subset_closedBall hz))
  have hD : HasDerivAt G (k + (-1/(v*Y^3))) X := by
    apply (hk.add (weakVacancy_profile_derivative hpos hv)).congr_of_eventuallyEq
    have hc : ContinuousAt (fun x : ℝ => |x|) X := continuous_abs.continuousAt
    filter_upwards [hc.tendsto (Iio_mem_nhds hXa)] with x hx
    change G x = (F (x : ℂ)).re + -x/(v*Real.sqrt (1-x^2))
    rw [hF_real x hx]
    ring
  have hEX : (E : ℂ) ∉ spectrum ℂ H := by
    have h := hres (X : ℂ)
      (by simpa only [Complex.ofReal_re] using hX.trans haa.le)
      (by simpa only [Complex.ofReal_im,abs_zero] using hb.le)
    simpa only [E,Complex.ofReal_mul,Complex.ofReal_add] using h
  have hdk := hD.unique (weakVacancy_scaled_green_derivative hH e μ X hEX)
  have hid : v*k = -(v*μ*‖resolvent H (E : ℂ) origin‖^2-1/Y^3) := by
    calc
      _ = v*(-μ*‖resolvent H (E : ℂ) origin‖^2 - (-1/(v*Y^3))) := by
        congr 1
        linarith only [hdk]
      _ = _ := by field_simp [hv.ne',hY.ne'] <;> ring
  refine ⟨?_,?_⟩
  · change |G X + X/(v*Y)| ≤ M
    rw [← hF_real X hXa]
    exact (Complex.abs_re_le_norm _).trans (hF _ (Metric.mem_closedBall_self hr.le))
  · change |v*μ*‖resolvent H (E : ℂ) origin‖^2-1/Y^3| ≤ v*(M/r)
    rw [← abs_neg,← hid,abs_mul,abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left hkb hv.le

end ExtendedHarper
