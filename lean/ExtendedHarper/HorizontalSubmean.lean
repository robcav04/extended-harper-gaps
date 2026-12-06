import ExtendedHarper.VerticalSubmeanConvex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Horizontal averaging on a periodic strip preserves the circle
submean inequality. Fubini and real periodic translation reduce
the circle average after the horizontal integration to a function
of the vertical coordinate only. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Complex Metric Set Real

local notation "T" => (2*Real.pi)
local notation "J" => (Icc (0 : ℝ) T)
local notation "ν" => (Measure.restrict (volume : Measure ℝ) J)

def horizontalPhaseMean (U : ℂ → ℝ) (ε : ℝ) : ℝ :=
  T⁻¹ * ∫ t, U ((t : ℂ)+(ε : ℂ)*Complex.I) ∂ν

theorem continuous_horizontalPhaseMean {U : ℂ → ℝ} (hU : Continuous U) :
    Continuous (horizontalPhaseMean U) := by
  unfold horizontalPhaseMean
  apply continuous_const.mul
  exact continuous_parametric_integral_of_continuous
    (f := fun ε t : ℝ => U ((t : ℂ)+(ε : ℂ)*Complex.I)) (by fun_prop) isCompact_Icc

private theorem circleAverage_eq_integral_period (U : ℂ → ℝ) (c : ℂ) (R : ℝ) :
    circleAverage U c R = T⁻¹ * ∫ θ, U (circleMap c R θ) ∂ν := by
  rw [circleAverage,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_Icc_eq_integral_Ioc]

private theorem periodic_integral_real_shift {f : ℝ → ℝ} (hf : Function.Periodic f T) (t : ℝ) :
    (∫ x, f (x+t) ∂ν) = ∫ x, f x ∂ν := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.two_pi_pos.le,← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm T t,hf.intervalIntegral_add_eq t 0,zero_add]

theorem horizontalPhaseMean_submean {U : ℂ → ℝ} (hU : Continuous U)
    (hp : ∀ z : ℂ, U (z+((T : ℝ) : ℂ)) = U z)
    {S : Set ℝ}
    (hs : ∀ z : ℂ, ∀ R > 0, Icc (z.im-R) (z.im+R) ⊆ S → U z ≤ circleAverage U z R)
    (c : ℂ) (R : ℝ) (hR : 0 < R) (hS : Icc (c.im-R) (c.im+R) ⊆ S) :
    horizontalPhaseMean U c.im ≤ circleAverage (fun z => horizontalPhaseMean U z.im) c R := by
  let G (t θ : ℝ) := U (circleMap ((t : ℂ)+(c.im : ℂ)*Complex.I) R θ)
  have hG : Continuous (Function.uncurry G) := by
    unfold G Function.uncurry circleMap
    fun_prop
  have hright : Continuous (fun t => ∫ θ, G t θ ∂ν) :=
    continuous_parametric_integral_of_continuous (f := G) hG isCompact_Icc
  have hin : Integrable (Function.uncurry G) (Measure.prod ν ν) := by
    rw [Measure.prod_restrict]
    exact hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hle :
      (∫ t, U ((t : ℂ)+(c.im : ℂ)*Complex.I) ∂ν) ≤ ∫ t, T⁻¹ * (∫ θ, G t θ ∂ν) ∂ν := by
    apply integral_mono
    · exact (hU.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn.integrableOn_compact isCompact_Icc
    · exact (continuous_const.mul hright).continuousOn.integrableOn_compact isCompact_Icc
    · intro t
      have him : ((t : ℂ)+(c.im : ℂ)*Complex.I).im = c.im := by simp [Complex.mul_im]
      have hh := hs ((t : ℂ)+(c.im : ℂ)*Complex.I) R hR (by rwa [him])
      rwa [circleAverage_eq_integral_period] at hh
  unfold horizontalPhaseMean
  rw [circleAverage_eq_integral_period]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [integral_const_mul, integral_integral_swap hin] at hle
  rw [integral_const_mul]
  refine hle.trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  let b := (R : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)
  have he (t : ℝ) : circleMap ((t : ℂ)+(c.im : ℂ)*Complex.I) R θ =
      ((t+b.re : ℝ) : ℂ)+((circleMap c R θ).im : ℂ)*Complex.I := by
    change (t : ℂ)+(c.im : ℂ)*Complex.I+b = ((t+b.re : ℝ) : ℂ)+((c+b).im : ℂ)*Complex.I
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,mul_one,
      zero_add,add_zero,sub_zero]
  simp_rw [G,he]
  apply periodic_integral_real_shift (f := fun t => U ((t : ℂ)+((circleMap c R θ).im : ℂ)*Complex.I)) _ b.re
  intro t
  change U (((t+T : ℝ) : ℂ)+((circleMap c R θ).im : ℂ)*Complex.I) = _
  rw [Complex.ofReal_add,show (t : ℂ)+((T : ℝ) : ℂ)+((circleMap c R θ).im : ℂ)*Complex.I =
    (t : ℂ)+((circleMap c R θ).im : ℂ)*Complex.I+((T : ℝ) : ℂ) by ring,hp]

theorem convexOn_horizontalPhaseMean {U : ℂ → ℝ} (hU : Continuous U)
    (hp : ∀ z : ℂ, U (z+((T : ℝ) : ℂ)) = U z)
    {S : Set ℝ} (hS : Convex ℝ S)
    (hs : ∀ z : ℂ, ∀ R > 0, Icc (z.im-R) (z.im+R) ⊆ S → U z ≤ circleAverage U z R) :
    ConvexOn ℝ S (horizontalPhaseMean U) :=
  convexOn_of_vertical_circle_submean hS (continuous_horizontalPhaseMean hU)
    (fun c r hr hs' => horizontalPhaseMean_submean hU hp hs c r hr hs')

theorem convex_horizontalPhaseMean_analytic_logNorm_clip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E}
    (hF : AnalyticOnNhd ℂ F univ) (hp : ∀ z : ℂ, F (z+((T : ℝ) : ℂ)) = F z)
    {η : ℝ} (hη : 0 < η) :
    ConvexOn ℝ univ (horizontalPhaseMean (fun z => Real.log (max η ‖F z‖))) := by
  refine convexOn_horizontalPhaseMean ?_ ?_ (convex_univ : Convex ℝ (univ : Set ℝ)) ?_
  · exact (continuous_const.max (continuousOn_univ.mp hF.continuousOn).norm).log
      (fun _ => ((hη.trans_le (le_max_left _ _))).ne')
  · intro z
    rw [hp]
  · intro c r hr _
    exact analytic_logNorm_clip_circle_submean hF hη hr c

#print axioms convexOn_horizontalPhaseMean
#print axioms convex_horizontalPhaseMean_analytic_logNorm_clip
end ExtendedHarper
