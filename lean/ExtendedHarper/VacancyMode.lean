import Mathlib.Analysis.Complex.CauchyIntegral
import ExtendedHarper.PlaneGreenDerivative
import ExtendedHarper.TransverseFourier

/-! Averaging and Cauchy differentiation for the weak vacancy (Corollary A.3). The
estimate uniform in the phase is needed; an estimate on the real interval alone would
not suffice. -/

noncomputable section

namespace ExtendedHarper

open MeasureTheory
open scoped Real

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- Every nonzero integer harmonic vanishes under phase averaging. -/
theorem weakVacancy_integral_harmonic_eq_zero {m : ℤ} (hm : m ≠ 0) :
    (∫ φ, fourier m φ ∂μ₀) = 0 := by
  have h := congrFun (fourierCoeff_fourier (T := PhasePeriod) m) 0
  simpa [fourierCoeff, fourier_zero, Pi.single_eq_of_ne hm.symm] using h

/-- The real part of a nonzero harmonic, i.e. the cosine in the
all-phase Green estimate, vanishes under phase averaging. -/
theorem weakVacancy_integral_cosine_eq_zero {m : ℤ} (hm : m ≠ 0) :
    (∫ φ, (fourier m φ).re ∂μ₀) = 0 := by
  have hi : Integrable (fourier m : AddCircle PhasePeriod → ℂ) μ₀ :=
    (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ φ, RCLike.re (fourier m φ) ∂μ₀) = 0
  rw [integral_re hi, weakVacancy_integral_harmonic_eq_zero hm, map_zero]

/-- A pointwise cosine profile with a uniform additive error
loses its oscillatory coefficient but keeps exactly the same error
bound on taking the phase mean. The parameters can be complex. -/
theorem weakVacancy_average_error {m : ℤ} (hm : m ≠ 0)
    {G : AddCircle PhasePeriod → ℂ} (hG : Integrable G μ₀)
    (A B : ℂ) (M : ℝ)
    (hf : ∀ φ, ‖G φ - (A + B * ((fourier m φ).re : ℂ))‖ ≤ M) :
    ‖(∫ φ, G φ ∂μ₀) - A‖ ≤ M := by
  let W : AddCircle PhasePeriod → ℂ := fun φ =>
    A + B * ((fourier m φ).re : ℂ)
  have hi : Integrable (fun φ => ((fourier m φ).re : ℂ)) μ₀ :=
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (fourier m).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw : Integrable W μ₀ := (integrable_const A).add (hi.const_mul B)
  have hW : ∫ φ, W φ ∂μ₀ = A := by
    simp only [W]
    rw [integral_add (integrable_const A) (hi.const_mul B), integral_const,
      integral_const_mul, integral_complex_ofReal, weakVacancy_integral_cosine_eq_zero hm]
    simp
  rw [← hW, ← integral_sub hG hw]
  simpa using norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall hf : ∀ᵐ φ ∂μ₀, ‖G φ - W φ‖ ≤ M)

/-- Cauchy's estimate for a uniformly bounded complex error on a fixed
disk. Applying this after rescaling by the weak gap width bounds the
derivative in the scaled energy coordinate. -/
theorem weakVacancy_norm_deriv_le {f : ℂ → ℂ} {x : ℂ} {r M : ℝ}
    (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.closedBall x r))
    (hbound : ∀ z ∈ Metric.sphere x r, ‖f z‖ ≤ M) :
    ‖deriv f x‖ ≤ M / r := by
  have hi := hf.deriv_eq_smul_circleIntegral hr
  have h := circleIntegral.norm_integral_le_of_norm_le_const
    (f := fun z : ℂ => (1 / (z - x)^2) • f z) (C := M / r^2) hr.le (fun z hz => by
      have hn : ‖z-x‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [norm_smul, norm_div, norm_one, norm_pow, hn]
      simpa [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_left (hbound z hz) (by positivity : 0 ≤ (r^2)⁻¹))
  rw [hi, norm_smul] at h
  have hn : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    simp [Complex.norm_real]
  rw [hn] at h
  have hpi : 0 < 2 * Real.pi := by positivity
  have hb : 2 * Real.pi * r * (M / r^2) = (2 * Real.pi) * (M/r) := by
    field_simp
  rw [hb] at h
  exact le_of_mul_le_mul_left h hpi

/-- The averaged response has opposite signs at the two half-width
test points. The zero is unique by strict decrease and lies within
`v * M` of the center in scaled coordinates. -/
theorem weakVacancy_zero_of_averaged_profile {G : ℝ → ℝ} {v M : ℝ} (hv : 0 < v)
    (hsmall : M < (1 / 2) / v)
    (hc : ContinuousOn G (Set.Icc (-(1 / 2)) (1 / 2)))
    (hanti : StrictAntiOn G (Set.Icc (-(1 / 2)) (1 / 2)))
    (hG : ∀ x ∈ Set.Icc (-(1 / 2)) (1 / 2),
      |G x + x / (v * Real.sqrt (1-x^2))| ≤ M) :
    ∃! x, x ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧ G x = 0 ∧ |x| ≤ v*M := by
  have hY (x : ℝ) (hx : x ∈ Set.Icc (-(1 / 2)) (1 / 2)) :
      0 < Real.sqrt (1-x^2) ∧ Real.sqrt (1-x^2) ≤ 1 := by
    have ha : |x| ≤ 1 / 2 := abs_le.mpr hx
    have hab : x^2 ≤ (1/2)^2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    refine ⟨Real.sqrt_pos_of_pos (by linarith), ?_⟩
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = 1 := Real.sqrt_one
  have hp : (1/2 : ℝ) ∈ Set.Icc (-(1/2)) (1/2) := by norm_num
  have hn : (-(1/2) : ℝ) ∈ Set.Icc (-(1/2)) (1/2) := by norm_num
  have hlead (x : ℝ) (hx : x ∈ Set.Icc (-(1/2)) (1/2)) :
      |x| / v ≤ |x / (v * Real.sqrt (1-x^2))| := by
    rw [abs_div, abs_of_pos (mul_pos hv (hY x hx).1)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hv (hY x hx).1)
      (by simpa using mul_le_mul_of_nonneg_left (hY x hx).2 hv.le)
  have hpos : G (-(1/2)) > 0 := by
    have h := hlead _ hn
    rw [abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)),
      neg_div, abs_neg, abs_of_pos (div_pos (by norm_num) (mul_pos hv (hY _ hn).1))] at h
    have hb := (abs_le.mp (hG _ hn)).1
    rw [neg_div] at hb
    linarith [hsmall.trans_le h]
  have hneg : G (1/2) < 0 := by
    have h := hlead _ hp
    rw [abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)),
      abs_of_pos (div_pos (by norm_num) (mul_pos hv (hY _ hp).1))] at h
    have hb := (abs_le.mp (hG _ hp)).2
    linarith [hsmall.trans_le h]
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc' (by norm_num : (-(1/2):ℝ) ≤ 1/2) hc
    (show 0 ∈ Set.Icc (G (1/2)) (G (-(1/2))) from ⟨hneg.le, hpos.le⟩)
  have hloc : |x| ≤ v*M := by
    have he := hG x hx
    rw [hzero, zero_add] at he
    have hu := (div_le_iff₀ hv).mp ((hlead x hx).trans he)
    simpa only [mul_comm] using hu
  exact ⟨x, ⟨hx, hzero, hloc⟩, fun z hz =>
    hanti.injOn hz.1 hx (hz.2.1.trans hzero.symm)⟩

/-- Real restriction of the disk estimate: complex differentiability
bounds the derivative of the real-valued error used at the vacancy. -/
theorem weakVacancy_real_derivative_error {f : ℂ → ℂ} {x : ℝ} {r M : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.closedBall (x : ℂ) r))
    (hb : ∀ z ∈ Metric.sphere (x : ℂ) r, ‖f z‖ ≤ M) :
    ∃ d : ℝ, HasDerivAt (fun y : ℝ => (f y).re) d x ∧ |d| ≤ M/r := by
  have hd := hf.differentiableAt (Metric.closedBall_mem_nhds _ hr)
  exact ⟨_, hd.hasDerivAt.real_of_complex,
    (Complex.abs_re_le_norm _).trans (weakVacancy_norm_deriv_le hr hf hb)⟩

/-- The exact derivative of the averaged leading response. -/
theorem weakVacancy_profile_derivative {X v : ℝ} (hX : 0 < 1 - X^2) (hv : 0 < v) :
    HasDerivAt (fun x : ℝ => -x / (v * Real.sqrt (1-x^2)))
      (-1 / (v * Real.sqrt (1-X^2)^3)) X := by
  have hx : HasDerivAt (fun x : ℝ => 1-x^2) (-(2*X)) X := by
    simpa using ((hasDerivAt_id X).pow 2).const_sub 1
  have hy := (Real.hasDerivAt_sqrt hX.ne').comp X hx
  have hY := Real.sqrt_pos_of_pos hX
  have h := (hasDerivAt_id X).neg.div (hy.const_mul v) (mul_ne_zero hv.ne' hY.ne')
  convert h using 1
  · rfl
  · have hs := Real.sq_sqrt hX.le
    simp only [Function.comp_apply, Pi.neg_apply, id_eq]
    field_simp
    linear_combination hs

/-- Differentiation in the scaled energy coordinate introduces exactly
one factor of the weak gap half-width. This is the link between the
Cauchy derivative of the response profile and the vacancy column norm. -/
theorem weakVacancy_scaled_green_derivative {H : PlaneOperator} (hH : IsSelfAdjoint H)
    (Eₛ μ X : ℝ) (hE : ((Eₛ + μ * X : ℝ) : ℂ) ∉ spectrum ℂ H) :
    HasDerivAt (fun x : ℝ => planeRealGreen H (Eₛ + μ * x))
      (-μ * ‖resolvent H ((Eₛ + μ * X : ℝ) : ℂ) origin‖^2) X := by
  have hinner : HasDerivAt (fun x : ℝ => Eₛ + μ * x) μ X := by
    simpa using ((hasDerivAt_id X).const_mul μ).const_add Eₛ
  convert (planeRealGreen_hasDerivAt hH hE).comp X hinner using 1
  · rfl
  · ring

/-- An error bound on the scaled derivative gives the corresponding
relative error on the square of the vacancy column norm. -/
theorem weakVacancy_norm_sq_of_scaled_derivative {H : PlaneOperator} (hH : IsSelfAdjoint H)
    (Eₛ μ X v d M : ℝ) (hv : 0 < v)
    (hE : ((Eₛ + μ * X : ℝ) : ℂ) ∉ spectrum ℂ H)
    (hd : HasDerivAt (fun x : ℝ => planeRealGreen H (Eₛ + μ * x)) d X)
    (hbound : |d + v⁻¹| ≤ M) :
    |v * μ * ‖resolvent H ((Eₛ + μ * X : ℝ) : ℂ) origin‖^2 - 1| ≤ v * M := by
  have he := hd.unique (weakVacancy_scaled_green_derivative hH Eₛ μ X hE)
  have h := mul_le_mul_of_nonneg_left hbound hv.le
  rw [he, ← abs_of_pos hv, ← abs_mul, abs_of_pos hv] at h
  have hh : v * (-μ * ‖resolvent H ((Eₛ + μ * X : ℝ) : ℂ) origin‖^2 + v⁻¹) =
      -(v * μ * ‖resolvent H ((Eₛ + μ * X : ℝ) : ℂ) origin‖^2 - 1) := by
    have h₁ := mul_inv_cancel₀ hv.ne'
    linear_combination h₁
  rwa [hh, abs_neg] at h

end ExtendedHarper
