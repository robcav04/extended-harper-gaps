import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Uniform principal square-root branch used for the complex weak
point-force response and its Cauchy derivative estimate. -/

noncomputable section
namespace ExtendedHarper

open Set

def responseBranch (X : ℂ) : ℂ := Complex.sqrt (1-X^2)

/-- On the whole vertical strip between the two branch points, the
argument of the principal square root is in the right half plane. -/
theorem responseBranch_argument_re (X : ℂ) (a : ℝ)
    (_ha : 0 ≤ a) (hX : |X.re| ≤ a) :
    1-a^2 ≤ (1-X^2).re := by
  have hx : X.re^2 ≤ a^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg X.re) hX 2
  rw [Complex.sub_re, Complex.one_re, pow_two X, Complex.mul_re]
  nlinarith [sq_nonneg X.im]

theorem responseBranch_analytic :
    AnalyticOnNhd ℂ responseBranch {X : ℂ | |X.re| < 1} := by
  apply DifferentiableOn.analyticOnNhd
  · intro X hX
    have hpositive : 0 < (1-X^2 : ℂ).re := by
      exact (show 0 < 1 - |X.re| ^ 2 by nlinarith [(show |X.re| < 1 from hX), abs_nonneg X.re]).trans_le
        (responseBranch_argument_re X |X.re| (abs_nonneg _) le_rfl)
    have hout : DifferentiableAt ℂ Complex.sqrt (1-X^2) :=
      Complex.differentiableAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hpositive))
    have hin : DifferentiableAt ℂ (fun z : ℂ => 1-z^2) X := by fun_prop
    exact (hout.comp X hin).differentiableWithinAt
  · exact isOpen_lt Complex.continuous_re.abs continuous_const

theorem responseBranch_square (X : ℂ) {a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hX : |X.re| ≤ a) :
    X^2 + responseBranch X^2 = 1 := by
  have hpositive : 0 < (1-X^2 : ℂ).re :=
    (show 0 < 1-a^2 by nlinarith).trans_le (responseBranch_argument_re X a ha hX)
  have hn : (1-X^2 : ℂ) ≠ 0 := fun h => hpositive.ne' (by simp [h])
  unfold responseBranch
  rw [sqrt_eq_exp hn, pow_two (Complex.exp (Complex.log (1-X^2)/2)), ← Complex.exp_add,
    show Complex.log (1-X^2)/2+Complex.log (1-X^2)/2 = Complex.log (1-X^2) by ring,
    Complex.exp_log hn]
  ring

/-- On a fixed closed complex rectangle, the branch has uniformly
positive real part, and both amplitudes are uniformly bounded. -/
theorem responseBranch_rectangle (X : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hb : 0 ≤ b)
    (hX : |X.re| ≤ a) (hXi : |X.im| ≤ b) :
    X^2 + responseBranch X^2 = 1 ∧
      0 < Real.sqrt (1-a^2) ∧
      Real.sqrt (1-a^2) ≤ (responseBranch X).re ∧
      ‖X‖ ≤ a+b ∧ ‖responseBranch X‖ ≤ 1+a+b := by
  have hq := responseBranch_square X ha ha₁ hX
  have hpos : 0 < 1-a^2 := by nlinarith
  have hYr : Real.sqrt (1-a^2) ≤ (responseBranch X).re := by
    unfold responseBranch Complex.sqrt
    rw [Complex.cpow_inv_two_re]
    apply Real.sqrt_le_sqrt
    have hre := Complex.re_le_norm (1-X^2)
    linarith [responseBranch_argument_re X a ha hX]
  have hXn : ‖X‖ ≤ a+b := by
    have h : X = (X.re : ℂ)+(X.im : ℂ)*Complex.I := by apply Complex.ext <;> simp
    nth_rw 1 [h]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact add_le_add hX hXi
  have heq : responseBranch X^2 = 1-X^2 := eq_sub_of_add_eq' hq
  have hns : ‖responseBranch X‖^2 ≤ 1+‖X‖^2 := by
    rw [← norm_pow, heq]
    rw [← norm_pow, ← norm_one (α := ℂ)]
    exact norm_sub_le (1 : ℂ) (X^2)
  refine ⟨hq,Real.sqrt_pos.2 hpos,hYr,hXn,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hns, pow_le_pow_left₀ (norm_nonneg X) hXn 2, add_nonneg ha hb]

theorem responseBranch_real (X : ℝ) (hX : |X| < 1) :
    responseBranch (X : ℂ) = (Real.sqrt (1-X^2) : ℂ) := by
  have h : 0 ≤ 1-X^2 := by nlinarith [sq_abs X, abs_nonneg X]
  unfold responseBranch
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.sqrt_of_nonneg (by exact_mod_cast h)]
  rw [Complex.ofReal_re]

/-- One fixed Cauchy radius works about all real points inside a
strictly smaller interval of the response rectangle. -/
theorem responseBranch_rectangle_cauchy {a₀ a b : ℝ}
    (_ha₀ : 0 ≤ a₀) (ha : a₀ < a) (hb : 0 < b) :
    ∃ r > (0 : ℝ), ∀ x : ℝ, |x| ≤ a₀ → ∀ z ∈ Metric.closedBall (x : ℂ) r,
      |z.re| ≤ a ∧ |z.im| ≤ b := by
  let r := min ((a-a₀)/2) b
  have hr : 0 < r := lt_min (half_pos (sub_pos.mpr ha)) hb
  refine ⟨r,hr,fun x hx z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hRe : |z.re-x| ≤ r := by
    have h := Complex.abs_re_le_norm (z-(x : ℂ))
    simpa only [Complex.sub_re, Complex.ofReal_re] using h.trans hz
  have hIm : |z.im| ≤ r := by
    have h := Complex.abs_im_le_norm (z-(x : ℂ))
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h.trans hz
  have h₁ : r ≤ (a-a₀)/2 := min_le_left _ _
  have h₂ : r ≤ b := min_le_right _ _
  have h := abs_add_le (z.re-x) x
  rw [sub_add_cancel] at h
  exact ⟨by linarith,hIm.trans h₂⟩

end ExtendedHarper
