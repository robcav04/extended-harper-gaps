import ExtendedHarper.JMParameterLogMean
import ExtendedHarper.JMRegularProjectorBound

/-! The parameter-disk test data of the rational periodic cocycle:
harmonicity, a common real-part bound, and the exact real-axis test
derivative. The scalar test damping is left explicit. -/

noncomputable section
namespace ExtendedHarper

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- The concrete exponential perturbation in a complex parameter. -/
def jmExpParameter (A W : JacobiCocycle) (t : ℂ) : JacobiCocycle :=
  fun φ => A φ * NormedSpace.exp (t • W φ)

private theorem jmExpParameter_joint_continuous (A W : JacobiCocycle)
    (hA : Continuous A) (hW : Continuous W) :
    Continuous (fun p : ℂ × 𝕋 => jmExpParameter A W p.1 p.2) := by
  have hE : Continuous (NormedSpace.exp : TransferMatrix → TransferMatrix) :=
    continuous_iff_continuousAt.mpr (fun X => (NormedSpace.exp_analytic (𝕂 := ℂ) X).continuousAt)
  exact (hA.comp continuous_snd).mul (hE.comp (continuous_fst.smul (hW.comp continuous_snd)))

private theorem jmExpParameter_period_joint_continuous (A W : JacobiCocycle)
    (hA : Continuous A) (hW : Continuous W) (ω : 𝕋) (q : ℕ) :
    Continuous (fun p : ℂ × 𝕋 =>
      jacobiCocycleProduct (jmExpParameter A W p.1) ω q p.2) := by
  induction q with
  | zero =>
    simpa only [jacobiCocycleProduct] using
      (continuous_const : Continuous (fun _ : ℂ × 𝕋 => (1 : TransferMatrix)))
  | succ n ih =>
    let shift : ℂ × 𝕋 → ℂ × 𝕋 := fun p => (p.1,p.2+n • ω)
    have hs : Continuous shift := continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hj := (jmExpParameter_joint_continuous A W hA hW).comp hs
    have hj' : Continuous (fun p : ℂ × 𝕋 => jmExpParameter A W p.1 (p.2+n • ω)) := hj
    exact hj'.mul ih

private theorem jmExpParameter_period_differentiable (A W : JacobiCocycle)
    (ω : 𝕋) (q : ℕ) (φ : 𝕋) :
    Differentiable ℂ (fun t => jacobiCocycleProduct (jmExpParameter A W t) ω q φ) := by
  induction q with
  | zero =>
    simpa only [jacobiCocycleProduct] using
      (differentiable_const (c := (1 : TransferMatrix)))
  | succ n ih =>
    have hd : Differentiable ℂ (fun t : ℂ => t • W (φ+n • ω)) :=
      differentiable_id.smul_const _
    have he : Differentiable ℂ (fun t : ℂ => NormedSpace.exp (t • W (φ+n • ω))) :=
      fun t => (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp t (hd t)
    have hA' : Differentiable ℂ (fun _ : ℂ => A (φ+n • ω)) := differentiable_const _
    exact (hA'.mul he).mul ih

private def jmParameterTrace : TransferMatrix →L[ℂ] ℂ :=
  let l : TransferMatrix →ₗ[ℂ] ℂ :=
    ⟨⟨Matrix.trace,Matrix.trace_add⟩, fun c X => Matrix.trace_smul c X⟩
  ⟨l,l.continuous_of_finiteDimensional⟩

/-- At a single rational period no domination hypothesis is needed for this variation:
analytic differentiation under Haar averaging, then cyclic elimination along the orbit,
gives the derivative of the test. -/
theorem jmExpParameter_hasDerivAt
    (A W : JacobiCocycle) (ω : 𝕋) (q : ℕ) (hq : 0 < q) (hω : q • ω = 0)
    (hA : Continuous A) (hW : Continuous W)
    (hdet : ∀ φ, (A φ).det = 1) (hWtrace : ∀ φ, (W φ).trace = 0)
    {R : ℝ} (hR : 0 < R)
    (hsep : ∀ t ∈ ball (0 : ℂ) R, ∀ φ,
      2 < ‖(jacobiCocycleProduct (jmExpParameter A W t) ω q φ).trace‖) :
    HasDerivAt (fun t : ℝ => cocycleLyapunov (jmExpParameter A W (t : ℂ)) ω)
      (∫ φ, ((jmPeriodExpandingProjector A ω q φ * W φ).trace).re ∂μ₀) 0 := by
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  let T (t : ℂ) (φ : 𝕋) := (jacobiCocycleProduct (jmExpParameter A W t) ω q φ).trace
  have hTc : Continuous (fun p : ℂ × 𝕋 => T p.1 p.2) :=
    jmParameterTrace.continuous.comp (jmExpParameter_period_joint_continuous A W hA hW ω q)
  have hTd : ∀ φ, Differentiable ℂ (fun t => T t φ) :=
    fun φ => jmParameterTrace.differentiable.comp (jmExpParameter_period_differentiable A W ω q φ)
  have hzero : jmExpParameter A W 0 = A := by
    funext φ
    simp [jmExpParameter]
  have hsep₀ (φ : 𝕋) : 2 < ‖(jacobiCocycleProduct A ω q φ).trace‖ := by
    have hs := hsep 0 (mem_ball_self hR) φ
    rwa [hzero] at hs
  have hunit (φ : 𝕋) : IsUnit (A φ).det := by simp [hdet]
  obtain ⟨r,hr,hsub,G,_,heq,hD⟩ :=
    jmParameter_normalizedLogMean_derivative q T _ isOpen_ball hTc.continuousOn
      (fun φ => (hTd φ).differentiableOn) hsep 0 (mem_ball_self hR)
  let ℓ (t : ℂ) (φ : 𝕋) := jmTraceExpandingRoot (T t φ)
  let g (φ : 𝕋) := ((jmPeriodExpandingProjector A ω q φ * W φ).trace).re
  have hratio (φ : 𝕋) :
      deriv (fun t => ℓ t φ) 0 / ℓ 0 φ =
        ∑ j ∈ Finset.range q, (jmPeriodExpandingProjector A ω q (φ+j • ω) * W (φ+j • ω)).trace := by
    have h := jmPeriod_expandingRoot_hasDerivAt_exp A W ω hunit hWtrace q hω φ (hsep₀ φ)
    change HasDerivAt (fun t => ℓ t φ) _ 0 at h
    rw [h.deriv]
    have hn : ℓ 0 φ ≠ 0 := by
      have hn' := (jmTraceExpandingRoot_spec (hsep₀ φ)).1
      change ℓ 0 φ = _ → False
      have hℓ₀ : ℓ 0 φ = jmTraceExpandingRoot (jacobiCocycleProduct A ω q φ).trace := by
        dsimp only [ℓ,T]
        rw [hzero]
      rw [hℓ₀]
      exact norm_pos_iff.mp (zero_lt_one.trans hn')
    have hℓ₀ : ℓ 0 φ = jmTraceExpandingRoot (jacobiCocycleProduct A ω q φ).trace := by
      dsimp only [ℓ,T]
      rw [hzero]
    rw [← hℓ₀,mul_comm, mul_div_cancel_right₀ _ hn]
  have hPc : Continuous (jmPeriodExpandingProjector A ω q) := by
    let B := jacobiCocycleProduct A ω q
    let r (φ : 𝕋) := jmTraceExpandingRoot (B φ).trace
    have hB : Continuous B := continuous_jacobiCocycleProduct hA ω q
    have hrc : Continuous r := continuous_iff_continuousAt.mpr fun φ => by
      change ContinuousAt (jmTraceExpandingRoot ∘ (jmParameterTrace ∘ B)) φ
      exact ContinuousAt.comp (f := jmParameterTrace ∘ B) (g := jmTraceExpandingRoot)
        (jmTraceExpandingRoot_differentiableAt (hsep₀ φ)).continuousAt
        (jmParameterTrace.continuous.comp hB).continuousAt
    have hrnorm (φ : 𝕋) : 1 < ‖r φ‖ := (jmTraceExpandingRoot_spec (hsep₀ φ)).1
    have hrne (φ : 𝕋) : r φ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hrnorm φ))
    have hdiff (φ : 𝕋) : r φ - (r φ)⁻¹ ≠ 0 := by
      intro he
      have hnorm := congrArg norm (sub_eq_zero.mp he)
      rw [norm_inv] at hnorm
      have hsq : ‖r φ‖ * ‖r φ‖ = 1 := by
        conv_lhs => arg 1; rw [hnorm]
        exact inv_mul_cancel₀ (by linarith [hrnorm φ])
      nlinarith [hrnorm φ]
    have hinv : Continuous (fun φ => (r φ)⁻¹) := hrc.inv₀ hrne
    exact ((hrc.sub hinv).inv₀ hdiff).smul (hB.sub (hinv.smul continuous_const))
  have hg : Integrable g μ₀ := by
    have hgc : Continuous g :=
      Complex.continuous_re.comp (jmParameterTrace.continuous.comp (hPc.mul hW))
    exact hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD0 := hD 0 (mem_ball_self hr)
  change HasDerivAt G (((q : ℂ)⁻¹) * ∫ φ, deriv (fun t => ℓ t φ) 0 / ℓ 0 φ ∂μ₀) 0 at hD0
  have hDreal := (show HasDerivAt G _ ((0 : ℝ) : ℂ) from by simpa using hD0).real_of_complex
  have hComplexInt : Integrable (fun φ => deriv (fun t => ℓ t φ) 0 / ℓ 0 φ) μ₀ := by
    simp_rw [hratio]
    apply integrable_finsetSum
    intro j _
    have hc : Continuous (fun φ => (jmPeriodExpandingProjector A ω q (φ+j • ω) * W (φ+j • ω)).trace) :=
      (jmParameterTrace.continuous.comp (hPc.mul hW)).comp (continuous_id.add continuous_const)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpmean :
      (((q : ℂ)⁻¹) * ∫ φ, deriv (fun t => ℓ t φ) 0 / ℓ 0 φ ∂μ₀).re = ∫ φ, g φ ∂μ₀ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change (q : ℝ)⁻¹ * RCLike.re (∫ φ, deriv (fun t => ℓ t φ) 0 / ℓ 0 φ ∂μ₀) = _
    rw [← integral_re hComplexInt]
    simp_rw [hratio]
    simp only [RCLike.re_eq_complex_re, Complex.re_sum]
    exact jm_normalized_orbit_derivative_mean g hg ω q hq
  rw [hpmean] at hDreal
  apply hDreal.congr_of_eventuallyEq
  have hz0 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by simpa only [Complex.ofReal_zero] using mem_ball_self hr
  filter_upwards [Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)) (isOpen_ball.mem_nhds hz0)] with t ht
  have ht' := hsub ht
  have hAc : Continuous (jmExpParameter A W (t : ℂ)) :=
    (jmExpParameter_joint_continuous A W hA hW).comp (continuous_const.prodMk continuous_id)
  have hd (φ : 𝕋) : (jmExpParameter A W (t : ℂ) φ).det = 1 := by
    simp only [jmExpParameter,Matrix.det_mul,hdet,jm_det_exp_trace_zero _ (hWtrace φ),mul_one]
  exact (jmParameter_periodicLyapunov_eq_logMean (jmExpParameter A W) ω q hq hω
    (t : ℂ) hAc hd (hsep _ ht')).trans (heq _ ht).symm

/-- The harmonic-test premises are consequences of the common parameter
disk, a common one-step bound, and genuine trace separation. -/
theorem jmExpParameter_harmonic_test
    (A W : JacobiCocycle) (ω : 𝕋) (q : ℕ) (hq : 0 < q) (hω : q • ω = 0)
    (hA : Continuous A) (hW : Continuous W)
    (hdet : ∀ φ, (A φ).det = 1) (hWtrace : ∀ φ, (W φ).trace = 0)
    (R B : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hsep : ∀ t ∈ ball (0 : ℂ) (2*R), ∀ φ,
      2 < ‖(jacobiCocycleProduct (jmExpParameter A W t) ω q φ).trace‖)
    (hb : ∀ t ∈ closedBall (0 : ℂ) R, ∀ φ, ‖jmExpParameter A W t φ‖ ≤ B) :
    let U := fun t : ℂ => cocycleLyapunov (jmExpParameter A W t) ω
    HarmonicOnNhd U (ball 0 (2*R)) ∧
      (∀ t ∈ closedBall (0 : ℂ) R, |U t| ≤ Real.log B) ∧
      HasDerivAt (fun t : ℝ => U (t : ℂ))
        (∫ φ, ((jmPeriodExpandingProjector A ω q φ * W φ).trace).re ∂μ₀) 0 := by
  dsimp only
  let X := jmExpParameter A W
  have hX (t : ℂ) : Continuous (X t) :=
    (jmExpParameter_joint_continuous A W hA hW).comp (continuous_const.prodMk continuous_id)
  have hd (t : ℂ) (φ : 𝕋) : (X t φ).det = 1 := by
    simp only [X,jmExpParameter,Matrix.det_mul,hdet,jm_det_exp_trace_zero _ (hWtrace φ),mul_one]
  have hTc : Continuous (fun p : ℂ × 𝕋 => (jacobiCocycleProduct (X p.1) ω q p.2).trace) :=
    jmParameterTrace.continuous.comp (jmExpParameter_period_joint_continuous A W hA hW ω q)
  have hTd (φ : 𝕋) :
      Differentiable ℂ (fun t => (jacobiCocycleProduct (X t) ω q φ).trace) :=
    jmParameterTrace.differentiable.comp (jmExpParameter_period_differentiable A W ω q φ)
  refine ⟨jmParameter_periodicLyapunov_harmonic X ω q hq hω _ isOpen_ball
    (fun t _ => hX t) (fun t _ => hd t) hTc.continuousOn
    (fun φ => (hTd φ).differentiableOn) hsep,?_,?_⟩
  · intro t ht
    have hs := hsep t (closedBall_subset_ball (by linarith : R < 2*R) ht)
    rw [jmParameter_periodicLyapunov_eq_logMean X ω q hq hω t (hX t) (hd t) hs]
    rw [abs_of_nonneg (jmParameter_logMean_nonneg q
      (fun w φ => (jacobiCocycleProduct (X w) ω q φ).trace) t hs)]
    exact jmParameter_periodLogMean_le_log (X t) ω q hq (hX t) (hd t) B hB (hb t ht) hs
  · exact jmExpParameter_hasDerivAt A W ω q hq hω hA hW hdet hWtrace (by positivity) hsep

/-- A phase Fourier test multiplied by a real damping scalar has exactly
that scalar in its rational Lyapunov derivative. The hypotheses are the
uniform one-step cap and period-trace separation for the tested disk. -/
theorem jmExpParameter_damped_fourier_test
    (A : JacobiCocycle) (ω : 𝕋) (q : ℕ) (hq : 0 < q) (hω : q • ω = 0)
    (hA : Continuous A) (hdet : ∀ φ, (A φ).det = 1)
    (i : Fin 3) (k : ℤ) (u : ℂ) (κ R B : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hsep : ∀ t ∈ ball (0 : ℂ) (2*R), ∀ φ,
      2 < ‖(jacobiCocycleProduct (jmExpParameter A
        (fun φ => (κ : ℂ) • jmProjectorFourierTest i k u φ) t) ω q φ).trace‖)
    (hb : ∀ t ∈ closedBall (0 : ℂ) R, ∀ φ, ‖jmExpParameter A
      (fun φ => (κ : ℂ) • jmProjectorFourierTest i k u φ) t φ‖ ≤ B) :
    let P := jmPeriodExpandingProjector A ω q
    let U := fun t : ℂ => cocycleLyapunov (jmExpParameter A
      (fun φ => (κ : ℂ) • jmProjectorFourierTest i k u φ) t) ω
    HarmonicOnNhd U (ball 0 (2*R)) ∧
      (∀ t ∈ closedBall (0 : ℂ) R, |U t| ≤ Real.log B) ∧
      HasDerivAt (fun t : ℝ => U (t : ℂ))
        (κ * ∫ φ, ((P φ * jmProjectorFourierTest i k u φ).trace).re ∂μ₀) 0 := by
  let W (φ : 𝕋) := (κ : ℂ) • jmProjectorFourierTest i k u φ
  have hW : Continuous W := by
    unfold W jmProjectorFourierTest
    have hc : Continuous (fun φ : 𝕋 => u * fourier (-k) φ) :=
      continuous_const.mul (fourier (-k)).continuous
    have hmat : Continuous (fun _ : 𝕋 => jmProjectorTestMatrix i) := continuous_const
    exact (hc.smul hmat).const_smul (κ : ℂ)
  have hWtrace (φ : 𝕋) : (W φ).trace = 0 := by
    simp only [W,Matrix.trace_smul,jmProjectorFourierTest_trace_zero,smul_zero]
  obtain ⟨hh,hn,hd⟩ := jmExpParameter_harmonic_test A W ω q hq hω hA hW hdet hWtrace
    R B hR hB hsep hb
  refine ⟨hh,hn,?_⟩
  simp only [W,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,integral_const_mul] at hd
  exact hd

end ExtendedHarper
