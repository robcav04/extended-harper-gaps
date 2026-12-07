import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import ExtendedHarper.JMRegularProjectors

/-! The rational expanding log mean is locally the real part of a
holomorphic scalar in a parameter region of trace separation. -/

noncomputable section
namespace ExtendedHarper

open Filter Set MeasureTheory Metric InnerProductSpace
open scoped Topology Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem jmParameter_slice_continuous {F : ℂ → 𝕋 → ℂ} {U : Set ℂ}
    (hc : ContinuousOn (fun p : ℂ × 𝕋 => F p.1 p.2) (U ×ˢ univ))
    {z : ℂ} (hz : z ∈ U) : Continuous (F z) := by
  rw [← continuousOn_univ]
  exact hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun p _ => ⟨hz,mem_univ _⟩)

/-- Compact phase and local Cauchy bounds justify differentiation under
the integral. The derivative's phase measurability follows by a limit of
measurable divided differences, so it is not an extra hypothesis. -/
theorem jmParameter_integral_hasDerivAt
    (F : ℂ → 𝕋 → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hc : ContinuousOn (fun p : ℂ × 𝕋 => F p.1 p.2) (U ×ˢ univ))
    (hF : ∀ φ, DifferentiableOn ℂ (fun z => F z φ) U)
    (z : ℂ) (hz : z ∈ U) :
    HasDerivAt (fun w => ∫ φ, F w φ ∂μ₀)
      (∫ φ, deriv (fun w => F w φ) z ∂μ₀) z := by
  classical
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  have hUN : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU z hz
  let d := r/3
  have hd : 0 < d := by dsimp [d]; positivity
  have hbig : closedBall z (2*d) ⊆ U := by
    intro z' hz'
    apply hrU
    rw [mem_closedBall] at hz'
    rw [mem_ball]
    dsimp only [d] at hz'
    linarith
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z (2*d)).prod isCompact_univ).exists_bound_of_continuousOn
    (hc.mono (prod_mono hbig (Subset.rfl)))
  let C := max 0 B
  have hC : 0 ≤ C := le_max_left _ _
  have hCB (w : ℂ) (hw : w ∈ closedBall z (2*d)) (φ : 𝕋) : ‖F w φ‖ ≤ C :=
    (hB (w,φ) ⟨hw,mem_univ _⟩).trans (le_max_right _ _)
  have hDer (w : ℂ) (hw : w ∈ U) (φ : 𝕋) :
      HasDerivAt (fun y => F y φ) (deriv (fun y => F y φ) w) w :=
    ((hF φ w hw).differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have hmeas : Measurable (fun φ : 𝕋 => deriv (fun w => F w φ) z) := by
    let Q (w : ℂ) (φ : 𝕋) := if w ∈ U then slope (fun y => F y φ) z w else 0
    have hQ (w : ℂ) : Measurable (Q w) := by
      by_cases hw : w ∈ U
      · have hcw := jmParameter_slice_continuous hc hw
        have hcz := jmParameter_slice_continuous hc hz
        exact (show Continuous (Q w) by
          simp only [Q,ite_eq_left hw,slope_def_field]
          change Continuous (fun φ => (F w - F z) φ / (w-z))
          exact (hcw.sub hcz).div_const (w-z)).measurable
      · simp only [Q,ite_eq_right hw]
        exact measurable_const
    refine measurable_of_tendsto_metrizable' (𝓝[≠] z) hQ (tendsto_pi_nhds.mpr fun φ => ?_)
    have ht := (hDer z hz φ).tendsto_slope
    apply ht.congr'
    filter_upwards [hUN.filter_mono nhdsWithin_le_nhds] with w hw
    simp [Q,hw]
  have hSub : ball z d ⊆ U := by
    intro w hw
    apply hbig
    rw [mem_closedBall]
    exact (mem_ball.mp hw).le.trans (by linarith)
  have hbound (φ : 𝕋) (w : ℂ) (hw : w ∈ ball z d) :
      ‖deriv (fun y => F y φ) w‖ ≤ 2*C/d := by
    have hball : ball w d ⊆ closedBall z (2*d) := by
      intro v hv
      rw [mem_closedBall]
      exact (dist_triangle v w z).trans (by linarith [mem_ball.mp hv,mem_ball.mp hw])
    have hmap : MapsTo (fun y => F y φ) (ball w d) (closedBall (F w φ) (2*C)) := by
      intro v hv
      rw [mem_closedBall,dist_eq_norm]
      have hwb : w ∈ closedBall z (2*d) := hball (mem_ball_self hd)
      exact (norm_sub_le _ _).trans (by linarith [hCB v (hball hv) φ,hCB w hwb φ])
    exact Complex.norm_deriv_le_div_of_mapsTo_ball ((hF φ).mono (hball.trans hbig)) hmap hd
  have hmeasF : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ₀ :=
    hUN.mono fun w hw => (jmParameter_slice_continuous hc hw).aestronglyMeasurable
  have hint : Integrable (F z) μ₀ := (jmParameter_slice_continuous hc hz).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z hd) hmeasF hint hmeas.aestronglyMeasurable
    (Eventually.of_forall hbound) (integrable_const _) (Eventually.of_forall
      (fun φ w hw => hDer w (hSub hw) φ))).2

/-- A continuous phase family of nonzero holomorphic multipliers has a
locally holomorphic log mean. Normalizing each multiplier by its value
at the parameter center avoids requiring any phase-global logarithm. -/
theorem jmParameter_local_logMean
    (L : ℂ → 𝕋 → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hc : ContinuousOn (fun p : ℂ × 𝕋 => L p.1 p.2) (U ×ˢ univ))
    (hL : ∀ φ, DifferentiableOn ℂ (fun z => L z φ) U)
    (hne : ∀ z ∈ U, ∀ φ, L z φ ≠ 0) (z : ℂ) (hz : z ∈ U) :
    ∃ r > 0, ball z r ⊆ U ∧ ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G (ball z r) ∧
      (∀ w ∈ ball z r, (G w).re = ∫ φ, Real.log ‖L w φ‖ ∂μ₀) ∧
      (∀ w ∈ ball z r, HasDerivAt G
        (∫ φ, deriv (fun u => L u φ) w / L w φ ∂μ₀) w) := by
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  let R (p : ℂ × 𝕋) := L p.1 p.2 / L z p.2
  have hzc := jmParameter_slice_continuous hc hz
  have hRc : ContinuousOn R (U ×ˢ (univ : Set 𝕋)) := by
    exact hc.div (hzc.comp continuous_snd).continuousOn (fun p _ => hne z hz p.2)
  have hnear : ∀ᶠ w : ℂ in 𝓝 z, ∀ φ : 𝕋, ‖R (w,φ)-1‖ < 1 := by
    have h0 : ∀ φ ∈ (univ : Set 𝕋),
        ∀ᶠ p : ℂ × 𝕋 in 𝓝 (z,φ), ‖R p-1‖ < 1 := by
      intro φ _
      have hp : (z,φ) ∈ U ×ˢ (univ : Set 𝕋) := ⟨hz,mem_univ _⟩
      have hRp := (hRc (z,φ) hp).continuousAt ((hU.prod isOpen_univ).mem_nhds hp)
      have hv : ‖R (z,φ)-1‖ < 1 := by simp [R,div_self (hne z hz φ)]
      exact ((hRp.sub continuousAt_const).norm).eventually_lt continuousAt_const hv
    simpa only [forall_mem_univ] using isCompact_univ.eventually_forall_of_forall_eventually h0
  have hwU : ∀ᶠ w : ℂ in 𝓝 z, w ∈ U := hU.mem_nhds hz
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hwU.and hnear)
  refine ⟨r,hr,fun w hw => (hball hw).1,?_⟩
  let V := ball z r
  have hslit (p : ℂ × 𝕋) (hp : p ∈ V ×ˢ (univ : Set 𝕋)) : R p ∈ Complex.slitPlane := by
    have hnorm : ‖R p-1‖ < 1 := (hball hp.1).2 p.2
    have he := (Complex.abs_re_le_norm (R p-1)).trans_lt hnorm
    rw [Complex.sub_re,Complex.one_re] at he
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp he).1]))
  let J (w : ℂ) (φ : 𝕋) : ℂ :=
    Complex.log (R (w,φ)) + (Real.log ‖L z φ‖ : ℂ)
  have hconst : Continuous (fun φ : 𝕋 => (Real.log ‖L z φ‖ : ℂ)) := by
    have hlog : Continuous (fun φ : 𝕋 => Real.log ‖L z φ‖) :=
      hzc.norm.log (fun φ => norm_ne_zero_iff.mpr (hne z hz φ))
    exact Complex.continuous_ofReal.comp hlog
  have hjc : ContinuousOn (fun p : ℂ × 𝕋 => J p.1 p.2) (V ×ˢ univ) := by
    apply ContinuousOn.add _ (hconst.comp continuous_snd).continuousOn
    have hLog : ContinuousOn Complex.log Complex.slitPlane := fun w hw =>
      (Complex.differentiableAt_log hw).continuousAt.continuousWithinAt
    exact hLog.comp (hRc.mono (prod_mono (fun w hw => (hball hw).1) Subset.rfl)) hslit
  have hjd (w : ℂ) (hw : w ∈ V) (φ : 𝕋) :
      HasDerivAt (fun u => J u φ) (deriv (fun u => L u φ) w / L w φ) w := by
    have hwU := (hball hw).1
    have hd := ((hL φ w hwU).differentiableAt (hU.mem_nhds hwU)).hasDerivAt
    have hh := ((hd.div_const (L z φ)).clog (hslit (w,φ) ⟨hw,mem_univ _⟩)).add_const
      (Real.log ‖L z φ‖ : ℂ)
    change HasDerivAt (fun u => J u φ)
      (deriv (fun u => L u φ) w / L z φ / (L w φ / L z φ)) w at hh
    rwa [div_div_div_cancel_right₀ (hne z hz φ)] at hh
  have hjd' (φ : 𝕋) : DifferentiableOn ℂ (fun w => J w φ) V :=
    fun w hw => (hjd w hw φ).differentiableAt.differentiableWithinAt
  let G := fun w => ∫ φ, J w φ ∂μ₀
  have hG (w : ℂ) (hw : w ∈ V) : HasDerivAt G
      (∫ φ, deriv (fun u => L u φ) w / L w φ ∂μ₀) w := by
    have h := jmParameter_integral_hasDerivAt J V isOpen_ball hjc hjd' w hw
    change HasDerivAt G _ w at h
    simpa only [(hjd w hw _).deriv] using h
  refine ⟨G, (show DifferentiableOn ℂ G V from
    fun w hw => (hG w hw).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball,
    ?_,hG⟩
  intro w hw
  have hwU := (hball hw).1
  have hInt : Integrable (J w) μ₀ :=
    (jmParameter_slice_continuous hjc hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change RCLike.re (∫ φ, J w φ ∂μ₀) = _
  rw [← integral_re hInt]
  apply integral_congr_ae
  filter_upwards with φ
  change (J w φ).re = _
  simp only [J,R,Complex.add_re,Complex.ofReal_re,Complex.log_re,norm_div]
  rw [Real.log_div (norm_ne_zero_iff.mpr (hne w hwU φ))
    (norm_ne_zero_iff.mpr (hne z hz φ)),sub_add_cancel]

/-- The expanding root is holomorphic throughout any parameter neighbourhood where the
period traces are strictly separated. -/
theorem jmParameter_expandingLogMean
    (T : ℂ → 𝕋 → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hc : ContinuousOn (fun p : ℂ × 𝕋 => T p.1 p.2) (U ×ˢ univ))
    (hT : ∀ φ, DifferentiableOn ℂ (fun z => T z φ) U)
    (hsep : ∀ z ∈ U, ∀ φ, 2 < ‖T z φ‖)
    (z : ℂ) (hz : z ∈ U) :
    ∃ r > 0, ball z r ⊆ U ∧ ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G (ball z r) ∧
      (∀ w ∈ ball z r, (G w).re = ∫ φ, Real.log ‖jmTraceExpandingRoot (T w φ)‖ ∂μ₀) ∧
      (∀ w ∈ ball z r, HasDerivAt G
        (∫ φ, deriv (fun u => jmTraceExpandingRoot (T u φ)) w /
          jmTraceExpandingRoot (T w φ) ∂μ₀) w) := by
  let L (w : ℂ) (φ : 𝕋) := jmTraceExpandingRoot (T w φ)
  have hLc : ContinuousOn (fun p : ℂ × 𝕋 => L p.1 p.2) (U ×ˢ univ) := by
    intro p hp
    have hh := (jmTraceExpandingRoot_differentiableAt (hsep p.1 hp.1 p.2)).continuousAt
    change ContinuousWithinAt (jmTraceExpandingRoot ∘ (fun p : ℂ × 𝕋 => T p.1 p.2)) (U ×ˢ univ) p
    exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × 𝕋 => T p.1 p.2)
      (g := jmTraceExpandingRoot) hh (hc p hp)
  have hLd (φ : 𝕋) : DifferentiableOn ℂ (fun w => L w φ) U := by
    intro w hw
    exact (jmTraceExpandingRoot_differentiableAt (hsep w hw φ)).comp_differentiableWithinAt w (hT φ w hw)
  have hLne (w : ℂ) (hw : w ∈ U) (φ : 𝕋) : L w φ ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans (jmTraceExpandingRoot_spec (hsep w hw φ)).1)
  exact jmParameter_local_logMean L U hU hLc hLd hLne z hz

/-- Normalize the period log modulus by the period, as in the rational
Lyapunov identity. -/
def jmParameter_logMean (q : ℕ) (T : ℂ → 𝕋 → ℂ) (z : ℂ) : ℝ :=
  (q : ℝ)⁻¹ * ∫ φ, Real.log ‖jmTraceExpandingRoot (T z φ)‖ ∂μ₀

/-- Local holomorphic representative of the normalized mean, with its
complex derivative along the expected period-normalized log derivative. -/
theorem jmParameter_normalizedLogMean_derivative
    (q : ℕ) (T : ℂ → 𝕋 → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hc : ContinuousOn (fun p : ℂ × 𝕋 => T p.1 p.2) (U ×ˢ univ))
    (hT : ∀ φ, DifferentiableOn ℂ (fun z => T z φ) U)
    (hsep : ∀ z ∈ U, ∀ φ, 2 < ‖T z φ‖)
    (z : ℂ) (hz : z ∈ U) :
    ∃ r > 0, ball z r ⊆ U ∧ ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G (ball z r) ∧
      (∀ w ∈ ball z r, (G w).re = jmParameter_logMean q T w) ∧
      (∀ w ∈ ball z r, HasDerivAt G
        (((q : ℂ)⁻¹) * ∫ φ, deriv (fun u => jmTraceExpandingRoot (T u φ)) w /
          jmTraceExpandingRoot (T w φ) ∂μ₀) w) := by
  obtain ⟨r,hr,hV,G,hG,heq,hD⟩ := jmParameter_expandingLogMean T U hU hc hT hsep z hz
  refine ⟨r,hr,hV,fun w => ((q : ℂ)⁻¹) * G w,?_,?_,?_⟩
  · intro w hw
    exact analyticAt_const.mul (hG w hw)
  · intro w hw
    rw [jmParameter_logMean,← heq w hw,← Complex.ofReal_natCast,← Complex.ofReal_inv]
    simp [Complex.mul_re]
  · intro w hw
    exact (hD w hw).const_mul _

/-- The normalized expanding log mean is harmonic throughout the open
region of strict period trace separation. -/
theorem jmParameter_logMean_harmonic
    (q : ℕ) (T : ℂ → 𝕋 → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hc : ContinuousOn (fun p : ℂ × 𝕋 => T p.1 p.2) (U ×ˢ univ))
    (hT : ∀ φ, DifferentiableOn ℂ (fun z => T z φ) U)
    (hsep : ∀ z ∈ U, ∀ φ, 2 < ‖T z φ‖) :
    HarmonicOnNhd (jmParameter_logMean q T) U := by
  intro z hz
  obtain ⟨r,hr,_,G,hG,heq,_⟩ := jmParameter_expandingLogMean T U hU hc hT hsep z hz
  let G' (w : ℂ) := ((q : ℂ)⁻¹) * G w
  have hg : AnalyticAt ℂ G' z := analyticAt_const.mul (hG z (mem_ball_self hr))
  have hh : HarmonicAt (fun w => (G' w).re) z := hg.harmonicAt_re
  apply (harmonicAt_congr_nhds (f₂ := fun w => (G' w).re) ?_).mpr hh
  filter_upwards [ball_mem_nhds z hr] with w hw
  rw [jmParameter_logMean,← heq w hw]
  rw [show G' w = ((q : ℂ)⁻¹) * G w from rfl,← Complex.ofReal_natCast,← Complex.ofReal_inv]
  simp [Complex.mul_re]

private theorem jmParameter_product_norm_bound (A : JacobiCocycle) (ω : 𝕋)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ φ, ‖A φ‖ ≤ B) (q : ℕ) (φ : 𝕋) :
    ‖jacobiCocycleProduct A ω q φ‖ ≤ B^q := by
  induction q with
  | zero => simp [jacobiCocycleProduct]
  | succ q ih =>
    rw [jacobiCocycleProduct,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hA _) ih (norm_nonneg _) hB)

/-- The one-step norm cap gives a period-independent upper bound on the
normalized expanding log mean. Determinant one and trace separation
identify it with the period spectral-radius mean. -/
theorem jmParameter_periodLogMean_le_log
    (A : JacobiCocycle) (ω : 𝕋) (q : ℕ) (hq : 0 < q)
    (hAc : Continuous A) (hdet : ∀ φ, (A φ).det = 1)
    (B : ℝ) (hB : 0 < B) (hb : ∀ φ, ‖A φ‖ ≤ B)
    (hsep : ∀ φ, 2 < ‖(jacobiCocycleProduct A ω q φ).trace‖) :
    (q : ℝ)⁻¹ * (∫ φ,
      Real.log ‖jmTraceExpandingRoot (jacobiCocycleProduct A ω q φ).trace‖ ∂μ₀) ≤ Real.log B := by
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  let P := jacobiCocycleProduct A ω q
  let ℓ (φ : 𝕋) := jmTraceExpandingRoot (P φ).trace
  have hp : ∀ φ, 0 < ‖ℓ φ‖ := fun φ => zero_lt_one.trans (jmTraceExpandingRoot_spec (hsep φ)).1
  have hu (φ : 𝕋) : Real.log ‖ℓ φ‖ ≤ (q : ℝ) * Real.log B := by
    rw [← Real.log_pow]
    apply Real.log_le_log (hp φ)
    have hd : (P φ).det = 1 := by rw [jacobiCocycleProduct_det]; simp [hdet]
    have hrad := jmTraceExpandingRoot_norm_eq_spectralRadius (P φ) hd (hsep φ)
    exact hrad.trans_le ((ENNReal.toReal_mono ENNReal.coe_ne_top (spectralRadius_le_nnnorm (P φ))).trans
      (jmParameter_product_norm_bound A ω B hB.le hb q φ))
  have hPc : Continuous P := continuous_jacobiCocycleProduct hAc ω q
  have hTrace : Continuous (Matrix.trace : TransferMatrix → ℂ) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
  have hℓ : Continuous ℓ := continuous_iff_continuousAt.mpr fun φ => by
    change ContinuousAt (jmTraceExpandingRoot ∘ (Matrix.trace ∘ P)) φ
    exact ContinuousAt.comp (f := Matrix.trace ∘ P) (g := jmTraceExpandingRoot)
      (jmTraceExpandingRoot_differentiableAt (hsep φ)).continuousAt (hTrace.comp hPc).continuousAt
  have hi : Integrable (fun φ => Real.log ‖ℓ φ‖) μ₀ :=
    (hℓ.norm.log (fun φ => (hp φ).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu' := integral_mono hi (integrable_const ((q : ℝ) * Real.log B)) hu
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [integral_const,probReal_univ,one_smul] at hu'
  exact (mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr hqR.le)).trans_eq (by
    rw [← mul_assoc,inv_mul_cancel₀ hqR.ne',one_mul])

/-- Strict expansion supplies the lower half of the period-independent
harmonic bound. -/
theorem jmParameter_logMean_nonneg (q : ℕ) (T : ℂ → 𝕋 → ℂ) (z : ℂ)
    (hsep : ∀ φ, 2 < ‖T z φ‖) : 0 ≤ jmParameter_logMean q T z := by
  unfold jmParameter_logMean
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro φ
  exact Real.log_nonneg (jmTraceExpandingRoot_spec (hsep φ)).1.le

/-- At a rational rotation the real normalized log mean is the
cocycle Lyapunov exponent. -/
theorem jmParameter_periodicLyapunov_eq_logMean
    (A : ℂ → JacobiCocycle) (ω : 𝕋) (q : ℕ) (hq : 0 < q) (hω : q • ω = 0)
    (z : ℂ) (hc : Continuous (A z)) (hdet : ∀ φ, (A z φ).det = 1)
    (hsep : ∀ φ, 2 < ‖(jacobiCocycleProduct (A z) ω q φ).trace‖) :
    cocycleLyapunov (A z) ω =
      jmParameter_logMean q (fun w φ => (jacobiCocycleProduct (A w) ω q φ).trace) z := by
  have hD : ∀ᵐ φ ∂μ₀, (A z φ).det ≠ 0 :=
    Eventually.of_forall (fun φ => by simp [hdet φ])
  have hi : Integrable (fun φ => Real.log ‖(A z φ).det‖) μ₀ := by simp [hdet]
  obtain ⟨L,hL⟩ := shiftedCocycle_growth_limit (A z) ω hc hD hi
  rw [cocycleLyapunov,hL.limUnder_eq,periodicJacobiGrowth (A z) ω q hq hω hc hD hi L hL]
  unfold jmParameter_logMean
  congr 1
  apply integral_congr_ae
  filter_upwards with φ
  have hd : (jacobiCocycleProduct (A z) ω q φ).det = 1 := by
    rw [jacobiCocycleProduct_det]
    simp [hdet]
  exact congrArg Real.log (jmTraceExpandingRoot_norm_eq_spectralRadius _ hd (hsep φ)).symm

/-- On an open parameter region with the determinant-one period
trace separated, the rational Lyapunov exponent is harmonic there. -/
theorem jmParameter_periodicLyapunov_harmonic
    (A : ℂ → JacobiCocycle) (ω : 𝕋) (q : ℕ) (hq : 0 < q) (hω : q • ω = 0)
    (U : Set ℂ) (hU : IsOpen U)
    (hc : ∀ z ∈ U, Continuous (A z)) (hdet : ∀ z ∈ U, ∀ φ, (A z φ).det = 1)
    (hTc : ContinuousOn
      (fun p : ℂ × 𝕋 => (jacobiCocycleProduct (A p.1) ω q p.2).trace) (U ×ˢ univ))
    (hTh : ∀ φ, DifferentiableOn ℂ (fun z => (jacobiCocycleProduct (A z) ω q φ).trace) U)
    (hsep : ∀ z ∈ U, ∀ φ, 2 < ‖(jacobiCocycleProduct (A z) ω q φ).trace‖) :
    HarmonicOnNhd (fun z => cocycleLyapunov (A z) ω) U := by
  let T := fun z φ => (jacobiCocycleProduct (A z) ω q φ).trace
  have hh := jmParameter_logMean_harmonic q T U hU hTc hTh hsep
  intro z hz
  apply (harmonicAt_congr_nhds (f₂ := jmParameter_logMean q T) ?_).mpr (hh z hz)
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
  exact hmem.mono fun w hw => jmParameter_periodicLyapunov_eq_logMean A ω q hq hω w
    (hc w hw) (hdet w hw) (hsep w hw)

end ExtendedHarper
