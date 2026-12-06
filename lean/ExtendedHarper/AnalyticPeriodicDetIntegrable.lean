import ExtendedHarper.AnalyticDetSquareRoot
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Topology.Compactness.Compact

/-! Isolated zeros, zero-free displaced circles and integrable determinant
logarithms for periodic holomorphic functions (the analytic inputs to
Jitomirskaya–Marx Theorem 2.19). -/

noncomputable section
namespace ExtendedHarper
open Complex Set Filter Topology MeasureTheory
open scoped Interval

private theorem coordStrip_isPreconnected (l r : ℝ) :
    IsPreconnected (analyticDetStrip l r) :=
  ((convex_halfSpace_im_gt l).inter (convex_halfSpace_im_lt r)).isPreconnected

/-- A non-identically-zero holomorphic function has only finitely many
zeros in each compact subset of the strip. -/
theorem analyticDet_finite_zeros_on_compact {l r : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (analyticDetStrip l r))
    (hn : ∃ z ∈ analyticDetStrip l r, f z ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ analyticDetStrip l r) :
    (K ∩ {z | f z = 0}).Finite := by
  have hK' : IsCompact (K ∩ {z | f z = 0}) := by
    apply hK.of_isClosed_subset ?_ inter_subset_left
    exact (hf.continuousOn.mono hsub).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  by_contra hinf
  obtain ⟨z,hz,hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK' Subset.rfl
  have hfreq : ∃ᶠ w in 𝓝[≠] z, f w = 0 := by
    apply frequently_iff_neBot.mpr
    exact hacc.mono (principal_mono.mpr inter_subset_right)
  obtain ⟨a,ha,hfa⟩ := hn
  exact hfa (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (coordStrip_isPreconnected l r) (hsub hz.1) hfreq ha)

/-- Restriction of the periodic function to a horizontal line. -/
theorem analyticDet_horizontal_periodic {l r p γ : ℝ} {f : ℂ → ℂ}
    (hγ : γ ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, f (z+(p : ℂ)) = f z) :
    Function.Periodic (fun t : ℝ => f ((t : ℂ)+(γ : ℂ)*Complex.I)) p := by
  intro t
  change f (((t+p : ℝ) : ℂ)+(γ : ℂ)*Complex.I) = f ((t : ℂ)+(γ : ℂ)*Complex.I)
  rw [Complex.ofReal_add, add_right_comm]
  exact hper _ (by simpa [analyticDetStrip, Complex.mul_im] using hγ)

private theorem analyticDet_horizontal_analytic {l r γ : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (analyticDetStrip l r)) (hγ : γ ∈ Ioo l r) (t : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => f ((u : ℂ)+(γ : ℂ)*Complex.I)) t :=
  (hf _ (by simpa [analyticDetStrip,Complex.mul_im] using hγ)).restrictScalars.comp
    ((Complex.ofRealCLM.analyticAt t).add analyticAt_const)

variable {l r p γ : ℝ} [hp : Fact (0 < p)] {f : ℂ → ℂ}

omit hp in
theorem analyticDet_continuous_horizontal_lift
    (hf : AnalyticOnNhd ℂ f (analyticDetStrip l r))
    (hγ : γ ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, f (z+(p : ℂ)) = f z) :
    Continuous (analyticDet_horizontal_periodic hγ hper).lift := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  have hreal : Continuous (fun t : ℝ => f ((t : ℂ)+(γ : ℂ)*Complex.I)) :=
    continuous_iff_continuousAt.mpr (fun t => (analyticDet_horizontal_analytic hf hγ t).continuousAt)
  change Continuous (fun t : ℝ => (analyticDet_horizontal_periodic hγ hper).lift (t : AddCircle p))
  simpa only [Function.Periodic.lift_coe] using hreal

/-- Log-norm integrability on probability Haar measure holds on any
horizontal circle inside the strip, including circles containing isolated
zeros. The real-meromorphic factorization takes care of the logarithmic
singularity, without a cutoff or lower bound on the determinant. -/
theorem analyticDet_integrable_log_norm_addCircle
    (hf : AnalyticOnNhd ℂ f (analyticDetStrip l r))
    (hγ : γ ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, f (z+(p : ℂ)) = f z) :
    Integrable (fun φ : AddCircle p =>
      Real.log ‖(analyticDet_horizontal_periodic hγ hper).lift φ‖)
      AddCircle.haarAddCircle := by
  let a := (analyticDet_horizontal_periodic hγ hper).lift
  have ha : Continuous a := analyticDet_continuous_horizontal_lift hf hγ hper
  change Integrable (fun φ => Real.log ‖a φ‖) _
  apply (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hp.out)
    ENNReal.ofReal_ne_top).mp
  rw [← AddCircle.volume_eq_smul_haarAddCircle]
  apply ((AddCircle.measurePreserving_mk p 0).integrable_comp
    (Real.measurable_log.comp ha.norm.measurable).aestronglyMeasurable).mp
  have hw : IntervalIntegrable (fun t : ℝ => Real.log ‖f ((t : ℂ)+(γ : ℂ)*Complex.I)‖)
      volume 0 p :=
    (show AnalyticOnNhd ℝ (fun t : ℝ => f ((t : ℂ)+(γ : ℂ)*Complex.I)) [[0,p]] from
      fun t _ => analyticDet_horizontal_analytic hf hγ t).meromorphicOn.intervalIntegrable_log_norm
  simpa only [a,Function.comp_def,Function.Periodic.lift_coe,zero_add,IntegrableOn] using hw.1

/-- The sampled determinant is nonzero almost everywhere in phase. -/
theorem analyticDet_ae_ne_zero_addCircle
    (hf : AnalyticOnNhd ℂ f (analyticDetStrip l r))
    (hn : ∃ z ∈ analyticDetStrip l r, f z ≠ 0)
    (hγ : γ ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, f (z+(p : ℂ)) = f z) :
    ∀ᵐ φ : AddCircle p ∂AddCircle.haarAddCircle,
      (analyticDet_horizontal_periodic hγ hper).lift φ ≠ 0 := by
  let a := (analyticDet_horizontal_periodic hγ hper).lift
  have ha : Continuous a := analyticDet_continuous_horizontal_lift hf hγ hper
  have hA : ∀ᵐ φ : AddCircle p ∂volume, a φ ≠ 0 := by
    let K := Icc (0 : ℝ) p ×ℂ ({γ} : Set ℝ)
    have hsub : K ⊆ analyticDetStrip l r := by
      intro z hz
      have hh : z.im = γ := (Complex.mem_reProdIm.mp hz).2
      simpa [analyticDetStrip, hh] using hγ
    have hF := analyticDet_finite_zeros_on_compact hf hn
      (isCompact_Icc.reProdIm (isCompact_singleton (x := γ))) hsub
    let bad := {t : ℝ | t ∈ Ioc 0 p ∧ f ((t : ℂ)+(γ : ℂ)*Complex.I) = 0}
    have hb : bad.Finite := by
      apply (hF.image Complex.re).subset
      intro t ht
      obtain ⟨⟨ht0,htp⟩, htZ⟩ : t ∈ Ioc (0 : ℝ) p ∧ _ := ht
      refine ⟨(t : ℂ)+(γ : ℂ)*Complex.I,⟨?_,htZ⟩,?_⟩
      · rw [Complex.mem_reProdIm]
        simp [Complex.mul_im, Complex.mul_re, ht0.le, htp]
      · simp [Complex.mul_re]
    rw [← (AddCircle.measurePreserving_mk p 0).map_eq]
    refine (ae_map_iff (AddCircle.measurePreserving_mk p 0).measurable.aemeasurable ?_).mpr ?_
    · exact ((isClosed_singleton (x := (0 : ℂ))).preimage ha).isOpen_compl.measurableSet
    have hnul : ∀ᵐ t : ℝ, t ∉ bad := ae_iff.mpr (by simpa using hb.measure_zero volume)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 (0+p)) measurableSet_Ioc,
      ae_restrict_of_ae (s := Ioc 0 (0+p)) hnul] with t ht hbad
    rw [show a (t : AddCircle p) = _ from Function.Periodic.lift_coe _ _]
    exact fun h => hbad ⟨by simpa only [zero_add] using ht,h⟩
  change ∀ᵐ φ ∂AddCircle.haarAddCircle, a φ ≠ 0
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hA
  exact (Measure.absolutelyContinuous_smul (ENNReal.ofReal_ne_zero_iff.mpr hp.out)).ae_le hA

/-- A nonzero holomorphic periodic function has a zero-free punctured
strip around each horizontal circle. Zeros on that circle are allowed. -/
theorem analyticDet_ne_zero_punctured_strip
    (hf : AnalyticOnNhd ℂ f (analyticDetStrip l r))
    (hn : ∃ z ∈ analyticDetStrip l r, f z ≠ 0)
    (hγ : γ ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, f (z+(p : ℂ)) = f z) :
    ∃ δ > 0, ∀ z : ℂ, 0 < |z.im-γ| → |z.im-γ| < δ → f z ≠ 0 := by
  obtain ⟨hγl,hγr⟩ := hγ
  let ρ := min (γ-l) (r-γ) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρl : l < γ-ρ := by dsimp [ρ]; linarith [min_le_left (γ-l) (r-γ)]
  have hρr : γ+ρ < r := by dsimp [ρ]; linarith [min_le_right (γ-l) (r-γ)]
  let K := Icc (0 : ℝ) p ×ℂ Icc (γ-ρ) (γ+ρ)
  have hsub : K ⊆ analyticDetStrip l r := by
    intro z hz
    obtain ⟨_,hzl,hzr⟩ := Complex.mem_reProdIm.mp hz
    exact ⟨hρl.trans_le hzl,hzr.trans_lt hρr⟩
  have hF := analyticDet_finite_zeros_on_compact hf hn
    (isCompact_Icc.reProdIm isCompact_Icc) hsub
  let heights := Complex.im '' (K ∩ {z | f z = 0}) \ {γ}
  have hclosed : IsClosed heights := ((hF.image Complex.im).sdiff : heights.Finite).isClosed
  have hmem : γ ∈ heightsᶜ := by simp [heights]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl γ hmem
  refine ⟨min ε ρ,lt_min hε hρ,fun z hsep hdist hz => ?_⟩
  have hzdist := hdist.trans_le (min_le_right _ _)
  have hzim : z.im ∈ Icc (γ-ρ) (γ+ρ) := by
    obtain ⟨hh₁,hh₂⟩ := abs_lt.mp hzdist
    exact ⟨by linarith,by linarith⟩
  have hzlr : z.im ∈ Ioo l r := ⟨hρl.trans_le hzim.1,hzim.2.trans_lt hρr⟩
  let u : Ioc (0 : ℝ) (0+p) := AddCircle.equivIoc p 0 (z.re : AddCircle p)
  let w : ℂ := ((u : ℝ) : ℂ)+(z.im : ℂ)*Complex.I
  have hwre : w.re = u := by simp [w,Complex.mul_re]
  have hwim : w.im = z.im := by simp [w,Complex.mul_im]
  have hwK : w ∈ K := by
    rw [Complex.mem_reProdIm,hwre,hwim]
    have hu : (u : ℝ) ∈ Ioc (0 : ℝ) p := by simpa only [zero_add] using u.property
    exact ⟨⟨hu.1.le,hu.2⟩,hzim⟩
  have hweq : f w = f z := by
    let g := (analyticDet_horizontal_periodic hzlr hper).lift
    have hu := AddCircle.coe_equivIoc (p := p) (a := 0) (y := (z.re : AddCircle p))
    have he := congrArg g hu
    have hz' : (z.re : ℂ)+(z.im : ℂ)*Complex.I = z := by
      apply Complex.ext
      · simp
      · simp
    simpa only [g,Function.Periodic.lift_coe,w,u,hz'] using he
  have hin : z.im ∈ heights := by
    change z.im ∈ (Complex.im '' (K ∩ {z | f z = 0})) \ {γ}
    exact ⟨⟨w,⟨hwK,hweq.trans hz⟩,hwim⟩,fun he => (abs_pos.mp hsep) (sub_eq_zero.mpr he)⟩
  have hout := hball (show z.im ∈ Metric.ball γ ε by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hdist.trans_le (min_le_left _ _))
  exact hout hin

#print axioms analyticDet_finite_zeros_on_compact
#print axioms analyticDet_integrable_log_norm_addCircle
#print axioms analyticDet_ae_ne_zero_addCircle
#print axioms analyticDet_ne_zero_punctured_strip
end ExtendedHarper
