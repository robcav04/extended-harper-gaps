import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import ExtendedHarper.JMLargeShiftLyapunov

/-! The convex-slope inference in the real-phase argument of Jitomirskaya–Marx.
Quantised acceleration and the spectral obstruction are hypotheses of this file. Both
asymptotic ends are used, so no evenness hypothesis is needed. -/

noncomputable section

namespace ExtendedHarper
open Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

/-- Local quantization of the right derivative in units of the first
Fourier harmonic slope. -/
def JMLocalIntegerAcceleration (f : ℝ → ℝ) (step : ℝ) : Prop :=
  ∀ᶠ x in 𝓝[≠] 0, ∃ k : ℤ, derivWithin f (Ioi x) x = (k : ℝ)*step

/-- Affineness of the exponent on a neighborhood of the real phase. -/
def JMRegularAtZero (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, f =ᶠ[𝓝 0] fun x => a*x+b

/-- The right derivative of a convex function on the line is a global
supporting slope, including comparison with points to its left. -/
theorem jm_convex_right_support {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (x z : ℝ) :
    f x + derivWithin f (Ioi x) x*(z-x) ≤ f z := by
  have hx : x ∈ interior (univ : Set ℝ) := by simp
  rcases lt_trichotomy x z with h|h|h
  · have hs := hf.rightDeriv_le_slope_of_mem_interior hx (mem_univ z) h
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · subst z
    simp
  · have hl := hf.slope_le_leftDeriv_of_mem_interior (mem_univ z) hx h
    have hr := hf.leftDeriv_le_rightDeriv_of_mem_interior hx
    have hs := hl.trans hr
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith

private theorem jm_slope_tendsto {f : ℝ → ℝ} {step asym : ℝ}
    (h : Tendsto (fun y : ℝ => f y-step*y) atTop (𝓝 asym)) (x : ℝ) :
    Tendsto (slope f x) atTop (𝓝 step) := by
  have hden : Tendsto (fun y : ℝ => y-x) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b+x)] with y hy
    exact (le_sub_iff_add_le).mpr hy
  have hnum := h.add_const (step*x-f x)
  have hq := (hnum.div_atTop hden).const_add step
  have hq' : Tendsto (fun y : ℝ => step+(f y-step*y+(step*x-f x))/(y-x))
      atTop (𝓝 step) := by simpa only [add_zero] using hq
  apply hq'.congr'
  filter_upwards [eventually_gt_atTop x] with y hy
  rw [slope_def_field]
  field_simp [sub_ne_zero.mpr hy.ne']
  ring

/-- The intercept of the positive tail is a global lower bound at zero. -/
theorem jm_asymptote_le_center {f : ℝ → ℝ} {step asym : ℝ}
    (hf : ConvexOn ℝ univ f)
    (h : Tendsto (fun y : ℝ => f y-step*y) atTop (𝓝 asym)) :
    asym ≤ f 0 := by
  have hsec (t : ℝ) (ht : 0 < t) : slope f 0 t ≤ step := by
    apply ge_of_tendsto (jm_slope_tendsto h 0)
    filter_upwards [eventually_gt_atTop t] with y hy
    simp only [slope_def_field]
    exact hf.secant_mono (mem_univ 0) (mem_univ t) (mem_univ y)
      ht.ne' (ht.trans hy).ne' hy.le
  apply le_of_tendsto h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs := hsec t ht
  rw [slope_def_field, sub_zero] at hs
  have hs' := (div_le_iff₀ ht).mp hs
  linarith

private theorem jm_tail_blocks_slope {f : ℝ → ℝ} {step asym : ℝ}
    (hpos : Tendsto (fun y : ℝ => f y-step*y) atTop (𝓝 asym))
    (hneg : Tendsto (fun y : ℝ => f (-y)-step*y) atTop (𝓝 asym))
    {x a : ℝ} (hs : ∀ z, f x+a*(z-x) ≤ f z)
    (hp : asym < f x-step*x) (hn : asym < f x+step*x) :
    -step < a ∧ a < step := by
  constructor
  · by_contra! h
    have hc : f x+step*x ≤ asym := by
      apply ge_of_tendsto hneg
      filter_upwards [eventually_ge_atTop (-x)] with y hy
      have hm := mul_nonneg (show 0 ≤ -step-a by linarith) (show 0 ≤ y+x by linarith)
      have hz := hs (-y)
      nlinarith only [hm,hz]
    exact (not_le_of_gt hn) hc
  · by_contra! h
    have hc : f x-step*x ≤ asym := by
      apply ge_of_tendsto hpos
      filter_upwards [eventually_ge_atTop x] with y hy
      have hm := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)
      have hz := hs y
      nlinarith only [hm,hz]
    exact (not_le_of_gt hp) hc

/-- A strict excess over the common intercept forces local constancy: on a
neighborhood of zero the supporting slope lies strictly between the two
extreme harmonic slopes, and the only integer multiple there is zero. -/
theorem jm_strict_excess_locally_constant {f : ℝ → ℝ} {step asym : ℝ}
    (hstep : 0 < step) (hf : ConvexOn ℝ univ f)
    (hpos : Tendsto (fun y : ℝ => f y-step*y) atTop (𝓝 asym))
    (hneg : Tendsto (fun y : ℝ => f (-y)-step*y) atTop (𝓝 asym))
    (hquant : JMLocalIntegerAcceleration f step) (hex : asym < f 0) :
    f =ᶠ[𝓝 0] fun _ => f 0 := by
  have hc : Continuous f := continuousOn_univ.mp (by simpa using hf.continuousOn_interior)
  have hminus : Continuous (fun x : ℝ => f x-step*x) := hc.sub (continuous_const.mul continuous_id)
  have hplus : Continuous (fun x : ℝ => f x+step*x) := hc.add (continuous_const.mul continuous_id)
  have hm : ∀ᶠ x : ℝ in 𝓝 0, asym < f x-step*x := by
    apply hminus.continuousAt.eventually
    apply Ioi_mem_nhds
    simpa using hex
  have hp : ∀ᶠ x : ℝ in 𝓝 0, asym < f x+step*x := by
    apply hplus.continuousAt.eventually
    apply Ioi_mem_nhds
    simpa using hex
  have hmin : ∀ᶠ x : ℝ in 𝓝[≠] 0, ∀ z : ℝ, f x ≤ f z := by
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds, hp.filter_mono nhdsWithin_le_nhds, hquant] with x hmx hpx hqx
    obtain ⟨k,hk⟩ := hqx
    have hs := jm_convex_right_support hf x
    have hlim := jm_tail_blocks_slope hpos hneg hs hmx hpx
    rw [hk] at hlim
    have hlo : (-1 : ℝ) < k := by
      apply (mul_lt_mul_iff_of_pos_right hstep).mp
      simpa only [neg_one_mul] using hlim.1
    have hhi : (k : ℝ) < 1 := by
      apply (mul_lt_mul_iff_of_pos_right hstep).mp
      simpa only [one_mul] using hlim.2
    have hki : k = 0 := by
      have h₁ : (-1 : ℤ) < k := by exact_mod_cast hlo
      have h₂ : k < 1 := by exact_mod_cast hhi
      omega
    simpa only [hk, hki, Int.cast_zero, zero_mul, add_zero] using hs
  have h0 (z : ℝ) : f 0 ≤ f z := by
    apply le_of_tendsto (hc.continuousAt.continuousWithinAt (s := ({0} : Set ℝ)ᶜ))
    exact hmin.mono (fun _ hx => hx z)
  have heq : ∀ᶠ x in 𝓝[≠] 0, f x = f 0 := hmin.mono (fun x hx => le_antisymm (hx 0) (h0 x))
  rw [eventually_nhdsWithin_iff] at heq
  filter_upwards [heq] with x hx
  by_cases ex : x = 0
  · simp [ex]
  · exact hx ex

/-- The real-phase extrapolation step of Jitomirskaya–Marx, from two spectral
hypotheses: the divided exponent is nonnegative, and a spectral energy with positive
divided exponent is not regular. -/
theorem jm_center_eq_max_of_obstruction {f : ℝ → ℝ} {step asym bondMean : ℝ}
    (hstep : 0 < step) (hf : ConvexOn ℝ univ f)
    (hpos : Tendsto (fun y : ℝ => f y-step*y) atTop (𝓝 asym))
    (hneg : Tendsto (fun y : ℝ => f (-y)-step*y) atTop (𝓝 asym))
    (hquant : JMLocalIntegerAcceleration f step)
    (hdiv_nonneg : 0 ≤ f 0-bondMean)
    (hspectral : 0 < f 0-bondMean → ¬ JMRegularAtZero f) :
    f 0 = max bondMean asym := by
  apply le_antisymm _ (max_le (sub_nonneg.mp hdiv_nonneg) (jm_asymptote_le_center hf hpos))
  by_contra! hx
  have ha := (le_max_right bondMean asym).trans_lt hx
  have hb := (le_max_left bondMean asym).trans_lt hx
  apply hspectral (sub_pos.mpr hb)
  refine ⟨0, f 0, ?_⟩
  simpa only [zero_mul, zero_add] using
    jm_strict_excess_locally_constant hstep hf hpos hneg hquant ha

/-- The slope inference applied to the undivided extended Harper exponent and its
large-shift tails. Quantisation, convexity and the spectral implication are hypotheses
at the point of application. -/
theorem jmShiftLyapunov_real_of_obstruction (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hβ : Irrational β) (hprod : ℓ₁*ℓ₃ ≠ 0) (bondMean : ℝ)
    (hconv : ConvexOn ℝ univ (jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E))
    (hquant : JMLocalIntegerAcceleration (jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E)
      (2*Real.pi))
    (hdiv_nonneg : 0 ≤ jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E 0-bondMean)
    (hspectral : 0 < jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E 0-bondMean →
      ¬ JMRegularAtZero (jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E)) :
    jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E 0 =
      max bondMean (Real.log ‖((1+jmDiscriminantRoot ℓ₁ ℓ₃)/2 : ℂ)‖) :=
  jm_center_eq_max_of_obstruction (by positivity) hconv
    (jmShiftLyapunov_sub_tendsto ℓ₁ ℓ₂ ℓ₃ β E hβ hprod)
    (jmShiftLyapunov_neg_sub_tendsto ℓ₁ ℓ₂ ℓ₃ β E hβ hprod)
    hquant hdiv_nonneg hspectral

private def jmRegularityBase (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) : TransferMatrix :=
  jmTransfer ℓ₁ ℓ₂ ℓ₃ β E (z/(PhasePeriod : ℂ))

private theorem jmRegularity_period_ne : (PhasePeriod : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (phasePeriod_pos.out.ne')

private theorem jmRegularity_reduced_at_base (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E 1 (z/(PhasePeriod : ℂ)) =
      Complex.exp (z*Complex.I) • jmRegularityBase ℓ₁ ℓ₂ ℓ₃ β E z := by
  have he : jmDamping 0 = 1 := by simp [jmDamping]
  have h := jmReducedFamily_at_damping ℓ₁ ℓ₂ ℓ₃ β E 0 (z/(PhasePeriod : ℂ))
  change jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E (jmDamping 0 : ℂ) (z/(PhasePeriod : ℂ)) =
    Complex.exp (2*(Real.pi : ℂ)*Complex.I*(z/(PhasePeriod : ℂ))) •
      ((jmDamping 0 : ℂ) • jmTransfer ℓ₁ ℓ₂ ℓ₃ β E
        (z/(PhasePeriod : ℂ)+((0 : ℝ) : ℂ)*Complex.I)) at h
  have hz : 2*(Real.pi : ℂ)*Complex.I*(z/(PhasePeriod : ℂ)) = z*Complex.I := by
    simp only [PhasePeriod, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  simpa only [he, hz, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
    one_smul, jmRegularityBase] using h

private theorem jmRegularity_base_eq (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    jmRegularityBase ℓ₁ ℓ₂ ℓ₃ β E z =
      (Complex.exp (z*Complex.I))⁻¹ •
        jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E 1 (z/(PhasePeriod : ℂ)) := by
  rw [jmRegularity_reduced_at_base, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]

private theorem jmRegularityBase_entire (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) :
    AnalyticOnNhd ℂ (jmRegularityBase ℓ₁ ℓ₂ ℓ₃ β E) univ := by
  intro z _
  rw [show jmRegularityBase ℓ₁ ℓ₂ ℓ₃ β E = _ from
    funext (jmRegularity_base_eq ℓ₁ ℓ₂ ℓ₃ β E)]
  have h : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w*Complex.I)) z := by fun_prop
  exact (h.inv (Complex.exp_ne_zero _)).smul
    ((jmReducedFamily_entire ℓ₁ ℓ₂ ℓ₃ β E 1 _ (mem_univ _)).comp
      (show AnalyticAt ℂ (fun w : ℂ => w/(PhasePeriod : ℂ)) z by fun_prop))

private theorem jmRegularityBase_periodic (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    jmRegularityBase ℓ₁ ℓ₂ ℓ₃ β E (z+(PhasePeriod : ℂ)) =
      jmRegularityBase ℓ₁ ℓ₂ ℓ₃ β E z := by
  rw [jmRegularity_base_eq, jmRegularity_base_eq, add_div, div_self jmRegularity_period_ne,
    jmReducedFamily_periodic, add_mul, Complex.exp_add]
  simp [PhasePeriod, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]

private theorem jmRegularityBase_det_exists (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (h : ℓ₁*ℓ₃ ≠ 0) :
    ∃ z : ℂ, (jmRegularityBase ℓ₁ ℓ₂ ℓ₃ β E z).det ≠ 0 := by
  have he := congrArg (fun p : Polynomial ℂ => p.eval 0)
    (jmLeadingPlus_charpoly ℓ₁ ℓ₃ β)
  rw [Matrix.eval_charpoly] at he
  simp at he
  rw [Matrix.det_neg, Fintype.card_fin] at he
  norm_num at he
  have hm : Continuous (fun q : ℂ => (q,(0:ℂ))) := continuous_id.prodMk continuous_const
  have hc : Continuous (fun q : ℂ => jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E q 0) := by
    exact (jmReducedFamily_joint_continuous ℓ₁ ℓ₂ ℓ₃ β E).comp hm
  have hentry (i j : Fin 2) : Continuous (fun q : ℂ => jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E q 0 i j) := by
    let L : TransferMatrix →ₗ[ℂ] ℂ :=
      ⟨⟨fun M => M i j, fun P Q => rfl⟩, fun c P => rfl⟩
    exact L.continuous_of_finiteDimensional.comp hc
  have hd : Continuous (fun q : ℂ => (jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E q 0).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hne : ∀ᶠ q : ℂ in 𝓝 0, (jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E q 0).det ≠ 0 := by
    apply hd.continuousAt.eventually (isOpen_ne.mem_nhds ?_)
    change (jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E 0 0).det ≠ 0
    rw [jmReducedFamily_zero, he]
    exact_mod_cast h
  have ht : Tendsto (fun y : ℝ => (jmDamping y : ℂ)) atTop (𝓝 0) := by
    have hp : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt
    have hh := hp.comp jmDamping_tendsto_zero
    rw [Complex.ofReal_zero] at hh
    exact hh.congr (fun _ => rfl)
  obtain ⟨y,hy⟩ := (ht.eventually hne).exists
  refine ⟨(PhasePeriod : ℂ)*(y : ℂ)*Complex.I, ?_⟩
  intro hf
  have hz : ((PhasePeriod : ℂ)*(y : ℂ)*Complex.I)/(PhasePeriod : ℂ) = (y : ℂ)*Complex.I := by
    field_simp [jmRegularity_period_ne]
  rw [jmRegularityBase, hz] at hf
  rw [jmReducedFamily_at_damping] at hy
  change (Complex.exp (2*(Real.pi : ℂ)*Complex.I*0) • ((jmDamping y : ℂ) •
    jmTransfer ℓ₁ ℓ₂ ℓ₃ β E (0+(y : ℂ)*Complex.I))).det ≠ 0 at hy
  simp only [zero_add, Matrix.det_smul, hf, mul_zero, ne_eq, not_true_eq_false] at hy

private theorem jmRegularityBase_det_strip (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (h : ℓ₁*ℓ₃ ≠ 0)
    {l r : ℝ} (hl : l < 0) (hr : 0 < r) :
    ∃ z ∈ analyticDetStrip l r, (jmRegularityBase ℓ₁ ℓ₂ ℓ₃ β E z).det ≠ 0 := by
  by_contra! hz
  have ha := analyticTransfer_det (jmRegularityBase_entire ℓ₁ ℓ₂ ℓ₃ β E)
  have ho : IsOpen (analyticDetStrip l r) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hmem : (0 : ℂ) ∈ analyticDetStrip l r := by simpa [analyticDetStrip] using And.intro hl hr
  have hF : ∀ᶠ z : ℂ in 𝓝 0, z ∈ analyticDetStrip l r := ho.mem_nhds hmem
  have he : (fun z => (jmRegularityBase ℓ₁ ℓ₂ ℓ₃ β E z).det) =ᶠ[𝓝 0] (fun _ => (0:ℂ)) :=
    hF.mono hz
  have hzero := ha.eq_of_eventuallyEq analyticOnNhd_const he
  obtain ⟨z,hz⟩ := jmRegularityBase_det_exists ℓ₁ ℓ₂ ℓ₃ β E h
  exact hz (congrFun hzero z)

private theorem jmRegularityBase_shift_eq (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    {l r : ℝ} (y : ℝ) (hy : PhasePeriod*y ∈ Ioo l r) :
    analyticShiftLyapunov (l := l) (r := r) (jmRegularityBase ℓ₁ ℓ₂ ℓ₃ β E)
        (PhasePeriod*β) (PhasePeriod*y)
        (fun z _ => jmRegularityBase_periodic ℓ₁ ℓ₂ ℓ₃ β E z) =
      jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E y := by
  have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  simp only [jmShiftLyapunov, analyticShiftLyapunov, dite_eq_left hy, dite_eq_left hzero]
  apply congrArg (fun g : ℕ → ℝ => limUnder atTop g)
  funext n
  apply congrArg (fun A : JacobiCocycle =>
    jacobiCocycleLogMean A ((PhasePeriod*β : ℝ) : AddCircle PhasePeriod) n/(n : ℝ))
  funext φ
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [analyticShiftCircleTransfer_repr, analyticShiftCircleTransfer_repr]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  change jmTransfer ℓ₁ ℓ₂ ℓ₃ β E (((t : ℂ)+(PhasePeriod*y : ℝ)*Complex.I)/(PhasePeriod : ℂ)) =
    jmTransfer ℓ₁ ℓ₂ ℓ₃ β E ((t : ℂ)/(PhasePeriod : ℂ)+(y : ℂ)*Complex.I)
  congr 1
  push_cast
  field_simp [jmRegularity_period_ne]

/-- The exponent in the large-shift asymptotes is convex on the whole imaginary line:
use bounded strips containing the two displacements and the real axis, at the fixed
frequency. -/
theorem jmShiftLyapunov_convex (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (h : ℓ₁*ℓ₃ ≠ 0) :
    ConvexOn ℝ univ (jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let l := min 0 (min (PhasePeriod*x) (PhasePeriod*y)) - 1
  let r := max 0 (max (PhasePeriod*x) (PhasePeriod*y)) + 1
  have hl : l < 0 := by dsimp [l]; linarith [min_le_left (0 : ℝ) (min (PhasePeriod*x) (PhasePeriod*y))]
  have hr : 0 < r := by dsimp [r]; linarith [le_max_left (0 : ℝ) (max (PhasePeriod*x) (PhasePeriod*y))]
  have hx : PhasePeriod*x ∈ Ioo l r := by
    dsimp [l,r]
    exact ⟨by linarith [(min_le_right (0:ℝ) _).trans (min_le_left (PhasePeriod*x) (PhasePeriod*y))],
      by linarith [((le_max_left (PhasePeriod*x) (PhasePeriod*y)).trans (le_max_right (0 : ℝ) _))]⟩
  have hy : PhasePeriod*y ∈ Ioo l r := by
    dsimp [l,r]
    exact ⟨by linarith [(min_le_right (0:ℝ) _).trans (min_le_right (PhasePeriod*x) (PhasePeriod*y))],
      by linarith [((le_max_right (PhasePeriod*x) (PhasePeriod*y)).trans (le_max_right (0 : ℝ) _))]⟩
  have hc := analyticShiftLyapunov_convex
    ((jmRegularityBase_entire ℓ₁ ℓ₂ ℓ₃ β E).mono (subset_univ (analyticDetStrip l r)))
    (jmRegularityBase_det_strip ℓ₁ ℓ₂ ℓ₃ β E h hl hr) (PhasePeriod*β)
    (fun z _ => jmRegularityBase_periodic ℓ₁ ℓ₂ ℓ₃ β E z)
  have hxy := hc.2 hx hy ha hb hab
  have hz := hc.1 hx hy ha hb hab
  have hscale : a • (PhasePeriod*x) + b • (PhasePeriod*y) = PhasePeriod*(a • x+b • y) := by
    simp only [smul_eq_mul]
    ring
  rw [hscale] at hz hxy
  dsimp only at hxy
  rw [jmRegularityBase_shift_eq ℓ₁ ℓ₂ ℓ₃ β E (a • x+b • y) hz,
    jmRegularityBase_shift_eq ℓ₁ ℓ₂ ℓ₃ β E x hx,
    jmRegularityBase_shift_eq ℓ₁ ℓ₂ ℓ₃ β E y hy] at hxy
  exact hxy

/-- Checked scalar reduction at a real spectral energy: only the claimed
local acceleration and spectral obstruction (and divided nonnegativity)
remain explicit hypotheses, not the continuous convex-shift argument. -/
theorem jmShiftLyapunov_real_reduction (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hβ : Irrational β) (hprod : ℓ₁*ℓ₃ ≠ 0) (bondMean : ℝ)
    (hquant : JMLocalIntegerAcceleration (jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E)
      (2*Real.pi))
    (hdiv_nonneg : 0 ≤ jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E 0-bondMean)
    (hspectral : 0 < jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E 0-bondMean →
      ¬ JMRegularAtZero (jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E)) :
    jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E 0 =
      max bondMean (Real.log ‖((1+jmDiscriminantRoot ℓ₁ ℓ₃)/2 : ℂ)‖) :=
  jmShiftLyapunov_real_of_obstruction ℓ₁ ℓ₂ ℓ₃ β E hβ hprod bondMean
    (jmShiftLyapunov_convex ℓ₁ ℓ₂ ℓ₃ β E hprod) hquant hdiv_nonneg hspectral

end ExtendedHarper
