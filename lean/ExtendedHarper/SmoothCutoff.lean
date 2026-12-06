import ExtendedHarper.FermiProjection
import ExtendedHarper.GapEdges
import ExtendedHarper.TraceDerivative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.LocallyConstant.Basic

/-! The smooth cutoff argument in manuscript §2.1: along the straight segment
the derivative of the fixed cutoff vanishes on the spectrum, so (2.2) fixes its trace. -/

noncomputable section

open Set Filter Topology
open scoped ContinuousFunctionalCalculus

namespace ExtendedHarper

local instance cutoffPlaneRealAlgebra : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator

local instance cutoffMagneticClosed (α : ℝ) : IsClosed (magneticAlgebra α : Set PlaneOperator) :=
  (magneticPolynomials α).isClosed_topologicalClosure

local instance cutoffMagneticRealAlgebra (α : ℝ) : NormedAlgebra ℝ (magneticAlgebra α) :=
  NormedAlgebra.restrictScalars ℝ ℂ (magneticAlgebra α)

local instance cutoffMagneticIsometricCFC (α : ℝ) :
    IsometricContinuousFunctionalCalculus ℝ (magneticAlgebra α) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := magneticAlgebra α)

private theorem cutoff_spectrum_permanence (α : ℝ) (A : magneticAlgebra α)
    (hA : IsSelfAdjoint A) :
    spectrum ℝ A = spectrum ℝ (A : PlaneOperator) := by
  have hB : IsSelfAdjoint (A : PlaneOperator) := hA.map (magneticAlgebra α).subtype
  have h := (IsSelfAdjoint.spectrumRestricts (A := magneticAlgebra α) hA).algebraMap_image
  have h' := (IsSelfAdjoint.spectrumRestricts (A := PlaneOperator) hB).algebraMap_image
  have he : (algebraMap ℝ ℂ) '' spectrum ℝ A =
      (algebraMap ℝ ℂ) '' spectrum ℝ (A : PlaneOperator) :=
    h.trans ((magneticAlgebra α).spectrum_eq.trans h'.symm)
  exact Set.image_injective.mpr Complex.ofReal_injective he

/-- Smooth step with its transition strictly inside the linear cutoff window. -/
def smoothCountCutoff (E d : ℝ) (e : ℝ) : ℝ :=
  1 - Real.smoothTransition ((e - (E + d / 3)) / (d / 3))

private theorem smoothCountCutoff_smooth (E d : ℝ) :
    ContDiff ℝ 1 (smoothCountCutoff E d) := by
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by
    fun_prop))

private theorem smoothCountCutoff_eq_one {E d e : ℝ} (hd : 0 < d) (he : e ≤ E + d/3) :
    smoothCountCutoff E d e = 1 := by
  rw [smoothCountCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by positivity)), sub_zero]

private theorem smoothCountCutoff_eq_zero {E d e : ℝ} (hd : 0 < d) (he : E + 2*d/3 ≤ e) :
    smoothCountCutoff E d e = 0 := by
  rw [smoothCountCutoff, Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (by positivity)).mpr (by linarith)), sub_self]

private theorem smooth_cutoff_vals {E e : ℝ} {n : ℕ}
    (he : e ≤ E ∨ 1 ≤ ((n : ℝ) + 1) * (e-E)) :
    smoothCountCutoff E (1 / ((n : ℝ)+1)) e = countCutoff E n e ∧
      deriv (smoothCountCutoff E (1 / ((n : ℝ)+1))) e = 0 := by
  let d : ℝ := 1 / ((n : ℝ)+1)
  change smoothCountCutoff E d e = countCutoff E n e ∧ deriv (smoothCountCutoff E d) e = 0
  have hd : 0 < d := by positivity
  obtain hl | hr := he
  · have hx : e < E+d/3 := by linarith
    rw [smoothCountCutoff_eq_one hd hx.le, countCutoff_eq_one_of_le hl n]
    refine ⟨rfl, ?_⟩
    have hh : smoothCountCutoff E d =ᶠ[𝓝 e] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with z hz
      exact smoothCountCutoff_eq_one hd (le_of_lt hz)
    exact ((hasDerivAt_const e (1 : ℝ)).congr_of_eventuallyEq hh).deriv
  · have hn : 0 < (n : ℝ)+1 := by positivity
    have hr' : d ≤ e-E := (div_le_iff₀ hn).mpr (by rwa [mul_comm])
    have hx : E+2*d/3 < e := by linarith
    rw [smoothCountCutoff_eq_zero hd hx.le, countCutoff_eq_zero_of_mul_ge_one hr]
    refine ⟨rfl, ?_⟩
    have hh : smoothCountCutoff E d =ᶠ[𝓝 e] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      exact smoothCountCutoff_eq_zero hd (le_of_lt hz)
    exact ((hasDerivAt_const e (0 : ℝ)).congr_of_eventuallyEq hh).deriv

private theorem smooth_trace_eq_count (α : ℝ) (A : magneticAlgebra α)
    (hA : IsSelfAdjoint A) (E : ℝ) (n : ℕ) (hg : CutoffGap (A : PlaneOperator) E n) :
    (magneticTraceReal α (cfc (smoothCountCutoff E (1 / ((n : ℝ)+1))) A)).re =
      integratedCount A E := by
  let f := smoothCountCutoff E (1 / ((n : ℝ)+1))
  have hB : IsSelfAdjoint (A : PlaneOperator) := hA.map (magneticAlgebra α).subtype
  have hmap : ((cfc f A : magneticAlgebra α) : PlaneOperator) = cfc f (A : PlaneOperator) :=
    (magneticAlgebra α).subtype.map_cfc f A
      (smoothCountCutoff_smooth _ _).continuous.continuousOn continuous_subtype_val hA hB
  change (originTrace ((cfc f A : magneticAlgebra α) : PlaneOperator)).re = _
  rw [hmap, integratedCount_eq_cutoff_trace _ hB E n hg]
  congr 2
  exact cfc_congr fun e he => (smooth_cutoff_vals (hg e he)).1

set_option maxHeartbeats 1000000 in
/-- The manuscript's C¹ proof of local constancy of the count at a
resolvent energy, with an explicit straight path inside the fixed magnetic algebra. -/
theorem eventually_integratedCount_eq_smooth (α : ℝ) {H₀ : PlaneOperator}
    (hs₀ : IsSelfAdjoint H₀) (hm₀ : H₀ ∈ magneticAlgebra α)
    (E : ℝ) (hE : E ∉ realSpectrum H₀) :
    ∀ᶠ K : PlaneOperator in 𝓝 H₀, IsSelfAdjoint K → K ∈ magneticAlgebra α →
      integratedCount K E = integratedCount H₀ E := by
  obtain ⟨n, hn⟩ := eventually_cutoffGap H₀ hs₀ E hE
  obtain ⟨ε, hε, hg⟩ := Metric.eventually_nhds_iff_ball.mp hn
  filter_upwards [Metric.ball_mem_nhds H₀ hε] with K hK hsK hmK
  let A : magneticAlgebra α := ⟨H₀, hm₀⟩
  let B : magneticAlgebra α := ⟨K, hmK⟩
  let D := B - A
  let path : ℝ → magneticAlgebra α := fun x => A + x • D
  let I : Set ℝ := {x | dist (path x) A < ε}
  let f := smoothCountCutoff E (1 / ((n : ℝ)+1))
  let F : ℝ → ℂ := fun x => magneticTraceReal α (cfc f (path x))
  let M := (‖A‖ + ε) * ‖(1 : magneticAlgebra α)‖
  have hpath (x : ℝ) : HasDerivAt path D x := by
    simpa [path] using ((hasDerivAt_id x).smul_const D).const_add A
  have hI : IsOpen I :=
    isOpen_lt ((fun x => (hpath x).continuousAt) |> continuous_iff_continuousAt.mpr |>.dist continuous_const)
      continuous_const
  have hs (x : ℝ) : IsSelfAdjoint (path x) := by
    have hsa : IsSelfAdjoint A := Subtype.ext hs₀
    have hsb : IsSelfAdjoint B := Subtype.ext hsK
    exact hsa.add ((IsSelfAdjoint.all x).smul (hsb.sub hsa))
  have hgap (x : ℝ) (hx : x ∈ I) : CutoffGap (path x : PlaneOperator) E n := hg (path x : PlaneOperator) hx
  have hspec (x : ℝ) (hx : x ∈ I) : spectrum ℝ (path x) ⊆ Icc (-M) M := by
    have hx' : ‖path x - A‖ < ε := by rwa [show x ∈ I ↔ dist (path x) A < ε from Iff.rfl, dist_eq_norm] at hx
    have hb : ‖path x‖ ≤ ‖A‖ + ε := by
      calc
        ‖path x‖ = ‖(path x - A) + A‖ := by rw [sub_add_cancel]
        _ ≤ ‖path x - A‖ + ‖A‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    intro e he
    have hk := spectrum.subset_closedBall_norm_mul (path x) he
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hk
    exact abs_le.mp (hk.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  have hzero (x : ℝ) (hx : x ∈ I) : HasDerivAt F 0 x := by
    have hf : ContDiff ℝ 1 f := smoothCountCutoff_smooth _ _
    have hz : cfc (deriv f) (path x) = 0 := by
      rw [← cfc_const_zero ℝ (path x)]
      apply cfc_congr
      intro e he
      rw [cutoff_spectrum_permanence α (path x) (hs x)] at he
      exact (smooth_cutoff_vals (hgap x hx e he)).2
    have ht := hasDerivAt_magnetic_trace_cfc_integrated α hI (H := path) (D := fun _ => D)
      (B := ‖D‖) (f := f) (f' := deriv f) hx (fun y _ => hs y) (fun y _ => hpath y)
      continuous_const.continuousOn hspec (fun _ _ => le_rfl) (norm_nonneg D)
      (fun y _ => (hf.differentiable (by simp) y).hasDerivAt)
      (hf.continuous_deriv_one.continuousOn)
    simpa only [F, hz, zero_mul, map_zero] using ht
  have hseg : Icc (0 : ℝ) 1 ⊆ I := by
    intro x hx
    change dist (A + x • D) A < ε
    rw [dist_eq_norm, add_comm A, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1]
    have hd : ‖D‖ < ε := by
      change ‖K - H₀‖ < ε
      simpa only [Metric.mem_ball, dist_eq_norm] using hK
    exact (mul_le_of_le_one_left (norm_nonneg D) hx.2).trans_lt hd
  have hF : F 1 = F 0 := constant_of_has_deriv_right_zero
    (fun x hx => (hzero x (hseg hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hzero x (hseg ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt)
    1 (by simp)
  have h0 : path 0 = A := by simp [path]
  have h1 : path 1 = B := by simp [path, D, add_comm A]
  have hc0 := smooth_trace_eq_count α (path 0) (hs 0) E n (hgap 0 (hseg (by simp)))
  have hc1 := smooth_trace_eq_count α (path 1) (hs 1) E n (hgap 1 (hseg (by simp)))
  change (F 0).re = _ at hc0
  change (F 1).re = _ at hc1
  rw [h0] at hc0
  rw [h1] at hc1
  exact hc1.symm.trans ((congrArg Complex.re hF).trans hc0)

#print axioms eventually_integratedCount_eq_smooth


/-- A moving energy stays at the same count locally along a continuous
hopping path, provided it starts at a resolvent energy. The fixed-cutoff
trace derivative supplies the operator perturbation step. -/
theorem eventually_integratedCount_movingEnergy_eq_smooth {X : Type*} {l : Filter X}
    (α : ℝ) {H : X → PlaneOperator} {H₀ : PlaneOperator}
    (hH : Tendsto H l (𝓝 H₀)) (hs : ∀ᶠ x in l, IsSelfAdjoint (H x))
    (hm : ∀ᶠ x in l, H x ∈ magneticAlgebra α)
    (hs₀ : IsSelfAdjoint H₀) (hm₀ : H₀ ∈ magneticAlgebra α)
    {E : X → ℝ} {E₀ : ℝ} (hE : Tendsto E l (𝓝 E₀))
    (hE₀ : E₀ ∉ realSpectrum H₀) :
    ∀ᶠ x in l, integratedCount (H x) (E x) = integratedCount H₀ E₀ := by
  have hES : E₀ ∉ spectrum ℝ H₀ := by
    rwa [← realSpectrum_eq_real_algebraSpectrum H₀ hs₀]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (spectrum.isClosed H₀).isOpen_compl E₀ hES
  let S := Icc (E₀ - ε/2) (E₀ + ε/2)
  have hsub : spectrum ℝ H₀ ⊆ Sᶜ := by
    intro e he heS
    have hw : e ∈ Metric.ball E₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h := (show e ∈ S from heS)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact hb hw he
  have hne := (upperHemicontinuous_spectrum ℝ PlaneOperator).upperHemicontinuousAt H₀ _
    (isClosed_Icc.isOpen_compl.mem_nhdsSet.mpr hsub)
  have hnE : ∀ᶠ x in l, E x ∈ Ioo (E₀ - ε/2) (E₀ + ε/2) :=
    hE.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hH.eventually (eventually_integratedCount_eq_smooth α hs₀ hm₀ E₀ hE₀),
    hH.eventually hne, hs, hm, hnE] with x hcount hspec hsx hmx hEx
  have hv : ∀ e ∈ S, e ∉ realSpectrum (H x) := by
    intro e he
    rw [realSpectrum_eq_real_algebraSpectrum _ hsx]
    exact fun ht => subset_of_mem_nhdsSet hspec ht he
  refine Eq.trans ?_ (hcount hsx hmx)
  rcases le_total E₀ (E x) with hl | hr
  · exact integratedCount_eq_of_no_spectrum (H x) hsx hl
      fun _ h => hv _ ⟨by linarith [h.1], h.2.trans hEx.2.le⟩
  · exact (integratedCount_eq_of_no_spectrum (H x) hsx hr
      fun _ h => hv _ ⟨hEx.1.le.trans h.1.le, by linarith [h.2]⟩).symm

#print axioms eventually_integratedCount_movingEnergy_eq_smooth


/-- The filling is constant along a connected path of operators and
energies in the resolvent. The path may be an interval subtype. -/
theorem integratedCount_eq_along_resolvent_path {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] (α : ℝ)
    {H : X → PlaneOperator} {E : X → ℝ} (hH : Continuous H) (hE : Continuous E)
    (hs : ∀ x, IsSelfAdjoint (H x)) (hm : ∀ x, H x ∈ magneticAlgebra α)
    (hg : ∀ x, E x ∉ realSpectrum (H x)) (x y : X) :
    integratedCount (H x) (E x) = integratedCount (H y) (E y) := by
  have hc : IsLocallyConstant (fun t => integratedCount (H t) (E t)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      eventually_integratedCount_movingEnergy_eq_smooth α hH.continuousAt
        (Eventually.of_forall hs) (Eventually.of_forall hm) (hs z) (hm z)
        hE.continuousAt (hg z)
  exact hc.apply_eq_of_preconnectedSpace x y

#print axioms integratedCount_eq_along_resolvent_path

end ExtendedHarper
