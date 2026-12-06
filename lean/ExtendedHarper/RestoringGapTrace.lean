import ExtendedHarper.QuadrantResponse
import ExtendedHarper.GapLogPotential
import ExtendedHarper.SmoothCutoff

/-! The fixed smooth logarithmic energy test for (2.2) in manuscript §5. -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace ExtendedHarper
set_option maxHeartbeats 1600000

private def logCutoffCore (E d e : ℝ) : ℝ :=
  d + Real.smoothTransition (((E-e)^2-d)/d)*((E-e)^2-d)

private theorem logCutoffCore_pos {E d : ℝ} (hd : 0 < d) (e : ℝ) :
    0 < logCutoffCore E d e := by
  unfold logCutoffCore
  by_cases hh : 0 ≤ (E-e)^2-d
  · exact add_pos_of_pos_of_nonneg hd (mul_nonneg (Real.smoothTransition.nonneg _) hh)
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) hd.le),
      zero_mul,add_zero]
    exact hd

def smoothLogCutoff (E d e : ℝ) : ℝ :=
  Real.log (logCutoffCore E d e)/2

theorem smoothLogCutoff_smooth {E d : ℝ} (hd : 0 < d) :
    ContDiff ℝ 1 (smoothLogCutoff E d) := by
  have h₁ : ContDiff ℝ 1 (fun e : ℝ => (E-e)^2-d) := by fun_prop
  have h₂ := Real.smoothTransition.contDiff.comp (h₁.div_const d)
  exact ((contDiff_const.add (h₂.mul h₁)).log (fun e => (logCutoffCore_pos hd e).ne')).div_const 2

private theorem logCutoffCore_eq_sq {E d e : ℝ} (hd : 0 < d) (he : 2*d ≤ (E-e)^2) :
    logCutoffCore E d e = (E-e)^2 := by
  rw [logCutoffCore,Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith)),
    one_mul,add_sub_cancel]

theorem smoothLogCutoff_eq_log {E d e : ℝ} (hd : 0 < d) (he : 2*d ≤ (E-e)^2) :
    smoothLogCutoff E d e = Real.log |E-e| := by
  rw [smoothLogCutoff,logCutoffCore_eq_sq hd he,Real.log_pow,Real.log_abs]
  ring

theorem smoothLogCutoff_deriv {E d e : ℝ} (hd : 0 < d) (he : 2*d < (E-e)^2) :
    deriv (smoothLogCutoff E d) e = -(E-e)⁻¹ := by
  have hne : E-e ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by decide : 2 ≠ 0)] at he
    linarith
  have hg : ∀ᶠ y in 𝓝 e, 2*d < (E-y)^2 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun y : ℝ => (E-y)^2))).eventually_mem he
  have hloc : smoothLogCutoff E d =ᶠ[𝓝 e] fun y => Real.log ((E-y)^2)/2 := by
    filter_upwards [hg] with y hy
    simp only [smoothLogCutoff,logCutoffCore_eq_sq hd hy.le]
  have hsq := ((hasDerivAt_id e).const_sub E).pow 2
  have hlog := ((Real.hasDerivAt_log (pow_ne_zero 2 hne)).comp e hsq).div_const 2
  rw [(hlog.congr_of_eventuallyEq hloc).deriv]
  simp only [id_eq]
  norm_num
  field_simp

#print axioms smoothLogCutoff_deriv

local instance gapTracePlaneRealAlgebra : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator

local instance gapTraceMagneticClosed (α : ℝ) : IsClosed (magneticAlgebra α : Set PlaneOperator) :=
  (magneticPolynomials α).isClosed_topologicalClosure

local instance gapTraceMagneticRealAlgebra (α : ℝ) : NormedAlgebra ℝ (magneticAlgebra α) :=
  NormedAlgebra.restrictScalars ℝ ℂ (magneticAlgebra α)

local instance gapTraceMagneticIsometricCFC (α : ℝ) :
    IsometricContinuousFunctionalCalculus ℝ (magneticAlgebra α) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := magneticAlgebra α)

open scoped CompactlySupported ContinuousFunctionalCalculus

private theorem logCutoff_trace_eq (H : PlaneOperator) (hH : IsSelfAdjoint H)
    {E d : ℝ} (hd : 0 < d) (hsep : ∀ e ∈ spectrum ℝ H, 2*d < (E-e)^2) :
    (originTrace (cfc (smoothLogCutoff E d) H)).re = gapLogPotential H hH E := by
  let f := smoothLogCutoff E d
  have hf := (smoothLogCutoff_smooth (E := E) hd).continuous
  let g : C(spectrum ℝ H,ℝ) := ⟨fun e => f e,hf.comp continuous_subtype_val⟩
  let gcc : C_c(spectrum ℝ H,ℝ) := ⟨g,HasCompactSupport.of_compactSpace _⟩
  have hi : gapLogPotential H hH E = ∫ e, gcc e ∂siteMeasure H hH := by
    apply integral_congr_ae
    exact Eventually.of_forall fun e => (smoothLogCutoff_eq_log hd (hsep e e.property).le).symm
  rw [hi,integral_siteMeasure H hH gcc,cfc_apply _ _ hH hf.continuousOn]
  rw [originTrace_eq_inner]
  rfl

private theorem cfc_logCutoff_deriv (H : PlaneOperator) (hH : IsSelfAdjoint H)
    {E d : ℝ} (hd : 0 < d) (hE : (E : ℂ) ∉ spectrum ℂ H)
    (hsep : ∀ e ∈ spectrum ℝ H, 2*d < (E-e)^2) :
    cfc (deriv (smoothLogCutoff E d)) H = -resolvent H (E : ℂ) := by
  let invf := fun t : ℝ => (E-t)⁻¹
  have hcont : ContinuousOn invf (spectrum ℝ H) :=
    (continuous_const.sub continuous_id).continuousOn.inv₀ (fun e he => sub_ne_zero.mpr
      (fun h => real_not_mem_spectrum_of_complex hE ((show E = e from h) ▸ he)))
  have hg : cfc invf H = resolvent H (E : ℂ) := by
    rw [cfc_apply _ _ hH hcont]
    exact cfcHom_gap_inverse H hH hE
  rw [← hg,← cfc_neg invf H]
  exact cfc_congr fun e he => smoothLogCutoff_deriv hd (hsep e he)

theorem jointPlaneResolvent_open (H : ℝ → PlaneOperator) (hH : Continuous H) :
    IsOpen {z : ℝ × ℝ | (z.2 : ℂ) ∉ spectrum ℂ (H z.1)} := by
  have hc : Continuous (fun z : ℝ × ℝ => algebraMap ℂ PlaneOperator (z.2 : ℂ)-H z.1) :=
    (((continuous_algebraMap _ _).comp Complex.continuous_ofReal).comp continuous_snd).sub
      (hH.comp continuous_fst)
  simpa only [Set.preimage_ofPred_eq,← spectrum.notMem_iff] using Units.isOpen.preimage hc

theorem eventually_planeGap_separated {H : ℝ → PlaneOperator} (hH : Continuous H)
    {s E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ (H s)) :
    ∃ d > 0, ∀ᶠ t in 𝓝 s, ∀ e ∈ spectrum ℝ (H t), 2*d < (E-e)^2 := by
  have hm : (s,E) ∈ {z : ℝ × ℝ | (z.2 : ℂ) ∉ spectrum ℂ (H z.1)} := hE
  have hn := (jointPlaneResolvent_open H hH).mem_nhds hm
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r^2/4,by positivity,?_⟩
  filter_upwards [hU] with t ht e he
  have hne : e ∉ Metric.ball E r := fun h =>
    real_not_mem_spectrum_of_complex (hUV (show (t,e) ∈ U ×ˢ V from ⟨ht,hrV h⟩)) he
  have hl : r ≤ |e-E| := by
    simpa [Metric.mem_ball,Real.dist_eq,not_lt] using hne
  have hsq : r^2 ≤ (E-e)^2 := by
    have h := pow_le_pow_left₀ hr.le hl 2
    simpa only [sq_abs, show e-E = -(E-e) by ring,neg_sq] using h
  nlinarith

#print axioms eventually_planeGap_separated

/-- The logarithmic trace derivative at an energy kept fixed in an open
gap. The single cutoff agrees with the logarithm on every nearby spectrum. -/
theorem hasDerivAt_gapLogPotential_path (α : ℝ) {H D : ℝ → PlaneOperator}
    (hH : ∀ t, IsSelfAdjoint (H t))
    (hHm : ∀ t, H t ∈ magneticAlgebra α) (hDm : ∀ t, D t ∈ magneticAlgebra α)
    (hder : ∀ t, HasDerivAt H (D t) t) (hDc : Continuous D)
    {s E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ (H s)) :
    HasDerivAt (fun t => gapLogPotential (H t) (hH t) E)
      (-(originTrace (D s * resolvent (H s) (E : ℂ))).re) s := by
  let h : ℝ → magneticAlgebra α := fun t => ⟨H t,hHm t⟩
  let v : ℝ → magneticAlgebra α := fun t => ⟨D t,hDm t⟩
  have hh (t : ℝ) : IsSelfAdjoint (h t) := Subtype.ext (hH t)
  have hd (t : ℝ) : HasDerivAt h (v t) t := by
    rw [hasDerivAt_iff_tendsto]
    have he := hasDerivAt_iff_tendsto.mp (hder t)
    exact he
  have hhc : Continuous H := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  obtain ⟨d,hd₀,hsep⟩ := eventually_planeGap_separated hhc hE
  let M := ‖H s‖ + 1
  let B := ‖D s‖ + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hboundH : ∀ᶠ t in 𝓝 s, ‖H t‖ < M :=
    (isOpen_lt hhc.norm continuous_const).eventually_mem (by dsimp [M]; linarith)
  have hboundD : ∀ᶠ t in 𝓝 s, ‖D t‖ < B :=
    (isOpen_lt hDc.norm continuous_const).eventually_mem (by dsimp [B]; linarith)
  have hbh : ∀ᶠ t in 𝓝 s, ‖H t‖ < M ∧ ‖D t‖ < B ∧
      ∀ e ∈ spectrum ℝ (H t), 2*d < (E-e)^2 := by
    filter_upwards [hboundH,hboundD,hsep] with t ht hu hw
    exact ⟨ht,hu,hw⟩
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff_ball.mp hbh
  let I := Metric.ball s r
  have hs : s ∈ I := Metric.mem_ball_self hr
  let L := M * ‖(1 : magneticAlgebra α)‖
  have hspec (t : ℝ) (ht : t ∈ I) : spectrum ℝ (h t) ⊆ Icc (-L) L := by
    intro e he
    have hk := spectrum.subset_closedBall_norm_mul (h t) he
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hk
    exact abs_le.mp (hk.trans (mul_le_mul_of_nonneg_right (hrb t ht).1.le (norm_nonneg _)))
  let f := smoothLogCutoff E d
  have hf : ContDiff ℝ 1 f := smoothLogCutoff_smooth hd₀
  have hread (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
      ((cfc g (h t) : magneticAlgebra α) : PlaneOperator) = cfc g (H t) :=
    (magneticAlgebra α).subtype.map_cfc g (h t) hg.continuousOn continuous_subtype_val (hh t) (hH t)
  have hvc : Continuous v := hDc.subtype_mk hDm
  have ht := hasDerivAt_magnetic_trace_cfc_integrated α (Metric.isOpen_ball : IsOpen I)
    (H := h) (D := v) (B := B) (f := f) (f' := deriv f) hs
    (fun t _ => hh t) (fun t _ => hd t) hvc.continuousOn hspec (fun t ht => (hrb t ht).2.1.le) hB
    (fun e _ => (hf.differentiable (by simp) e).hasDerivAt) hf.continuous_deriv_one.continuousOn
  have hsame : (fun t => gapLogPotential (H t) (hH t) E) =ᶠ[𝓝 s]
      (fun t => (magneticTraceReal α (cfc f (h t))).re) := by
    filter_upwards [hsep] with t hsep'
    change _ = (originTrace ((cfc f (h t) : magneticAlgebra α) : PlaneOperator)).re
    rw [hread f hf.continuous t]
    exact (logCutoff_trace_eq (H t) (hH t) hd₀ hsep').symm
  have hds :
      (magneticTraceReal α (cfc (deriv f) (h s)*v s)).re =
        -(originTrace (D s * resolvent (H s) (E : ℂ))).re := by
    change (originTrace (((cfc (deriv f) (h s) : magneticAlgebra α) : PlaneOperator)*D s)).re = _
    have hm : ((cfc (deriv f) (h s) : magneticAlgebra α) : PlaneOperator) ∈ magneticAlgebra α :=
      (cfc (deriv f) (h s)).property
    rw [originTrace_cyclic α hm (hDm s), hread _ hf.continuous_deriv_one,
      cfc_logCutoff_deriv (H s) (hH s) hd₀ hE (hrb s hs).2.2,
      ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_neg,map_neg,Complex.neg_re]
    rfl
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ht
  rw [← hds]
  exact hreal.congr_of_eventuallyEq hsame

#print axioms hasDerivAt_gapLogPotential_path

theorem restoringVelocity_continuous (α C D x y : ℝ) :
    Continuous (fun u : ℝ => hamiltonian α (restoringVelocity C D x y (Real.exp u))) := by
  simp only [hamiltonian,restoringVelocity,pairedHop]
  fun_prop

theorem restoringGapLog_hasDerivAt_logStrength (α C D x y : ℝ) {s E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α (restoringHops C D x y (Real.exp s)))) :
    HasDerivAt (fun u =>
      gapLogPotential (hamiltonian α (restoringHops C D x y (Real.exp u)))
        (hamiltonian_selfAdjoint α _) E)
      (-2*(quadrantForce α (restoringHops C D x y (Real.exp s)) (E : ℂ)).re) s := by
  have h := hasDerivAt_gapLogPotential_path α
    (fun t => hamiltonian_selfAdjoint α (restoringHops C D x y (Real.exp t)))
    (fun t => hamiltonian_mem_magneticAlgebra α (restoringHops C D x y (Real.exp t)))
    (fun t => hamiltonian_mem_magneticAlgebra α (restoringVelocity C D x y (Real.exp t)))
    (fun t => restoringVelocity_hasDerivAt α C D x y t)
    (restoringVelocity_continuous α C D x y) hE
  rw [restoringVelocity_trace_force,Complex.mul_re] at h
  simpa using h

open scoped InnerProductSpace

theorem restoringGapLog_hasDerivAt_at_vacancy {α : ℝ} (hα : Irrational α)
    (C D x y : ℝ) {s E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α (restoringHops C D x y (Real.exp s))))
    (hv : originTrace (resolvent (hamiltonian α (restoringHops C D x y (Real.exp s))) (E : ℂ)) = 0) :
    let v := resolvent (hamiltonian α (restoringHops C D x y (Real.exp s))) (E : ℂ) origin
    HasDerivAt (fun u =>
      gapLogPotential (hamiltonian α (restoringHops C D x y (Real.exp u)))
        (hamiltonian_selfAdjoint α _) E)
      (2*(inner ℂ (quadrantSiteOperator v) v).re/‖v‖^2) s := by
  intro v
  have hh := restoringGapLog_hasDerivAt_logStrength α C D x y hE
  have hb := quadrantForce_at_vacancy hα (restoringHops C D x y (Real.exp s)) hE hv
  change quadrantForce α (restoringHops C D x y (Real.exp s)) (E : ℂ) =
      -(inner ℂ (quadrantSiteOperator v) v / ((‖v‖^2 : ℝ) : ℂ)) at hb
  rw [hb,Complex.neg_re,Complex.div_ofReal_re] at hh
  convert hh using 1
  ring

#print axioms restoringGapLog_hasDerivAt_at_vacancy

/-- Site weights are nonnegative, including the half weights on the axes. -/
theorem quadrantSiteOperator_inner_nonneg (v : Plane) :
    0 ≤ (inner ℂ (quadrantSiteOperator v) v).re := by
  have hs := (lp.hasSum_inner (quadrantSiteOperator v) v).mapL Complex.reCLM
  change 0 ≤ Complex.reCLM (inner ℂ (quadrantSiteOperator v) v)
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro p
  change 0 ≤ (inner ℂ ((quadrantSiteOperator v) p) (v p)).re
  rw [quadrantSiteOperator_apply,← smul_eq_mul,inner_smul_left,inner_self_eq_norm_sq_to_K]
  simpa [← Complex.ofReal_pow] using mul_nonneg (quadrantWeight_bounds p).1 (sq_nonneg ‖v p‖)

#print axioms quadrantSiteOperator_inner_nonneg
end ExtendedHarper
