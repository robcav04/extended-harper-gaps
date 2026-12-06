import ExtendedHarper.RestoringGapTrace
import ExtendedHarper.GapLogDerivative
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! The real-energy zero of the origin resolvent follows a differentiable
branch in the open gap, by the implicit function theorem. -/

noncomputable section
open Filter Topology Set
namespace ExtendedHarper
set_option maxHeartbeats 1500000

local instance criticalBranchPlaneRealAlgebra : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator

theorem jointPlaneResolvent_contDiffAt {H : ℝ → PlaneOperator} {s E : ℝ}
    (hH : ContDiffAt ℝ 1 H s) (hE : (E : ℂ) ∉ spectrum ℂ (H s)) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ => resolvent (H z.1) (z.2 : ℂ)) (s,E) := by
  let A : ℝ × ℝ → PlaneOperator := fun z => algebraMap ℂ PlaneOperator (z.2 : ℂ)-H z.1
  have ha : ContDiffAt ℝ 1 A (s,E) := by
    have hc := ((algebraMapCLM ℂ PlaneOperator).restrictScalars ℝ).contDiff.comp
      (Complex.ofRealCLM.contDiff.comp (contDiff_snd : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ)))
    exact hc.contDiffAt.sub (hH.comp (s,E) contDiffAt_fst)
  have hI : ContDiffAt ℝ 1 Ring.inverse (A (s,E)) :=
    contDiffAt_ringInverse ℝ (spectrum.notMem_iff.mp hE).unit
  exact hI.comp (s,E) ha

theorem jointPlaneGreen_contDiffAt {H : ℝ → PlaneOperator} {s E : ℝ}
    (hH : ContDiffAt ℝ 1 H s) (hE : (E : ℂ) ∉ spectrum ℂ (H s)) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ => planeRealGreen (H z.1) z.2) (s,E) :=
  (Complex.reCLM.contDiff.comp ((originTrace.restrictScalars ℝ).contDiff)).contDiffAt.comp
    (s,E) (jointPlaneResolvent_contDiffAt hH hE)

theorem planeGreen_critical_branch {H : ℝ → PlaneOperator} {s E : ℝ}
    (hH : ∀ t, IsSelfAdjoint (H t)) (hc : ContDiffAt ℝ 1 H s)
    (hE : (E : ℂ) ∉ spectrum ℂ (H s)) (hz : planeRealGreen (H s) E = 0) :
    ∃ F : ℝ → ℝ, F s = E ∧ ContDiffAt ℝ 1 F s ∧
      ∀ᶠ t in 𝓝 s, planeRealGreen (H t) (F t) = 0 := by
  let g := fun z : ℝ × ℝ => planeRealGreen (H z.1) z.2
  have hg : ContDiffAt ℝ 1 g (s,E) := jointPlaneGreen_contDiffAt hc hE
  let j : ℝ → ℝ × ℝ := fun y => (s,y)
  let J := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hj : HasFDerivAt j J E := by
    simpa [j,J,ContinuousLinearMap.inr_apply] using
      J.hasFDerivAt.const_add (s,0)
  have hp : HasFDerivAt (planeRealGreen (H s)) (fderiv ℝ g (s,E) ∘L J) E :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp E hj
  let a := -‖resolvent (H s) (E : ℂ) origin‖^2
  have ha : a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr
    (planeResolvent_origin_ne_zero hE)))
  have hd : fderiv ℝ g (s,E) ∘L J = (1 : ℝ →L[ℝ] ℝ).smulRight a :=
    hp.fderiv.symm.trans ((planeRealGreen_hasDerivAt (hH s) hE).hasFDerivAt.fderiv)
  have hi : (fderiv ℝ g (s,E) ∘L J).IsInvertible := by
    rw [hd]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha),rfl⟩
  let F := hg.implicitFunction (by simp) hi
  exact ⟨F,hg.implicitFunction_apply_self (by simp) hi,hg.contDiffAt_implicitFunction (by simp) hi,
    by simpa [F,g,hz] using hg.eventually_apply_implicitFunction (by simp) hi⟩

#print axioms planeGreen_critical_branch

private theorem gapLogPotential_hasDerivAt_energy {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ H) :
    HasDerivAt (gapLogPotential H hH) (planeRealGreen H E) E := by
  have hO : IsOpen {u : ℝ | (u : ℂ) ∉ spectrum ℂ H} :=
    (spectrum.isClosed H).isOpen_compl.preimage Complex.continuous_ofReal
  have hm : E ∈ {u : ℝ | (u : ℂ) ∉ spectrum ℂ H} := hE
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hm)
  rw [Real.ball_eq_Ioo] at hsub
  exact gapLogPotential_hasDerivAt hH hsub ⟨by linarith,by linarith⟩

/-- With energy moving along a differentiable branch, the derivative is
the sum of the fixed-energy trace derivative and the energy derivative. -/
theorem hasDerivAt_gapLogPotential_moving (α : ℝ) {H D : ℝ → PlaneOperator}
    (hH : ∀ t, IsSelfAdjoint (H t))
    (hHm : ∀ t, H t ∈ magneticAlgebra α) (hDm : ∀ t, D t ∈ magneticAlgebra α)
    (hder : ∀ t, HasDerivAt H (D t) t) (hDc : Continuous D)
    (hHs : ContDiffAt ℝ 1 H s)
    {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' s)
    (hE : (F s : ℂ) ∉ spectrum ℂ (H s)) :
    HasDerivAt (fun t => gapLogPotential (H t) (hH t) (F t))
      (-(originTrace (D s * resolvent (H s) (F s : ℂ))).re + F' * planeRealGreen (H s) (F s)) s := by
  let A (t e : ℝ) := -(originTrace (D t * resolvent (H t) (e : ℂ))).re
  let B (t e : ℝ) := planeRealGreen (H t) e
  let P (t e : ℝ) := gapLogPotential (H t) (hH t) e
  let scale := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hhc : Continuous H := continuous_iff_continuousAt.mpr (fun t => (hder t).continuousAt)
  have hm : (s,F s) ∈ {z : ℝ × ℝ | (z.2 : ℂ) ∉ spectrum ℂ (H z.1)} := hE
  have hO := (jointPlaneResolvent_open H hhc).eventually_mem hm
  have h₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,F s),
      HasFDerivAt (P · z.2) (scale (A z.1 z.2)) z.1 := by
    filter_upwards [hO] with z hz
    exact (hasDerivAt_gapLogPotential_path α hH hHm hDm hder hDc hz).hasFDerivAt
  have h₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 (s,F s),
      HasFDerivAt (P z.1 ·) (scale (B z.1 z.2)) z.2 := by
    filter_upwards [hO] with z hz
    exact (gapLogPotential_hasDerivAt_energy (hH z.1) hz).hasFDerivAt
  have hc₁ : ContinuousAt (fun z : ℝ × ℝ => scale (A z.1 z.2)) (s,F s) := by
    have hc := ((hDc.comp continuous_fst).continuousAt.mul
      (jointPlaneResolvent_contDiffAt hHs hE).continuousAt)
    exact scale.continuous.continuousAt.comp (Complex.continuous_re.continuousAt.comp
      (originTrace.continuous.continuousAt.comp hc)).neg
  have hc₂ : ContinuousAt (fun z : ℝ × ℝ => scale (B z.1 z.2)) (s,F s) :=
    scale.continuous.continuousAt.comp (jointPlaneGreen_contDiffAt hHs hE).continuousAt
  have hP := (hasStrictFDerivAt_uncurry_coprod (u := (s,F s)) (f := P)
    (f₁ := fun t e => scale (A t e)) (f₂ := fun t e => scale (B t e)) h₁ h₂ hc₁ hc₂).hasFDerivAt
  have hpair : HasDerivAt (fun t => (t,F t)) (1,F') s :=
    (hasDerivAt_id s).prodMk hF
  have hh := hP.comp_hasDerivAt s hpair
  change HasDerivAt (fun t => P t (F t)) (A s (F s) + F' * B s (F s)) s
  change HasDerivAt (fun t => P t (F t)) (1 * A s (F s) + F' * B s (F s)) s at hh
  rwa [one_mul] at hh

#print axioms hasDerivAt_gapLogPotential_moving

theorem restoringLogPath_contDiff (α C D x y : ℝ) :
    ContDiff ℝ 1 (fun u : ℝ => hamiltonian α (restoringHops C D x y (Real.exp u))) := by
  simp only [hamiltonian,restoringHops,pairedHop,← Complex.ofRealCLM_apply]
  fun_prop

open scoped InnerProductSpace

/-- The energy-variation term vanishes at the gap maximum. -/
theorem restoringGap_height_derivative {α : ℝ} (hα : Irrational α)
    (C D x y : ℝ) {s : ℝ} {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' s)
    (hE : (F s : ℂ) ∉ spectrum ℂ (hamiltonian α (restoringHops C D x y (Real.exp s))))
    (hG : planeRealGreen (hamiltonian α (restoringHops C D x y (Real.exp s))) (F s) = 0) :
    let v := resolvent (hamiltonian α (restoringHops C D x y (Real.exp s))) (F s : ℂ) origin
    HasDerivAt (fun t =>
      gapLogPotential (hamiltonian α (restoringHops C D x y (Real.exp t)))
        (hamiltonian_selfAdjoint α _) (F t) - Real.log C)
      (2*(inner ℂ (quadrantSiteOperator v) v).re/‖v‖^2) s := by
  intro v
  let H := fun t => hamiltonian α (restoringHops C D x y (Real.exp t))
  let W := fun t => hamiltonian α (restoringVelocity C D x y (Real.exp t))
  have hm := hasDerivAt_gapLogPotential_moving α (H := H) (D := W)
    (fun t => hamiltonian_selfAdjoint α _) (fun t => hamiltonian_mem_magneticAlgebra α _)
    (fun t => hamiltonian_mem_magneticAlgebra α _) (restoringVelocity_hasDerivAt α C D x y)
    (restoringVelocity_continuous α C D x y) (restoringLogPath_contDiff α C D x y).contDiffAt hF hE
  rw [show planeRealGreen (H s) (F s) = 0 from hG,mul_zero,add_zero] at hm
  have hV := (planeVacancy_iff_realGreen_zero (hamiltonian_selfAdjoint α _) hE).mpr hG
  have hv := (planeVacancy_iff_resolvent_origin_zero hE).mp hV
  have hf := restoringGapLog_hasDerivAt_at_vacancy hα C D x y hE hv
  have hd := (hasDerivAt_gapLogPotential_path α (H := H) (D := W)
    (fun t => hamiltonian_selfAdjoint α _) (fun t => hamiltonian_mem_magneticAlgebra α _)
    (fun t => hamiltonian_mem_magneticAlgebra α _) (restoringVelocity_hasDerivAt α C D x y)
    (restoringVelocity_continuous α C D x y) hE).unique hf
  rw [hd] at hm
  exact hm.sub_const _

#print axioms restoringGap_height_derivative
end ExtendedHarper
