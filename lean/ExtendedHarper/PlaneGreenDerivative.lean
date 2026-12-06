import ExtendedHarper.PlaneVacancy
import ExtendedHarper.FermiProjection
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! For a real gap energy the origin resolvent is real and its derivative
is the negative squared norm of the unit-force response. -/

noncomputable section
namespace ExtendedHarper
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

def planeRealGreen (H : PlaneOperator) (E : ℝ) : ℝ :=
  (originTrace (resolvent H (E : ℂ))).re

theorem planeResolvent_selfAdjoint_real (H : PlaneOperator) (hH : IsSelfAdjoint H) (E : ℝ) :
    IsSelfAdjoint (resolvent H (E : ℂ)) := by
  apply IsSelfAdjoint.ringInverse
  rw [Algebra.algebraMap_eq_smul_one]
  apply IsSelfAdjoint.sub _ hH
  simp [isSelfAdjoint_iff,star_smul]

theorem planeResolvent_origin_ne_zero {H : PlaneOperator} {E : ℂ} (hE : E ∉ spectrum ℂ H) :
    resolvent H E origin ≠ 0 := by
  rw [← planeGapEquiv_symm_apply H E hE]
  intro h
  have hh := (planeGapEquiv H E hE).symm.injective (h.trans (map_zero _).symm)
  have hz := congrArg planeOriginEval hh
  rw [planeOriginEval_origin,map_zero] at hz
  exact one_ne_zero hz

theorem planeRealGreen_hasDerivAt {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ H) :
    HasDerivAt (planeRealGreen H) (-‖resolvent H (E : ℂ) origin‖^2) E := by
  let R := resolvent H (E : ℂ)
  have hR := planeResolvent_selfAdjoint_real H hH E
  have hD := spectrum.hasDerivAt_resolvent_const_left (spectrum.notMem_iff.mp hE)
  have hcomp : HasDerivAt (fun z : ℂ => originTrace (resolvent H z)) (originTrace (-R^2)) (E : ℂ) := by
    exact originTrace.hasFDerivAt.comp_hasDerivAt (E : ℂ) hD
  have hnorm : (originTrace (-R^2)).re = -‖R origin‖^2 := by
    rw [map_neg,Complex.neg_re,originTrace_eq_inner,pow_two]
    change -(inner ℂ origin (R (R origin))).re = _
    have ha : ContinuousLinearMap.adjoint R = R :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hR
    have he := ContinuousLinearMap.adjoint_inner_right R origin (R origin)
    rw [ha] at he
    rw [he,inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact hnorm ▸ hcomp.real_of_complex

theorem planeRealGreen_deriv_neg {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ H) :
    deriv (planeRealGreen H) E < 0 := by
  rw [(planeRealGreen_hasDerivAt hH hE).deriv]
  have h := norm_pos_iff.mpr (planeResolvent_origin_ne_zero hE)
  exact neg_neg_of_pos (sq_pos_of_pos h)

#print axioms planeRealGreen_hasDerivAt

theorem originTrace_resolvent_im_zero (H : PlaneOperator) (hH : IsSelfAdjoint H) (E : ℝ) :
    (originTrace (resolvent H (E : ℂ))).im = 0 := by
  let R := resolvent H (E : ℂ)
  have ha : ContinuousLinearMap.adjoint R = R :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (planeResolvent_selfAdjoint_real H hH E)
  have he := ContinuousLinearMap.adjoint_inner_right R origin origin
  rw [ha] at he
  have hh : (starRingEnd ℂ) (inner ℂ origin (R origin)) = inner ℂ origin (R origin) := by
    rw [inner_conj_symm,he]
  rw [originTrace_eq_inner]
  change (inner ℂ origin (R origin)).im = 0
  have hi := congrArg Complex.im hh
  change -(inner ℂ origin (R origin)).im = (inner ℂ origin (R origin)).im at hi
  linarith

theorem planeVacancy_iff_realGreen_zero {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ H) :
    (∃ v, PlaneVacancyMode H (E : ℂ) v) ↔ planeRealGreen H E = 0 := by
  rw [planeVacancy_iff_resolvent_origin_zero hE]
  constructor
  · intro h
    simp [planeRealGreen,h]
  · intro h
    apply Complex.ext
    · exact h
    · exact originTrace_resolvent_im_zero H hH E

theorem planeRealGreen_strictAntiOn_gap {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {l r : ℝ} (hgap : ∀ E ∈ Set.Ioo l r, (E : ℂ) ∉ spectrum ℂ H) :
    StrictAntiOn (planeRealGreen H) (Set.Ioo l r) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo ..) (fun E hE =>
    (planeRealGreen_hasDerivAt hH (hgap E hE)).continuousAt.continuousWithinAt) ?_
  exact fun E hE => planeRealGreen_deriv_neg hH (hgap E (interior_subset hE))

theorem planeVacancy_energy_unique_in_gap {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {l r E F : ℝ} (hgap : ∀ E ∈ Set.Ioo l r, (E : ℂ) ∉ spectrum ℂ H)
    (hE : E ∈ Set.Ioo l r) (hF : F ∈ Set.Ioo l r)
    (hv : ∃ v, PlaneVacancyMode H (E : ℂ) v) (hw : ∃ v, PlaneVacancyMode H (F : ℂ) v) :
    E = F := by
  apply (planeRealGreen_strictAntiOn_gap hH hgap).injOn hE hF
  rw [(planeVacancy_iff_realGreen_zero hH (hgap E hE)).mp hv,
    (planeVacancy_iff_realGreen_zero hH (hgap F hF)).mp hw]

#print axioms planeVacancy_energy_unique_in_gap
end ExtendedHarper
