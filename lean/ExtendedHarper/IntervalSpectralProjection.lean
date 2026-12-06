import ExtendedHarper.SiteMeasure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The actual interval spectral projection, constructed from the
continuous calculus as the strong limit of approximations to its indicator. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace ExtendedHarper
set_option maxHeartbeats 1000000

private def intervalTent (a b e : ℝ) := max 0 (min (e-a) (b-e))
private theorem intervalTent_cont (a b : ℝ) : Continuous (intervalTent a b) := by
  unfold intervalTent
  fun_prop
private theorem intervalTent_nonneg (a b e : ℝ) : 0 ≤ intervalTent a b e := le_max_left _ _
private theorem intervalTent_pos {a b e : ℝ} : 0 < intervalTent a b e ↔ e ∈ Ioo a b := by
  simp [intervalTent, lt_max_iff, lt_min_iff, sub_pos]

private def projectionScale (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
private theorem projectionScale_pos (n : ℕ) : 0 < projectionScale n := by
  unfold projectionScale
  positivity
private theorem projectionScale_tendsto : Tendsto projectionScale atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ)+1 by linarith)
    tendsto_natCast_atTop_atTop

private def intervalApprox (a b : ℝ) (n : ℕ) (e : ℝ) :=
  intervalTent a b e / (intervalTent a b e + projectionScale n)
private theorem intervalApprox_cont (a b : ℝ) (n : ℕ) : Continuous (intervalApprox a b n) :=
  (intervalTent_cont a b).div ((intervalTent_cont a b).add continuous_const) fun e =>
    (add_pos_of_nonneg_of_pos (intervalTent_nonneg a b e) (projectionScale_pos n)).ne'
private theorem intervalApprox_bounds (a b : ℝ) (n : ℕ) (e : ℝ) :
    0 ≤ intervalApprox a b n e ∧ intervalApprox a b n e ≤ 1 := by
  have h := add_pos_of_nonneg_of_pos (intervalTent_nonneg a b e) (projectionScale_pos n)
  exact ⟨div_nonneg (intervalTent_nonneg a b e) h.le,
    (div_le_one h).2 (le_add_of_nonneg_right (projectionScale_pos n).le)⟩

def intervalSpectralSubspace (H : PlaneOperator) (a b : ℝ) : Submodule ℂ Plane :=
  (cfc (intervalTent a b) H).range.topologicalClosure

instance (H : PlaneOperator) (a b : ℝ) :
    (intervalSpectralSubspace H a b).HasOrthogonalProjection :=
  by
    let : CompleteSpace (intervalSpectralSubspace H a b) := isClosed_closure.isComplete.completeSpace_coe
    exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

def intervalSpectralProjection (H : PlaneOperator) (a b : ℝ) : PlaneOperator :=
  (intervalSpectralSubspace H a b).starProjection

private theorem intervalApprox_error (H : PlaneOperator) (a b : ℝ) (n : ℕ) :
    ‖cfc (intervalApprox a b n) H * cfc (intervalTent a b) H -
      cfc (intervalTent a b) H‖ ≤ projectionScale n := by
  rw [← cfc_mul _ _ H (intervalApprox_cont a b n).continuousOn
    (intervalTent_cont a b).continuousOn, ← cfc_sub (fun x => intervalApprox a b n x * intervalTent a b x) _ H
      ((intervalApprox_cont a b n).mul (intervalTent_cont a b)).continuousOn
      (intervalTent_cont a b).continuousOn]
  apply norm_cfc_le (projectionScale_pos n).le
  intro e _
  let x := intervalTent a b e
  let d := projectionScale n
  have hx : 0 ≤ x := intervalTent_nonneg a b e
  have hd : 0 < d := projectionScale_pos n
  have hsum : 0 < x+d := by positivity
  change ‖x/(x+d)*x-x‖ ≤ d
  rw [show x/(x+d)*x-x = -(x/(x+d)*d) by field_simp; ring, norm_neg,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 1*d := mul_le_mul_of_nonneg_right ((div_le_one hsum).2 (by linarith)) hd.le
    _ = _ := one_mul d

private theorem intervalApprox_zero_orthogonal (H : PlaneOperator) (a b : ℝ) (n : ℕ)
    {x : Plane} (hx : x ∈ (intervalSpectralSubspace H a b)ᗮ) :
    cfc (intervalApprox a b n) H x = 0 := by
  let A : PlaneOperator := cfc (intervalTent a b) H
  have hA : IsSelfAdjoint A := cfc_predicate _ _
  have hx' : x ∈ A.rangeᗮ :=
    Submodule.orthogonal_le A.range.le_topologicalClosure hx
  rw [A.orthogonal_range, ContinuousLinearMap.isSelfAdjoint_iff'.mp hA] at hx'
  have hx0 : A x = 0 := hx'
  let g (e : ℝ) := (intervalTent a b e + projectionScale n)⁻¹
  have hg : Continuous g := ((intervalTent_cont a b).add continuous_const).inv₀ fun e =>
    (add_pos_of_nonneg_of_pos (intervalTent_nonneg a b e) (projectionScale_pos n)).ne'
  have hh : intervalApprox a b n = fun e => g e * intervalTent a b e := by
    funext e
    simp [intervalApprox, g, div_eq_inv_mul]
  rw [hh,cfc_mul g (intervalTent a b) H hg.continuousOn (intervalTent_cont a b).continuousOn]
  change cfc g H (A x) = 0
  rw [hx0,map_zero]

private theorem intervalApprox_strong (H : PlaneOperator) (a b : ℝ) (x : Plane) :
    Tendsto (fun n : ℕ => cfc (intervalApprox a b n) H x) atTop
      (𝓝 (intervalSpectralProjection H a b x)) := by
  let A : PlaneOperator := cfc (intervalTent a b) H
  let K := intervalSpectralSubspace H a b
  let P := intervalSpectralProjection H a b
  have hxP : x-P x ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  have hsub (n : ℕ) : cfc (intervalApprox a b n) H x = cfc (intervalApprox a b n) H (P x) := by
    have hn := intervalApprox_zero_orthogonal H a b n hxP
    rw [map_sub,sub_eq_zero] at hn
    exact hn
  simp_rw [hsub]
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hPx : P x ∈ K := K.starProjection_apply_mem x
  obtain ⟨z,hz,hd⟩ := (Metric.mem_closure_iff.mp hPx) (ε/4) (by positivity)
  obtain ⟨y,rfl⟩ := hz
  have hy : ‖A y-P x‖ < ε/4 := by simpa [dist_eq_norm, norm_sub_rev] using hd
  have hnm (n : ℕ) : ‖cfc (intervalApprox a b n) H‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro e _
    rw [Real.norm_of_nonneg (intervalApprox_bounds a b n e).1]
    exact (intervalApprox_bounds a b n e).2
  filter_upwards [(projectionScale_tendsto.mul_const ‖y‖).eventually (gt_mem_nhds (show (0:ℝ)*‖y‖ < ε/2 by simpa using half_pos hε))] with n hn
  have h1 : ‖cfc (intervalApprox a b n) H (P x)-cfc (intervalApprox a b n) H (A y)‖ ≤ ‖A y-P x‖ := by
    rw [← map_sub]
    exact ((cfc (intervalApprox a b n) H).le_opNorm _).trans
      (by simpa [norm_sub_rev] using mul_le_mul_of_nonneg_right (hnm n) (norm_nonneg (P x - A y)))
  have h2 : ‖cfc (intervalApprox a b n) H (A y)-A y‖ ≤ projectionScale n * ‖y‖ :=
    ((cfc (intervalApprox a b n) H * A-A).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (intervalApprox_error H a b n) (norm_nonneg y))
  change projectionScale n * ‖y‖ < ε/2 at hn
  rw [dist_eq_norm]
  have hh := norm_sub_le_norm_sub_add_norm_sub (cfc (intervalApprox a b n) H (P x)) (cfc (intervalApprox a b n) H (A y)) (P x)
  have hg := norm_sub_le_norm_sub_add_norm_sub (cfc (intervalApprox a b n) H (A y)) (A y) (P x)
  change ‖cfc (intervalApprox a b n) H (P x)-P x‖ < ε
  linarith

theorem intervalSpectralProjection_selfAdjoint (H : PlaneOperator) (a b : ℝ) :
    IsSelfAdjoint (intervalSpectralProjection H a b) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  exact (intervalSpectralSubspace H a b).starProjection_isSymmetric

theorem intervalSpectralProjection_commute (H T : PlaneOperator) (hH : IsSelfAdjoint H)
    (h : Commute H T) (a b : ℝ) : Commute (intervalSpectralProjection H a b) T := by
  show intervalSpectralProjection H a b * T = T * intervalSpectralProjection H a b
  ext x : 1
  have h₁ := intervalApprox_strong H a b (T x)
  have h₂ := T.continuous.continuousAt.tendsto.comp (intervalApprox_strong H a b x)
  apply tendsto_nhds_unique h₁
  apply h₂.congr
  intro n
  exact (congrArg (fun S : PlaneOperator => S x)
    (hH.commute_cfc h (intervalApprox a b n)).eq).symm

private theorem intervalApprox_tendsto_indicator (a b e : ℝ) :
    Tendsto (fun n : ℕ => intervalApprox a b n e) atTop
      (𝓝 ((Ioo a b).indicator (fun _ => (1 : ℝ)) e)) := by
  by_cases he : e ∈ Ioo a b
  · rw [indicator_of_mem he]
    have hp := intervalTent_pos.mpr he
    have h := (tendsto_const_nhds (x := intervalTent a b e)).div (tendsto_const_nhds.add projectionScale_tendsto)
      (show intervalTent a b e+0 ≠ 0 by simpa using hp.ne')
    change Tendsto (fun n : ℕ => intervalTent a b e / (intervalTent a b e + projectionScale n)) atTop (𝓝 (intervalTent a b e / (intervalTent a b e + 0))) at h
    simpa [intervalApprox, hp.ne'] using h
  · have hf : intervalTent a b e = 0 :=
      le_antisymm (le_of_not_gt (intervalTent_pos.not.mpr he)) (intervalTent_nonneg a b e)
    simp [intervalApprox, hf, indicator_of_notMem he]

theorem intervalSpectralProjection_mean (H : PlaneOperator) (hH : IsSelfAdjoint H) (a b : ℝ) :
    siteMeanReal (intervalSpectralProjection H a b) =
      (siteEnergyMeasure H hH).real (Ioo a b) := by
  let μ := siteEnergyMeasure H hH
  have hs := Complex.continuous_re.comp (continuous_const.inner continuous_id : Continuous (fun y : Plane => inner ℂ origin y))
  have ht := hs.continuousAt.tendsto.comp (intervalApprox_strong H a b origin)
  have hi := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : ℝ => (1 : ℝ))
    (fun n => (intervalApprox_cont a b n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (fun e => by
      rw [Real.norm_of_nonneg (intervalApprox_bounds a b n e).1]
      exact (intervalApprox_bounds a b n e).2))
    (Eventually.of_forall (intervalApprox_tendsto_indicator a b))
  have hh (n : ℕ) : (∫ e, intervalApprox a b n e ∂μ) =
      (inner ℂ origin (cfc (intervalApprox a b n) H origin)).re :=
    integral_siteEnergyMeasure_continuous H hH _ (intervalApprox_cont a b n)
  simp_rw [hh] at hi
  have he := tendsto_nhds_unique ht hi
  simpa only [siteMeanReal, LinearMap.coe_mk, AddHom.coe_mk,
    integral_indicator measurableSet_Ioo, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply_univ, Function.comp_def, μ] using he

theorem intervalSpectralProjection_diag_eq_norm_sq
    (H : PlaneOperator) (a b : ℝ) (x : Plane) :
    (inner ℂ x (intervalSpectralProjection H a b x)).re =
      ‖intervalSpectralProjection H a b x‖^2 := by
  let K := intervalSpectralSubspace H a b
  change (inner ℂ x (K.starProjection x)).re = ‖K.starProjection x‖^2
  rw [← K.inner_starProjection_left_eq_right]
  exact K.re_inner_starProjection_eq_normSq x

theorem intervalSpectralProjection_idempotent (H : PlaneOperator) (a b : ℝ) :
    IsIdempotentElem (intervalSpectralProjection H a b) :=
  (intervalSpectralSubspace H a b).isIdempotentElem_starProjection

theorem intervalSpectralProjection_ne_zero (H : PlaneOperator) (hH : IsSelfAdjoint H)
    {a b E : ℝ} (hE : E ∈ spectrum ℝ H) (he : E ∈ Ioo a b) :
    intervalSpectralProjection H a b ≠ 0 := by
  intro hz
  let A : PlaneOperator := cfc (intervalTent a b) H
  let K := intervalSpectralSubspace H a b
  have hzA : A = 0 := by
    ext x : 1
    have hx : A x ∈ K := A.range.le_topologicalClosure ⟨x,rfl⟩
    have hp := K.starProjection_eq_self_iff.mpr hx
    change intervalSpectralProjection H a b (A x) = A x at hp
    simpa [hz] using hp.symm
  change cfc (intervalTent a b) H = 0 at hzA
  rw [cfc_apply _ _ hH (intervalTent_cont a b).continuousOn] at hzA
  have hz' := cfcHom_injective hH (hzA.trans (map_zero (cfcHom hH)).symm)
  exact (intervalTent_pos.mpr he).ne' (congrArg (fun g : C(spectrum ℝ H, ℝ) => g ⟨E,hE⟩) hz')

#print axioms intervalSpectralProjection_mean
#print axioms intervalSpectralProjection_commute
end ExtendedHarper
