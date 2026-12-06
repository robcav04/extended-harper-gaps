import ExtendedHarper.GapLogPotential
import ExtendedHarper.JacobiSiteMeasure

/-! The actual mean of the eastward row Green functions in manuscript §5.
This identity uses all phases, not the single phase-zero diagonal row. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace ExtendedHarper
set_option maxHeartbeats 1500000
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem row_real_not_mem_spectrum {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) : E ∉ spectrum ℝ J :=
  fun h => hE ((spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := RowOperator) (a := J) (r := E)).mpr h)

private theorem rowCfcHom_gap_inverse (H : RowOperator) (hH : IsSelfAdjoint H)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ H) :
    cfcHom hH (⟨fun t : spectrum ℝ H => (E-(t : ℝ))⁻¹,
      (continuous_const.sub continuous_subtype_val).inv₀ (fun t => sub_ne_zero.mpr
        (fun h => row_real_not_mem_spectrum hE (by rw [show E = (t : ℝ) from h]; exact t.property)))⟩) =
      resolvent H (E : ℂ) := by
  let g : C(spectrum ℝ H,ℝ) := ⟨fun t => (E-(t : ℝ))⁻¹,
      (continuous_const.sub continuous_subtype_val).inv₀ (fun t => sub_ne_zero.mpr
        (fun h => row_real_not_mem_spectrum hE (by rw [show E = (t : ℝ) from h]; exact t.property)))⟩
  let f : C(spectrum ℝ H,ℝ) := algebraMap ℝ _ E - ContinuousMap.id ℝ |>.comp
    ⟨Subtype.val,continuous_subtype_val⟩
  have hf : cfcHom hH f = algebraMap ℂ RowOperator (E : ℂ)-H := by
    have he : f = algebraMap ℝ _ E - (.restrict (spectrum ℝ H) (.id ℝ) : C(spectrum ℝ H,ℝ)) := rfl
    have hscalar : cfcHom hH (algebraMap ℝ C(spectrum ℝ H,ℝ) E) = (algebraMap ℝ RowOperator E) :=
      (cfcHom hH).commutes E
    rw [he,map_sub,hscalar,cfcHom_id]
    change algebraMap ℝ RowOperator E-H = algebraMap ℂ RowOperator (algebraMap ℝ ℂ E)-H
    rw [← IsScalarTower.algebraMap_apply ℝ ℂ RowOperator]
  have hfg : f*g = 1 := by
    ext t
    change (E-(t : ℝ))*(E-(t : ℝ))⁻¹ = 1
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (fun h => row_real_not_mem_spectrum hE (by rw [show E = (t : ℝ) from h]; exact t.property)))
  have hprod := congrArg (cfcHom hH) hfg
  rw [map_mul,map_one,hf] at hprod
  let u := (spectrum.notMem_iff.mp hE).unit
  have hprod' : (u : RowOperator)*cfcHom hH g = 1 := by
    simpa only [u,IsUnit.unit_spec] using hprod
  change cfcHom hH g = _
  rw [spectrum.resolvent_eq (spectrum.notMem_iff.mp hE)]
  change cfcHom hH g = (↑u⁻¹ : RowOperator)
  calc
    _ = (↑u⁻¹ : RowOperator)*((u : RowOperator)*cfcHom hH g) := by rw [← mul_assoc,Units.inv_mul,one_mul]
    _ = _ := by rw [hprod',mul_one]

/-- Real component of the manuscript's diagonal Green identity. -/
theorem planeRealGreen_eq_eastward_phase_mean (α : ℝ) (hα : Irrational α) (t : Hoppings)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) :
    planeRealGreen (hamiltonian α t) E =
      ∫ φ, rowMeanReal (resolvent (eastwardJacobiOperator α t φ) (E : ℂ)) ∂μ₀ := by
  let H := hamiltonian α t
  let hH := hamiltonian_selfAdjoint α t
  have hr : E ∈ (spectrum ℝ H)ᶜ := real_not_mem_spectrum_of_complex hE
  obtain ⟨d,hd,hsep⟩ := Metric.isOpen_iff.mp (spectrum.isClosed (𝕜 := ℝ) (a := H)).isOpen_compl E hr
  have hD (e : ℝ) (he : e ∈ spectrum ℝ H) : d ≤ |E-e| := by
    apply le_of_not_gt
    intro hh
    exact hsep (Metric.mem_ball.mpr (by rwa [Real.dist_eq,abs_sub_comm])) he
  let f (e : ℝ) := (E-e)/(max (d^2) ((E-e)^2))
  have hfc : Continuous f := by
    apply (continuous_const.sub continuous_id).div
      (continuous_const.max ((continuous_const.sub continuous_id).pow 2))
    intro e
    exact ne_of_gt ((sq_pos_of_pos hd).trans_le (le_max_left _ _))
  have hfa (e : ℝ) (he : e ∈ spectrum ℝ H) : f e = (E-e)⁻¹ := by
    have hx := hD e he
    have hh := pow_le_pow_left₀ hd.le hx 2
    rw [sq_abs] at hh
    have hn : E-e ≠ 0 := fun hz => by rw [hz,abs_zero] at hx; linarith
    unfold f
    rw [max_eq_right hh]
    field_simp
  have hp : cfc f H = resolvent H (E : ℂ) := by
    rw [← cfcHom_gap_inverse H hH hE,cfc_apply f H hH hfc.continuousOn]
    congr 1
    ext e
    exact hfa e e.property
  have hq (φ : AddCircle PhasePeriod) :
      cfc f (eastwardJacobiOperator α t φ) = resolvent (eastwardJacobiOperator α t φ) (E : ℂ) := by
    let J := eastwardJacobiOperator α t φ
    let hJ := eastwardJacobiOperator_selfAdjoint α t φ
    have he : (E : ℂ) ∉ spectrum ℂ J := by rwa [eastwardJacobi_spectrum_eq_plane α hα]
    rw [← rowCfcHom_gap_inverse J hJ he,cfc_apply f J hJ hfc.continuousOn]
    congr 1
    ext e
    apply hfa
    rw [← realSpectrum_eq_real_algebraSpectrum H hH]
    change (↑(e : ℝ) : ℂ) ∈ spectrum ℂ H
    rw [← eastwardJacobi_spectrum_eq_plane α hα t φ]
    exact (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := RowOperator) (a := J) (r := (e : ℝ))).mpr e.property
  have hm := phase_mean_site_integral α t f hfc
  rw [integral_siteEnergyMeasure_continuous H hH f hfc,hp] at hm
  simp_rw [eastwardRowMeasure, integral_rowEnergyMeasure_continuous _ _ f hfc, hq] at hm
  change (inner ℂ origin (resolvent H (E : ℂ) origin)).re = _ at hm
  simpa only [planeRealGreen,originTrace_eq_inner] using hm

private theorem real_rowGreen (J : RowOperator) (hJ : IsSelfAdjoint J) (E : ℝ) :
    ((rowMeanReal (resolvent J (E : ℂ)) : ℝ) : ℂ) =
      inner ℂ rowOrigin (resolvent J (E : ℂ) rowOrigin) := by
  let R := resolvent J (E : ℂ)
  have hR : IsSelfAdjoint R := by
    apply IsSelfAdjoint.ringInverse
    rw [Algebra.algebraMap_eq_smul_one]
    apply IsSelfAdjoint.sub _ hJ
    simp [isSelfAdjoint_iff,star_smul]
  have ha := ContinuousLinearMap.isSelfAdjoint_iff'.mp hR
  have h₁ := ContinuousLinearMap.adjoint_inner_right R rowOrigin rowOrigin
  rw [ha] at h₁
  have h₂ : (starRingEnd ℂ) (inner ℂ rowOrigin (R rowOrigin)) =
      inner ℂ rowOrigin (R rowOrigin) := by rw [inner_conj_symm,h₁]
  apply Complex.ext
  · rfl
  · change 0 = (inner ℂ rowOrigin (R rowOrigin)).im
    have hh := congrArg Complex.im h₂
    change -(inner ℂ rowOrigin (R rowOrigin)).im = (inner ℂ rowOrigin (R rowOrigin)).im at hh
    linarith

/-- The site response on the plane is the phase mean of the origin responses
on the eastward rows at every real gap energy. -/
theorem planeGreen_eq_eastward_phase_mean (α : ℝ) (hα : Irrational α) (t : Hoppings)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) :
    originTrace (resolvent (hamiltonian α t) (E : ℂ)) =
      ∫ φ, inner ℂ rowOrigin (resolvent (eastwardJacobiOperator α t φ) (E : ℂ) rowOrigin) ∂μ₀ := by
  simp_rw [← real_rowGreen _ (eastwardJacobiOperator_selfAdjoint α t _)]
  rw [integral_complex_ofReal, ← planeRealGreen_eq_eastward_phase_mean α hα t hE]
  apply Complex.ext
  · rfl
  · exact originTrace_resolvent_im_zero _ (hamiltonian_selfAdjoint α t) E

#print axioms planeRealGreen_eq_eastward_phase_mean
#print axioms planeGreen_eq_eastward_phase_mean
end ExtendedHarper
