import ExtendedHarper.PlaneGreenDerivative
import ExtendedHarper.OriginalLatticeFloor
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Real logarithmic potential on a gap, using the site spectral measure
on its compact subtype. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set
open scoped CompactlySupported
set_option maxHeartbeats 1000000

def gapLogPotential (H : PlaneOperator) (hH : IsSelfAdjoint H) (E : ℝ) : ℝ :=
  ∫ t : spectrum ℝ H, Real.log |E-(t : ℝ)| ∂siteMeasure H hH

theorem real_not_mem_spectrum_of_complex {H : PlaneOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ H) : E ∉ spectrum ℝ H :=
  fun h => hE ((spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := PlaneOperator) (a := H) (r := E)).mpr h)

theorem gapLogPotential_eq_siteLogPotential (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (E : ℝ) (hE : E ∉ spectrum ℝ H) :
    (gapLogPotential H hH E : EReal) = siteLogPotential (siteEnergyMeasure H hH) E := by
  let f (y : ℝ) (t : spectrum ℝ H) :=
    Real.log ‖(E : ℂ)+(y : ℂ)*Complex.I-(t : ℝ)‖
  have hnon (w : ℝ × spectrum ℝ H) :
      (E : ℂ)+(w.1 : ℂ)*Complex.I-(w.2 : ℝ) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp [Complex.mul_re] at hr
    exact hE ((sub_eq_zero.mp hr) ▸ w.2.property)
  have hcont : Continuous (Function.uncurry f) := by
    have hc : Continuous (fun w : ℝ × spectrum ℝ H =>
        (E : ℂ)+(w.1 : ℂ)*Complex.I-(w.2 : ℝ)) :=
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).sub
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd))
    exact hc.norm.log (fun w => norm_ne_zero_iff.mpr (hnon w))
  have hg : Continuous (fun y => ∫ t, f y t ∂siteMeasure H hH) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := siteMeasure H hH) hcont
        (isCompact_univ (X := spectrum ℝ H))
  have heq₀ : ∫ t, f 0 t ∂siteMeasure H hH = gapLogPotential H hH E := by
    unfold gapLogPotential
    apply integral_congr_ae
    filter_upwards with t
    simp [f,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have heqn (n : ℕ) :
      ∫ t, f (verticalHeight n) t ∂siteMeasure H hH =
        siteLogPotentialOffReal (siteEnergyMeasure H hH) (verticalEnergy E n) := by
    rw [siteLogPotentialOffReal,siteEnergyMeasure,MeasureTheory.integral_map
      continuous_subtype_val.measurable.aemeasurable]
    · rfl
    · exact (Real.measurable_log.comp
        (continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  have h₁ := hg.continuousAt.tendsto.comp verticalHeight_tendsto
  simp only [Function.comp_def,heq₀,heqn] at h₁
  have h₁' := continuous_coe_real_ereal.continuousAt.tendsto.comp h₁
  let M₀ := ‖H‖*‖(1 : PlaneOperator)‖
  have hA : ∃ M : ℝ, ∀ᵐ t ∂siteEnergyMeasure H hH, t ∈ Icc (-M) M := by
    refine ⟨M₀,?_⟩
    rw [siteEnergyMeasure]
    apply (ae_map_iff (p := fun t : ℝ => t ∈ Icc (-M₀) M₀)
      continuous_subtype_val.measurable.aemeasurable measurableSet_Icc).2
    exact Eventually.of_forall fun t => abs_le.mp (by
      rw [← Real.norm_eq_abs]
      exact spectrum.norm_le_norm_mul_of_mem t.property)
  obtain ⟨M,hM⟩ := hA
  exact tendsto_nhds_unique h₁' (siteLogPotential_vertical_tendsto _ hM)

theorem cfcHom_gap_inverse (H : PlaneOperator) (hH : IsSelfAdjoint H)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ H) :
    cfcHom hH (⟨fun t : spectrum ℝ H => (E-(t : ℝ))⁻¹,
      (continuous_const.sub continuous_subtype_val).inv₀ (fun t => sub_ne_zero.mpr
        (fun h => real_not_mem_spectrum_of_complex hE (by rw [show E = (t : ℝ) from h]; exact t.property)))⟩) =
      resolvent H (E : ℂ) := by
  let g : C(spectrum ℝ H,ℝ) := ⟨fun t => (E-(t : ℝ))⁻¹,
      (continuous_const.sub continuous_subtype_val).inv₀ (fun t => sub_ne_zero.mpr
        (fun h => real_not_mem_spectrum_of_complex hE (by rw [show E = (t : ℝ) from h]; exact t.property)))⟩
  let f : C(spectrum ℝ H,ℝ) := algebraMap ℝ _ E - ContinuousMap.id ℝ |>.comp
    ⟨Subtype.val,continuous_subtype_val⟩
  have hf : cfcHom hH f = algebraMap ℂ PlaneOperator (E : ℂ)-H := by
    have he : f = algebraMap ℝ _ E - (.restrict (spectrum ℝ H) (.id ℝ) : C(spectrum ℝ H,ℝ)) := rfl
    have hscalar : cfcHom hH (algebraMap ℝ C(spectrum ℝ H,ℝ) E) = (algebraMap ℝ PlaneOperator E) :=
      (cfcHom hH).commutes E
    rw [he,map_sub,hscalar,cfcHom_id]
    change algebraMap ℝ PlaneOperator E-H = algebraMap ℂ PlaneOperator (algebraMap ℝ ℂ E)-H
    rw [← IsScalarTower.algebraMap_apply ℝ ℂ PlaneOperator]
  have hfg : f*g = 1 := by
    ext t
    change (E-(t : ℝ))*(E-(t : ℝ))⁻¹ = 1
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (fun h => real_not_mem_spectrum_of_complex hE (by rw [show E = (t : ℝ) from h]; exact t.property)))
  have hprod := congrArg (cfcHom hH) hfg
  rw [map_mul,map_one,hf] at hprod
  let u := (spectrum.notMem_iff.mp hE).unit
  have hprod' : (u : PlaneOperator)*cfcHom hH g = 1 := by
    simpa only [u,IsUnit.unit_spec] using hprod
  change cfcHom hH g = _
  rw [spectrum.resolvent_eq (spectrum.notMem_iff.mp hE)]
  change cfcHom hH g = (↑u⁻¹ : PlaneOperator)
  calc
    _ = (↑u⁻¹ : PlaneOperator)*((u : PlaneOperator)*cfcHom hH g) := by rw [← mul_assoc,Units.inv_mul,one_mul]
    _ = _ := by rw [hprod',mul_one]

#print axioms gapLogPotential_eq_siteLogPotential
#print axioms cfcHom_gap_inverse
end ExtendedHarper
