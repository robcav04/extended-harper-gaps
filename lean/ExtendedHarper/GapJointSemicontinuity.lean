import ExtendedHarper.GapLogDerivative
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! Joint upper semicontinuity for the closing-limit argument in §5. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ContinuousFunctionalCalculus
namespace ExtendedHarper
set_option maxHeartbeats 1200000

local instance gapJointPlaneRealAlgebra : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator

private def hardLogTest (n : ℕ) (u : ℝ) := Real.log (max (verticalHeight n) |u|)

private theorem hardLogTest_continuous (n : ℕ) : Continuous (hardLogTest n) := by
  apply (continuous_const.max continuous_abs).log
  intro u
  exact (lt_of_lt_of_le (verticalHeight_pos n) (le_max_left _ _)).ne'

private theorem hardLogTest_trace (H : PlaneOperator) (hH : IsSelfAdjoint H) (E : ℝ) (n : ℕ) :
    (∫ e, hardLogTest n (E-e) ∂siteEnergyMeasure H hH) =
      (originTrace (cfc (hardLogTest n) (algebraMap ℝ PlaneOperator E-H))).re := by
  let f := fun e : ℝ => E-e
  have hf : Continuous f := continuous_const.sub continuous_id
  have hg := hardLogTest_continuous n
  let g : C(spectrum ℝ H,ℝ) :=
    ⟨fun e => hardLogTest n (f e), (hg.comp hf).comp continuous_subtype_val⟩
  let gcc : C_c(spectrum ℝ H,ℝ) := ⟨g,HasCompactSupport.of_compactSpace _⟩
  rw [siteEnergyMeasure,integral_map continuous_subtype_val.measurable.aemeasurable]
  · change (∫ e, gcc e ∂siteMeasure H hH) = _
    rw [integral_siteMeasure H hH gcc]
    have hinner : cfc f H = algebraMap ℝ PlaneOperator E-H := by
      rw [show f = fun z : ℝ => (fun _ : ℝ => E) z - id z from rfl]
      rw [cfc_sub (fun _ : ℝ => E) (id : ℝ → ℝ) H
        continuous_const.continuousOn continuous_id.continuousOn, cfc_const E H hH,cfc_id ℝ H hH]
    rw [← hinner,← cfc_comp (hardLogTest n) f H hH hg.continuousOn hf.continuousOn,
      cfc_apply _ _ hH (hg.comp hf).continuousOn,originTrace_eq_inner]
    rfl
  · exact (hg.comp hf).measurable.aestronglyMeasurable

private theorem hardLogTest_integrable {ν : Measure ℝ} [IsFiniteMeasure ν] {M : ℝ}
    (hν : ∀ᵐ e ∂ν, e ∈ Icc (-M) M) (E : ℝ) (n : ℕ) :
    Integrable (fun e => hardLogTest n (E-e)) ν :=
  integrable_continuous_of_ae_compact isCompact_Icc hν
    ((hardLogTest_continuous n).comp (continuous_const.sub continuous_id))

private theorem hardLogIntegrals_antitone {ν : Measure ℝ} [IsFiniteMeasure ν] {M : ℝ}
    (hν : ∀ᵐ e ∂ν, e ∈ Icc (-M) M) (E : ℝ) :
    Antitone (fun n => ∫ e, hardLogTest n (E-e) ∂ν) := by
  intro a b hab
  apply integral_mono (hardLogTest_integrable hν E b) (hardLogTest_integrable hν E a)
  intro e
  exact Real.log_le_log ((verticalHeight_pos b).trans_le (le_max_left _ _))
    (max_le_max (verticalHeight_antitone hab) le_rfl)

private theorem siteLogPotential_eq_hard_iInf (ν : Measure ℝ) [IsFiniteMeasure ν] {M : ℝ}
    (hν : ∀ᵐ e ∂ν, e ∈ Icc (-M) M) (E : ℝ) :
    siteLogPotential ν E = ⨅ n : ℕ, (((∫ e, hardLogTest n (E-e) ∂ν) : ℝ) : EReal) := by
  apply le_antisymm
  · apply le_iInf
    intro n
    let c (m : ℕ) : ℝ := Real.log (1 + verticalHeight m / verticalHeight n)
    have hc : Tendsto c atTop (𝓝 0) := by
      have hh : Tendsto verticalHeight atTop (𝓝 0) := by
        simpa only [Function.comp_def, verticalEnergy_im, Complex.ofReal_im] using
          (Complex.continuous_im.tendsto (E : ℂ)).comp (verticalEnergy_tendsto E)
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).add (hh.div_const (verticalHeight n))
      simp only [zero_div,add_zero] at ht
      simpa only [Function.comp_def,c,Real.log_one] using (Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)).tendsto.comp ht
    have hpt (m : ℕ) (e : ℝ) :
        Real.log ‖verticalEnergy E m - (e : ℂ)‖ ≤ hardLogTest n (E-e) + c m := by
      let X := max (verticalHeight n) |E-e|
      have hX : 0 < X := (verticalHeight_pos n).trans_le (le_max_left _ _)
      have hY : 0 < 1 + verticalHeight m / verticalHeight n := add_pos zero_lt_one
        (div_pos (verticalHeight_pos m) (verticalHeight_pos n))
      change _ ≤ Real.log X + Real.log (1 + verticalHeight m / verticalHeight n)
      rw [← Real.log_mul hX.ne' hY.ne']
      apply Real.log_le_log (norm_pos_iff.mpr (sub_real_ne_zero_of_im (verticalEnergy_im_ne_zero E m) e))
      calc
        ‖verticalEnergy E m - (e : ℂ)‖ ≤ |E-e| + verticalHeight m := by
          have heq : verticalEnergy E m - (e : ℂ) =
              ((E-e : ℝ) : ℂ) + (verticalHeight m : ℂ) * Complex.I := by
            push_cast
            unfold verticalEnergy
            ring
          rw [heq]
          have h := norm_add_le ((E-e : ℝ) : ℂ) ((verticalHeight m : ℂ) * Complex.I)
          rwa [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos (verticalHeight_pos m)] at h
        _ ≤ X + X * (verticalHeight m / verticalHeight n) := by
          apply add_le_add (le_max_right _ _)
          calc
            verticalHeight m = verticalHeight n * (verticalHeight m / verticalHeight n) := by
              field_simp [(verticalHeight_pos n).ne']
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _)
              (div_pos (verticalHeight_pos m) (verticalHeight_pos n)).le
        _ = _ := by ring
    have hts : Tendsto (fun m => (((∫ e, hardLogTest n (E-e) ∂ν) +
        (ν Set.univ).toReal * c m : ℝ) : EReal)) atTop
        (𝓝 (((∫ e, hardLogTest n (E-e) ∂ν) : ℝ) : EReal)) := by
      have hc' := (tendsto_const_nhds (x := ∫ e, hardLogTest n (E-e) ∂ν)).add
        (hc.const_mul (ν Set.univ).toReal)
      simpa [Function.comp_def] using (continuous_coe_real_ereal.tendsto _).comp hc'
    apply le_of_tendsto_of_tendsto' (siteLogPotential_vertical_tendsto ν hν) hts
    intro m
    apply EReal.coe_le_coe_iff.mpr
    unfold siteLogPotentialOffReal
    calc
      _ ≤ ∫ e, (hardLogTest n (E-e) + c m) ∂ν :=
        integral_mono
          (integrable_continuous_of_ae_compact isCompact_Icc hν
            (continuous_log_complex_distance _ (verticalEnergy_im_ne_zero E m)))
          ((hardLogTest_integrable hν E n).add (integrable_const (c m))) (hpt m)
      _ = _ := by
        rw [integral_add (hardLogTest_integrable hν E n) (integrable_const (c m)),integral_const]
        rfl
  · unfold siteLogPotential
    apply le_iInf
    intro n
    apply (iInf_le _ n).trans
    apply EReal.coe_le_coe_iff.mpr
    unfold siteLogPotentialOffReal
    apply integral_mono (hardLogTest_integrable hν E n)
      (integrable_continuous_of_ae_compact isCompact_Icc hν
        (continuous_log_complex_distance _ (verticalEnergy_im_ne_zero E n)))
    intro e
    apply Real.log_le_log ((verticalHeight_pos n).trans_le (le_max_left _ _))
    apply max_le
    · simpa [Complex.sub_im, verticalEnergy_im, abs_of_pos (verticalHeight_pos n)] using
        Complex.abs_im_le_norm (verticalEnergy E n - (e : ℂ))
    · simpa [verticalEnergy, Complex.mul_re] using
        Complex.abs_re_le_norm (verticalEnergy E n - (e : ℂ))

/-- The hard logarithmic cutoffs decrease to the same extended-real
site potential as the vertical regularization used in §4. -/
theorem siteLogPotential_hard_cutoff_tendsto (ν : Measure ℝ) [IsFiniteMeasure ν] {M : ℝ}
    (hν : ∀ᵐ e ∂ν, e ∈ Icc (-M) M) (E : ℝ) :
    Tendsto (fun n : ℕ =>
      (((∫ e, Real.log (max (verticalHeight n) |E-e|) ∂ν) : ℝ) : EReal))
      atTop (𝓝 (siteLogPotential ν E)) := by
  rw [siteLogPotential_eq_hard_iInf ν hν E]
  exact tendsto_atTop_iInf (fun _ _ hab => EReal.coe_le_coe_iff.mpr
    (hardLogIntegrals_antitone hν E hab))

/-- Lowering the manuscript's hard cutoff gives a decreasing sequence of
continuous functions whose infimum is the actual site log potential. -/
theorem upperSemicontinuous_siteLogPotential_path {H : ℝ → PlaneOperator} (hc : Continuous H)
    (hH : ∀ s, IsSelfAdjoint (H s)) :
    UpperSemicontinuous (fun z : ℝ × ℝ =>
      siteLogPotential (siteEnergyMeasure (H z.1) (hH z.1)) z.2) := by
  have hrep (z : ℝ × ℝ) := siteLogPotential_eq_hard_iInf
    (siteEnergyMeasure (H z.1) (hH z.1)) (M := ‖H z.1‖*‖(1 : PlaneOperator)‖) (by
      rw [siteEnergyMeasure]
      apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).2
      exact Eventually.of_forall fun e => abs_le.mp (by
        simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_mul_of_mem e.property))
    z.2
  simp_rw [hrep]
  apply upperSemicontinuous_iInf
  intro n
  apply Continuous.upperSemicontinuous
  apply continuous_coe_real_ereal.comp
  simp_rw [hardLogTest_trace]
  let A : ℝ × ℝ → PlaneOperator := fun z => algebraMap ℝ PlaneOperator z.2-H z.1
  have hA : Continuous A :=
    ((continuous_algebraMap ℝ PlaneOperator).comp continuous_snd).sub (hc.comp continuous_fst)
  have hs (z : ℝ × ℝ) : IsSelfAdjoint (A z) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    have hsc : IsSelfAdjoint (algebraMap ℝ PlaneOperator z.2) := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ PlaneOperator,Algebra.algebraMap_eq_smul_one]
      exact (show IsSelfAdjoint (z.2 : ℂ) by simp [isSelfAdjoint_iff]).smul (IsSelfAdjoint.one PlaneOperator)
    change (algebraMap ℝ PlaneOperator z.2 - H z.1).adjoint = _
    rw [map_sub,ContinuousLinearMap.isSelfAdjoint_iff'.mp hsc,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (hH z.1)]
  have hf := Continuous.cfc_of_mem_nhdsSet (s := univ) (hardLogTest n) (by simp) hA hs
    (hardLogTest_continuous n).continuousOn
  exact Complex.continuous_re.comp (originTrace.continuous.comp hf)

#print axioms siteLogPotential_hard_cutoff_tendsto
#print axioms upperSemicontinuous_siteLogPotential_path
end ExtendedHarper
