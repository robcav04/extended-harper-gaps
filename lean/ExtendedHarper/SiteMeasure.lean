import ExtendedHarper.Statement
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Construct the site probability from the origin vector and the continuous
functional calculus. This does not presuppose atomlessness or the floor. -/

noncomputable section

open MeasureTheory
open scoped CompactlySupported

namespace ExtendedHarper

local instance : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator

instance compactPlaneSpectrum (H : PlaneOperator) : CompactSpace (spectrum ℝ H) :=
  isCompact_iff_compactSpace.mp (spectrum.isCompact H)

theorem norm_origin : ‖origin‖ = 1 := by
  unfold origin
  rw [lp.norm_single (by norm_num), norm_one]

def siteMeanReal : PlaneOperator →ₗ[ℝ] ℝ where
  toFun A := (inner ℂ origin (A origin)).re
  map_add' A B := by simp [add_apply, inner_add_right]
  map_smul' r A := by
    change (inner ℂ origin ((r : ℂ) • A origin)).re =
      r * (inner ℂ origin (A origin)).re
    rw [inner_smul_right]
    simp [Complex.mul_re]

@[simp] theorem siteMeanReal_one : siteMeanReal (1 : PlaneOperator) = 1 := by
  change (inner ℂ origin origin).re = 1
  rw [inner_self_eq_norm_sq_to_K, norm_origin]
  simp

theorem siteMeanReal_nonneg (A : PlaneOperator) (hA : 0 ≤ A) : 0 ≤ siteMeanReal A :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right origin

def forgetSupport {X : Type*} [TopologicalSpace X] : C_c(X, ℝ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := f.toContinuousMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cfcHom_site_nonneg (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (f : C(spectrum ℝ H, ℝ)) (hf : 0 ≤ f) : 0 ≤ siteMeanReal (cfcHom hH f) := by
  let g : C(spectrum ℝ H, ℝ) := ⟨fun x => Real.sqrt (f x),
    Real.continuous_sqrt.comp f.continuous⟩
  have hs : star g * g = f := by
    ext x
    change Real.sqrt (f x) * Real.sqrt (f x) = f x
    exact Real.mul_self_sqrt (hf x)
  rw [← hs, map_mul, map_star]
  exact siteMeanReal_nonneg _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _))

def siteSpectralFunctional (H : PlaneOperator) (hH : IsSelfAdjoint H) :
    C_c(spectrum ℝ H, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    (siteMeanReal.comp ((cfcHom hH).toLinearMap.comp forgetSupport))
    (fun f hf => cfcHom_site_nonneg H hH f.toContinuousMap (fun x => hf x))

def siteMeasure (H : PlaneOperator) (hH : IsSelfAdjoint H) : Measure (spectrum ℝ H) :=
  RealRMK.rieszMeasure (siteSpectralFunctional H hH)

theorem integral_siteMeasure (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (f : C_c(spectrum ℝ H, ℝ)) :
    ∫ x, f x ∂ siteMeasure H hH = siteMeanReal (cfcHom hH f.toContinuousMap) :=
  RealRMK.integral_rieszMeasure _ _

instance (H : PlaneOperator) (hH : IsSelfAdjoint H) :
    IsProbabilityMeasure (siteMeasure H hH) := by
  let oneCC : C_c(spectrum ℝ H, ℝ) :=
    ⟨1, HasCompactSupport.of_compactSpace _⟩
  have h := integral_siteMeasure H hH oneCC
  change (∫ _x, (1 : ℝ) ∂siteMeasure H hH) =
    siteMeanReal (cfcHom hH (1 : C(spectrum ℝ H, ℝ))) at h
  have h' : (siteMeasure H hH).real Set.univ = 1 := by
    simpa [integral_const, forgetSupport, siteMeanReal_one] using h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h'⟩

/-- The DOS candidate as a measure on the energy line. -/
def siteEnergyMeasure (H : PlaneOperator) (hH : IsSelfAdjoint H) : Measure ℝ :=
  Measure.map (Subtype.val : spectrum ℝ H → ℝ) (siteMeasure H hH)

instance (H : PlaneOperator) (hH : IsSelfAdjoint H) :
    IsProbabilityMeasure (siteEnergyMeasure H hH) :=
  by unfold siteEnergyMeasure; infer_instance

#print axioms integral_siteMeasure


theorem integral_siteEnergyMeasure_continuous (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ e, f e ∂siteEnergyMeasure H hH = siteMeanReal (cfc f H) := by
  rw [siteEnergyMeasure, MeasureTheory.integral_map
    continuous_subtype_val.measurable.aemeasurable hf.aestronglyMeasurable]
  let g : C_c(spectrum ℝ H, ℝ) := ⟨⟨fun x => f x, hf.comp continuous_subtype_val⟩,
    HasCompactSupport.of_compactSpace _⟩
  rw [cfc_apply f H hH hf.continuousOn]
  exact integral_siteMeasure H hH g

theorem continuous_countCutoff (E : ℝ) (n : ℕ) : Continuous (countCutoff E n) := by
  unfold countCutoff
  fun_prop

theorem countCutoff_nonneg (E : ℝ) (n : ℕ) (e : ℝ) : 0 ≤ countCutoff E n e :=
  le_max_left _ _

theorem countCutoff_le_one (E : ℝ) (n : ℕ) (e : ℝ) : countCutoff E n e ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem countCutoff_eq_one_of_le {E e : ℝ} (he : e ≤ E) (n : ℕ) :
    countCutoff E n e = 1 := by
  have hh : (n + 1 : ℝ) * (e-E) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he)
  unfold countCutoff
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem countCutoff_antitone (E e : ℝ) : Antitone (fun n => countCutoff E n e) := by
  intro i j hij
  by_cases he : e ≤ E
  · simp only [countCutoff_eq_one_of_le he, le_refl]
  · have he' := sub_nonneg.mpr (le_of_lt (lt_of_not_ge he))
    have hj : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h := mul_le_mul_of_nonneg_right (add_le_add_right hj 1) he'
    exact max_le_max_left _ (min_le_min_left _ (by linarith : 1 - (j+1 : ℝ)*(e-E) ≤ 1 - (i+1 : ℝ)*(e-E)))

theorem countCutoff_tendsto (E e : ℝ) :
    Filter.Tendsto (fun n : ℕ => countCutoff E n e) Filter.atTop
      (nhds ((Set.Iic E).indicator (fun _ => (1 : ℝ)) e)) := by
  by_cases he : e ≤ E
  · have he' : e ∈ Set.Iic E := he
    rw [Set.indicator_of_mem he']
    simpa only [countCutoff_eq_one_of_le he] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1))
  · have hd : 0 < e - E := sub_pos.mpr (lt_of_not_ge he)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (e - E))
    have hz : ∀ᶠ n : ℕ in Filter.atTop, countCutoff E n e = 0 := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hmul : 1 ≤ (n+1 : ℝ)*(e-E) := le_of_lt <|
        (div_lt_iff₀ hd).mp (by linarith : 1 / (e-E) < (n+1 : ℝ))
      unfold countCutoff
      have hlow : 1 - (n+1 : ℝ)*(e-E) ≤ 0 := by linarith
      rw [min_eq_right (by linarith), max_eq_left hlow]
    have hE : e ∉ Set.Iic E := he
    rw [Set.indicator_of_notMem hE]
    exact Filter.Tendsto.congr' (hz.mono (fun _ h => h.symm)) tendsto_const_nhds

/-- The functional-calculus definition of the integrated count really is the
closed CDF of the origin spectral probability, with no atomlessness premise. -/
theorem integratedCount_eq_siteCDF (H : PlaneOperator) (hH : IsSelfAdjoint H) (E : ℝ) :
    integratedCount H E = (siteEnergyMeasure H hH).real (Set.Iic E) := by
  let μ := siteEnergyMeasure H hH
  have hi (n : ℕ) : Integrable (countCutoff E n) μ := by
    apply (integrable_const (1 : ℝ)).mono' (continuous_countCutoff E n).aestronglyMeasurable
    filter_upwards [] with e
    rw [Real.norm_of_nonneg (countCutoff_nonneg E n e)]
    exact countCutoff_le_one E n e
  have hEq (n : ℕ) : (inner ℂ origin (cfc (countCutoff E n) H origin)).re =
      ∫ e, countCutoff E n e ∂μ := by
    exact (integral_siteEnergyMeasure_continuous H hH _ (continuous_countCutoff E n)).symm
  unfold integratedCount
  simp_rw [hEq]
  have hanti : Antitone (fun n : ℕ => ∫ e, countCutoff E n e ∂μ) := by
    intro i j hij
    exact integral_mono (hi _) (hi _) (fun e => countCutoff_antitone E e hij)
  have hbelow : BddBelow (Set.range (fun n : ℕ => ∫ e, countCutoff E n e ∂μ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact integral_nonneg (fun e => countCutoff_nonneg E n e)⟩
  apply tendsto_nhds_unique (tendsto_atTop_ciInf hanti hbelow)
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (fun n => (continuous_countCutoff E n).aestronglyMeasurable) (integrable_const _)
    (fun n => Filter.Eventually.of_forall (fun e => by
      rw [Real.norm_of_nonneg (countCutoff_nonneg E n e)]
      exact countCutoff_le_one E n e))
    (Filter.Eventually.of_forall (countCutoff_tendsto E))
  simpa only [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply_univ, μ] using ht

#print axioms integratedCount_eq_siteCDF

end ExtendedHarper
