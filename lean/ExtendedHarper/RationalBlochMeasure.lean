import ExtendedHarper.RationalBlochEigenvalues
import ExtendedHarper.JacobiSiteMeasure

/-! The averaged empirical eigenvalue probability is exactly the
magnetic site probability. Identify them by the checked normalized
trace moments and compact-support polynomial approximation. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter
open scoped Matrix ENNReal

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

abbrev blochHaar : Measure BlochTorus := (μ₀).prod (μ₀)

def blochEigenvalueMeasure (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (j : Fin q) : Measure ℝ :=
  Measure.map (blochEigenvalue p q hq t j) blochHaar

instance (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (j : Fin q) :
    IsProbabilityMeasure (blochEigenvalueMeasure p q hq t j) := by
  unfold blochEigenvalueMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_blochEigenvalue p q hq t j).measurable.aemeasurable).2 inferInstance

def blochEnergyMeasure (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) : Measure ℝ :=
  (q : ℝ≥0∞)⁻¹ • ∑ j : Fin q, blochEigenvalueMeasure p q hq t j

instance (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) :
    IsProbabilityMeasure (blochEnergyMeasure p q hq t) := by
  constructor
  have hq' : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [blochEnergyMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
    measure_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel hq' (ENNReal.natCast_ne_top q)

theorem integrable_blochEigenvalue_comp (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (j : Fin q) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun k => f (blochEigenvalue p q hq t j k)) blochHaar :=
  (hf.comp (continuous_blochEigenvalue p q hq t j)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_blochEnergyMeasure (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ e, f e ∂blochEnergyMeasure p q hq t =
      (q : ℝ)⁻¹ * ∑ j : Fin q, ∫ k, f (blochEigenvalue p q hq t j k) ∂blochHaar := by
  have hi (j : Fin q) : Integrable f (blochEigenvalueMeasure p q hq t j) :=
    (integrable_map_measure hf.aestronglyMeasurable
      (continuous_blochEigenvalue p q hq t j).measurable.aemeasurable).2
      (integrable_blochEigenvalue_comp p q hq t j f hf)
  rw [blochEnergyMeasure,integral_smul_measure,integral_finsetSum_measure (fun j _ => hi j)]
  simp_rw [blochEigenvalueMeasure,integral_map
    (continuous_blochEigenvalue p q hq t _).measurable.aemeasurable hf.aestronglyMeasurable]
  simp [smul_eq_mul]

theorem blochEnergyMeasure_pow (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (n : ℕ) :
    (∫ e : ℝ, e^n ∂blochEnergyMeasure p q hq t) =
      (originTrace ((hamiltonian (rationalFlux p q) t)^n)).re := by
  rw [integral_blochEnergyMeasure p q hq t _ (by fun_prop)]
  let F (k : BlochTorus) : ℂ := Matrix.trace (boundaryTorusBlock p q hq t k.1 k.2 ^ n)
  have hd (k : BlochTorus) : F k = ∑ j : Fin q, (blochEigenvalue p q hq t j k : ℂ)^n :=
    trace_pow_eq_sum_eigenvalue_pow _ (boundaryTorusBlock_isHermitian p q hq t k) n
  have hI (j : Fin q) : Integrable (fun k => (blochEigenvalue p q hq t j k : ℂ)^n) blochHaar := by
    have hc := ((Complex.continuous_ofReal.comp (continuous_blochEigenvalue p q hq t j)).pow n)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF : Integrable F blochHaar := by
    rw [show F = fun k => ∑ j : Fin q, (blochEigenvalue p q hq t j k : ℂ)^n from funext hd]
    exact integrable_finsetSum _ (fun j _ => hI j)
  have hprod := (rationalPlane_pow_eq_bloch_trace_mean p q hq t n).trans
    (integral_prod_symm F hF).symm
  change (q : ℂ)*_ = ∫ k, F k ∂blochHaar at hprod
  simp_rw [hd] at hprod
  rw [integral_finsetSum _ (fun j _ => hI j)] at hprod
  have hR := congrArg Complex.re hprod
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    Complex.re_sum,← Complex.ofReal_pow,integral_complex_ofReal,Complex.ofReal_re] at hR
  rw [← hR,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0),one_mul]

theorem siteEnergyMeasure_eq_blochEnergyMeasure (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) :
    siteEnergyMeasure (hamiltonian (rationalFlux p q) t) (hamiltonian_selfAdjoint (rationalFlux p q) t) =
      blochEnergyMeasure p q hq t := by
  let A := hamiltonian (rationalFlux p q) t
  let hA := hamiltonian_selfAdjoint (rationalFlux p q) t
  have hbdd : ∃ K : ℝ, ∀ j k, |blochEigenvalue p q hq t j k| ≤ K := by
    have hb (j : Fin q) : ∃ K : ℝ, ∀ k, |blochEigenvalue p q hq t j k| ≤ K := by
      obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (continuous_blochEigenvalue p q hq t j).abs.continuousOn
      exact ⟨_,fun l => hk (Set.mem_univ l)⟩
    choose K hK using hb
    refine ⟨∑ j : Fin q, K j, fun j k => (hK j k).trans ?_⟩
    exact Finset.single_le_sum (fun i _ => (abs_nonneg _).trans (hK i k)) (Finset.mem_univ _)
  obtain ⟨K,hK⟩ := hbdd
  let M := max K (‖A‖*‖(1 : PlaneOperator)‖)
  have hplane : ∀ᵐ e ∂siteEnergyMeasure A hA, e ∈ Set.Icc (-M) M := by
    rw [siteEnergyMeasure]
    apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).2
    exact Eventually.of_forall fun e => abs_le.mp
      ((by simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_mul_of_mem e.property :
        |e.val| ≤ ‖A‖*‖(1 : PlaneOperator)‖).trans (le_max_right _ _))
  have hb : ∀ᵐ e ∂blochEnergyMeasure p q hq t, e ∈ Set.Icc (-M) M := by
    rw [ae_iff]
    simp only [blochEnergyMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    have hz (j : Fin q) :
        blochEigenvalueMeasure p q hq t j {e | ¬ e ∈ Set.Icc (-M) M} = 0 := by
      change blochEigenvalueMeasure p q hq t j (Set.Icc (-M) M)ᶜ = 0
      rw [blochEigenvalueMeasure,Measure.map_apply
        (continuous_blochEigenvalue p q hq t j).measurable isClosed_Icc.measurableSet.compl]
      have he : (blochEigenvalue p q hq t j) ⁻¹' {e | ¬ e ∈ Set.Icc (-M) M} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro k hn
        exact hn (abs_le.mp ((hK j k).trans (le_max_left _ _)))
      rw [show (blochEigenvalue p q hq t j) ⁻¹' (Set.Icc (-M) M)ᶜ = ∅ from he,measure_empty]
    simp only [hz,Finset.sum_const_zero,mul_zero]
  apply compact_probability_eq_of_moments _ _ M hplane hb
  intro n
  rw [integral_siteEnergyMeasure_continuous A hA _ (by fun_prop),cfc_pow_id (R := ℝ) _ n hA,
    blochEnergyMeasure_pow,originTrace_eq_inner]
  rfl

#print axioms siteEnergyMeasure_eq_blochEnergyMeasure

end ExtendedHarper
