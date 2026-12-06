import ExtendedHarper.JacobiMoments
import ExtendedHarper.DirectIntegralSpectrum
import ExtendedHarper.FiniteSquareLimit
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! The row site probability from the longitudinal rowOrigin, with the same
continuous-calculus construction as the plane probability. -/

noncomputable section

open MeasureTheory Set Filter
open scoped CompactlySupported ENNReal

namespace ExtendedHarper

instance rowRealCFC : ContinuousFunctionalCalculus ℝ RowOperator IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := RowOperator)

local instance : NormedAlgebra ℝ RowOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ RowOperator

instance compactRowSpectrum (H : RowOperator) : CompactSpace (spectrum ℝ H) :=
  isCompact_iff_compactSpace.mp (spectrum.isCompact H)

theorem norm_rowOrigin : ‖rowOrigin‖ = 1 := by
  unfold rowOrigin
  rw [lp.norm_single (by norm_num), norm_one]

def rowMeanReal : RowOperator →ₗ[ℝ] ℝ where
  toFun A := (inner ℂ rowOrigin (A rowOrigin)).re
  map_add' A B := by simp [add_apply, inner_add_right]
  map_smul' r A := by
    change (inner ℂ rowOrigin ((r : ℂ) • A rowOrigin)).re =
      r * (inner ℂ rowOrigin (A rowOrigin)).re
    rw [inner_smul_right]
    simp [Complex.mul_re]

@[simp] theorem rowMeanReal_one : rowMeanReal (1 : RowOperator) = 1 := by
  change (inner ℂ rowOrigin rowOrigin).re = 1
  rw [inner_self_eq_norm_sq_to_K, norm_rowOrigin]
  simp

theorem rowMeanReal_nonneg (A : RowOperator) (hA : 0 ≤ A) : 0 ≤ rowMeanReal A :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right rowOrigin

private theorem cfcHom_row_nonneg (H : RowOperator) (hH : IsSelfAdjoint H)
    (f : C(spectrum ℝ H, ℝ)) (hf : 0 ≤ f) : 0 ≤ rowMeanReal (cfcHom hH f) := by
  let g : C(spectrum ℝ H, ℝ) := ⟨fun x => Real.sqrt (f x),
    Real.continuous_sqrt.comp f.continuous⟩
  have hs : star g * g = f := by
    ext x
    change Real.sqrt (f x) * Real.sqrt (f x) = f x
    exact Real.mul_self_sqrt (hf x)
  rw [← hs, map_mul, map_star]
  exact rowMeanReal_nonneg _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _))

def rowSpectralFunctional (H : RowOperator) (hH : IsSelfAdjoint H) :
    C_c(spectrum ℝ H, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    (rowMeanReal.comp ((cfcHom hH).toLinearMap.comp forgetSupport))
    (fun f hf => cfcHom_row_nonneg H hH f.toContinuousMap (fun x => hf x))

def rowSiteMeasure (H : RowOperator) (hH : IsSelfAdjoint H) : Measure (spectrum ℝ H) :=
  RealRMK.rieszMeasure (rowSpectralFunctional H hH)

theorem integral_rowSiteMeasure (H : RowOperator) (hH : IsSelfAdjoint H)
    (f : C_c(spectrum ℝ H, ℝ)) :
    ∫ x, f x ∂ rowSiteMeasure H hH = rowMeanReal (cfcHom hH f.toContinuousMap) :=
  RealRMK.integral_rieszMeasure _ _

instance (H : RowOperator) (hH : IsSelfAdjoint H) :
    IsProbabilityMeasure (rowSiteMeasure H hH) := by
  let oneCC : C_c(spectrum ℝ H, ℝ) :=
    ⟨1, HasCompactSupport.of_compactSpace _⟩
  have h := integral_rowSiteMeasure H hH oneCC
  change (∫ _x, (1 : ℝ) ∂rowSiteMeasure H hH) =
    rowMeanReal (cfcHom hH (1 : C(spectrum ℝ H, ℝ))) at h
  have h' : (rowSiteMeasure H hH).real Set.univ = 1 := by
    simpa [integral_const, forgetSupport, rowMeanReal_one] using h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h'⟩

/-- The spectral probability at a longitudinal row origin, on the energy line. -/
def rowEnergyMeasure (H : RowOperator) (hH : IsSelfAdjoint H) : Measure ℝ :=
  Measure.map (Subtype.val : spectrum ℝ H → ℝ) (rowSiteMeasure H hH)

instance (H : RowOperator) (hH : IsSelfAdjoint H) :
    IsProbabilityMeasure (rowEnergyMeasure H hH) :=
  by unfold rowEnergyMeasure; infer_instance

#print axioms integral_rowSiteMeasure


theorem integral_rowEnergyMeasure_continuous (H : RowOperator) (hH : IsSelfAdjoint H)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ e, f e ∂rowEnergyMeasure H hH = rowMeanReal (cfc f H) := by
  rw [rowEnergyMeasure, MeasureTheory.integral_map
    continuous_subtype_val.measurable.aemeasurable hf.aestronglyMeasurable]
  let g : C_c(spectrum ℝ H, ℝ) := ⟨⟨fun x => f x, hf.comp continuous_subtype_val⟩,
    HasCompactSupport.of_compactSpace _⟩
  rw [cfc_apply f H hH hf.continuousOn]
  exact integral_rowSiteMeasure H hH g

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem rowMeanReal_eq_eval (A : RowOperator) : rowMeanReal A = (A rowOrigin 0).re := by
  change (inner ℂ (lp.single 2 (0 : ℤ) (1 : ℂ) : Row) (A rowOrigin)).re = _
  rw [lp.inner_single_left]
  simp

/-- The actual probability at the origin of an eastward row. -/
def eastwardRowMeasure (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) : Measure ℝ :=
  rowEnergyMeasure (eastwardJacobiOperator α t φ) (eastwardJacobiOperator_selfAdjoint α t φ)

instance (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) :
    IsProbabilityMeasure (eastwardRowMeasure α t φ) := by
  unfold eastwardRowMeasure
  infer_instance

private theorem integral_eastwardRow_pow (α : ℝ) (t : Hoppings) (k : ℕ) (φ : AddCircle PhasePeriod) :
    (∫ e : ℝ, e^k ∂eastwardRowMeasure α t φ) =
      ((((eastwardJacobiOperator α t φ)^k) rowOrigin) 0).re := by
  rw [eastwardRowMeasure, integral_rowEnergyMeasure_continuous _ _ _ (by fun_prop),
    cfc_pow_id (R := ℝ) _ k (eastwardJacobiOperator_selfAdjoint α t φ), rowMeanReal_eq_eval]

private theorem continuous_integral_eastwardRow_pow (α : ℝ) (t : Hoppings) (k : ℕ) :
    Continuous (fun φ => ∫ e : ℝ, e^k ∂eastwardRowMeasure α t φ) := by
  simp_rw [integral_eastwardRow_pow]
  have hh : Continuous (fun φ => ((eastwardJacobiOperator α t φ)^k) rowOrigin) :=
    ((eastwardJacobiOperator_continuous α t).pow k).clm_apply continuous_const
  exact Complex.continuous_re.comp ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 0).continuous.comp hh)

private theorem phase_mean_pow (α : ℝ) (t : Hoppings) (k : ℕ) :
    (∫ e : ℝ, e^k ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) =
      ∫ φ, (∫ e : ℝ, e^k ∂eastwardRowMeasure α t φ) ∂μ₀ := by
  rw [integral_siteEnergyMeasure_continuous _ _ _ (by fun_prop),
    cfc_pow_id (R := ℝ) _ k (hamiltonian_selfAdjoint α t)]
  simp_rw [integral_eastwardRow_pow]
  have h := congrArg Complex.re (originTrace_pow_eq_phase_mean α t k)
  rw [originTrace_eq_inner] at h
  have hh : Continuous (fun φ => (((eastwardJacobiOperator α t φ)^k) rowOrigin) 0) :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 0).continuous.comp
      (((eastwardJacobiOperator_continuous α t).pow k).clm_apply continuous_const)
  exact h.trans (integral_re (hh.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

private theorem exists_common_row_interval (α : ℝ) (t : Hoppings) :
    ∃ M : ℝ,
      (∀ᵐ e ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t), e ∈ Icc (-M) M) ∧
      ∀ φ, ∀ᵐ e ∂eastwardRowMeasure α t φ, e ∈ Icc (-M) M := by
  have hc := (eastwardJacobiOperator_continuous α t).norm.mul
    (continuous_const (y := ‖(1 : RowOperator)‖))
  obtain ⟨ψ, _, hψ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  let M := max (‖hamiltonian α t‖ * ‖(1 : PlaneOperator)‖)
    (‖eastwardJacobiOperator α t ψ‖ * ‖(1 : RowOperator)‖)
  refine ⟨M, ?_, ?_⟩
  · rw [siteEnergyMeasure]
    apply (ae_map_iff continuous_subtype_val.aemeasurable
      (show MeasurableSet (Icc (-M) M) from isClosed_Icc.measurableSet)).2
    exact Eventually.of_forall fun e => by
      apply abs_le.mp
      have h := spectrum.norm_le_norm_mul_of_mem e.property
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
  · intro φ
    rw [eastwardRowMeasure, rowEnergyMeasure]
    apply (ae_map_iff continuous_subtype_val.aemeasurable
      (show MeasurableSet (Icc (-M) M) from isClosed_Icc.measurableSet)).2
    exact Eventually.of_forall fun e => by
      apply abs_le.mp
      have h := spectrum.norm_le_norm_mul_of_mem e.property
      rw [Real.norm_eq_abs] at h
      exact h.trans ((hψ (Set.mem_univ φ)).trans (le_max_right _ _))

open scoped Polynomial in
private theorem integral_poly_on_interval (q : ℝ[X]) {ν : Measure ℝ} [IsFiniteMeasure ν]
    {M : ℝ} (hν : ∀ᵐ e ∂ν, e ∈ Icc (-M) M) :
    (∫ e, q.eval e ∂ν) = ∑ i ∈ q.support, q.coeff i * (∫ e : ℝ, e^i ∂ν) := by
  have hp : ∀ e : ℝ, q.eval e = ∑ i ∈ q.support, q.coeff i * e^i := fun _ => q.eval_eq_sum
  simp_rw [hp]
  rw [integral_finsetSum]
  · simp [integral_const_mul]
  · intro i _
    exact integrable_continuous_of_ae_compact isCompact_Icc hν
      (continuous_const.mul (continuous_id.pow i))

open scoped Polynomial in
private theorem continuous_integral_eastwardRow_poly (α : ℝ) (t : Hoppings) (q : ℝ[X]) :
    Continuous (fun φ => ∫ e, q.eval e ∂eastwardRowMeasure α t φ) := by
  obtain ⟨_, _, hrow⟩ := exists_common_row_interval α t
  simp_rw [fun φ => integral_poly_on_interval q (hrow φ)]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_integral_eastwardRow_pow α t k)

open scoped Polynomial in
private theorem phase_mean_poly (α : ℝ) (t : Hoppings) (q : ℝ[X]) :
    (∫ e, q.eval e ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) =
      ∫ φ, (∫ e, q.eval e ∂eastwardRowMeasure α t φ) ∂μ₀ := by
  obtain ⟨_, hplane, hrow⟩ := exists_common_row_interval α t
  rw [integral_poly_on_interval q hplane]
  simp_rw [fun φ => integral_poly_on_interval q (hrow φ)]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, phase_mean_pow]
  · intro k _
    exact (continuous_const.mul (continuous_integral_eastwardRow_pow α t k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integration of a fixed continuous test against the row site probability
is continuous in the phase, by uniform polynomial approximation. -/
theorem continuous_integral_eastwardRow (α : ℝ) (t : Hoppings) (f : ℝ → ℝ)
    (hf : Continuous f) : Continuous (fun φ => ∫ e, f e ∂eastwardRowMeasure α t φ) := by
  obtain ⟨M, _, hrow⟩ := exists_common_row_interval α t
  rw [continuous_iff_continuousAt]
  intro φ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q,hq⟩ := approximate_on_compact (Icc (-M) M) isCompact_Icc f hf.continuousOn
    (ε/3) (by positivity)
  have hconv := Metric.tendsto_nhds.mp
    ((continuous_integral_eastwardRow_poly α t q).continuousAt (x := φ)) (ε/3) (by positivity)
  filter_upwards [hconv] with ψ hψ
  have h1 := integral_dist_le_of_ae_compact isCompact_Icc (hrow ψ) hf q.continuous
    (ε/3) (fun x hx => by simpa only [norm_sub_rev] using (hq x hx).le)
  have h3 := integral_dist_le_of_ae_compact isCompact_Icc (hrow φ) hf q.continuous
    (ε/3) (fun x hx => by simpa only [norm_sub_rev] using (hq x hx).le)
  have hh := dist_triangle4 (∫ e, f e ∂eastwardRowMeasure α t ψ)
    (∫ e, q.eval e ∂eastwardRowMeasure α t ψ)
    (∫ e, q.eval e ∂eastwardRowMeasure α t φ) (∫ e, f e ∂eastwardRowMeasure α t φ)
  rw [dist_comm] at h3
  linarith

/-- All continuous tests of the plane site probability are the phase mean
of their expectations in the actual row site probabilities. -/
theorem phase_mean_site_integral (α : ℝ) (t : Hoppings) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ e, f e ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) =
      ∫ φ, (∫ e, f e ∂eastwardRowMeasure α t φ) ∂μ₀ := by
  obtain ⟨M, hplane, hrow⟩ := exists_common_row_interval α t
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q,hq⟩ := approximate_on_compact (Icc (-M) M) isCompact_Icc f hf.continuousOn
    (ε/2) (by positivity)
  have hp := integral_dist_le_of_ae_compact isCompact_Icc hplane hf q.continuous
    (ε/2) (fun x hx => by simpa only [norm_sub_rev] using (hq x hx).le)
  let G (g : ℝ → ℝ) (φ : AddCircle PhasePeriod) := ∫ e, g e ∂eastwardRowMeasure α t φ
  have hi g (hg : Continuous g) : Integrable (G g) μ₀ :=
    (continuous_integral_eastwardRow α t g hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : dist (∫ φ, G q.eval φ ∂μ₀) (∫ φ, G f φ ∂μ₀) ≤ ε/2 := by
    rw [dist_eq_norm, ← integral_sub (hi _ q.continuous) (hi _ hf)]
    suffices H : ∀ᵐ φ ∂μ₀, ‖G q.eval φ - G f φ‖ ≤ ε / 2 by
      simpa using norm_integral_le_of_norm_le_const H
    filter_upwards [] with φ
    have hh := integral_dist_le_of_ae_compact isCompact_Icc (hrow φ) hf q.continuous
      (ε/2) (fun x hx => by simpa only [norm_sub_rev] using (hq x hx).le)
    rwa [dist_comm, dist_eq_norm] at hh
  have h := dist_triangle (∫ e, f e ∂siteEnergyMeasure (hamiltonian α t)
      (hamiltonian_selfAdjoint α t)) (∫ φ, G q.eval φ ∂μ₀) (∫ φ, G f φ ∂μ₀)
  change dist _ (∫ φ, G f φ ∂μ₀) ≤ _
  rw [phase_mean_poly α t q] at hp
  linarith

#print axioms continuous_integral_eastwardRow
#print axioms phase_mean_site_integral

private theorem cutoff_integral_tendsto_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (E : ℝ) :
    Tendsto (fun n => ∫ e, countCutoff E n e ∂ν) atTop (nhds (ν.real (Iic E))) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
    (fun n => (continuous_countCutoff E n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun e => by
      rw [Real.norm_of_nonneg (countCutoff_nonneg E n e)]
      exact countCutoff_le_one E n e)
    (Eventually.of_forall (countCutoff_tendsto E))
  simpa only [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply_univ] using ht

/-- Averaging the closed row CDFs gives the plane IDS, including at
energies carrying atoms. -/
theorem integratedCount_eq_phase_mean_rowCDF (α : ℝ) (t : Hoppings) (E : ℝ) :
    integratedCount (hamiltonian α t) E =
      ∫ φ, (eastwardRowMeasure α t φ).real (Iic E) ∂μ₀ := by
  rw [integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α t)]
  apply tendsto_nhds_unique
    (cutoff_integral_tendsto_cdf (siteEnergyMeasure _ (hamiltonian_selfAdjoint α t)) E)
  simp_rw [fun n => phase_mean_site_integral α t (countCutoff E n) (continuous_countCutoff E n)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n
    exact (continuous_integral_eastwardRow α t _ (continuous_countCutoff E n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun φ => by
      suffices H : ∀ᵐ e ∂eastwardRowMeasure α t φ, ‖countCutoff E n e‖ ≤ 1 by
        simpa using norm_integral_le_of_norm_le_const H
      filter_upwards [] with e
      rw [Real.norm_of_nonneg (countCutoff_nonneg E n e)]
      exact countCutoff_le_one E n e
  · exact Eventually.of_forall fun φ => cutoff_integral_tendsto_cdf (eastwardRowMeasure α t φ) E

#print axioms integratedCount_eq_phase_mean_rowCDF

private theorem measurable_eastwardRow_CDF (α : ℝ) (t : Hoppings) (E : ℝ) :
    Measurable (fun φ => (eastwardRowMeasure α t φ).real (Iic E)) := by
  apply measurable_of_tendsto_metrizable
    (fun n => (continuous_integral_eastwardRow α t _ (continuous_countCutoff E n)).measurable)
  exact tendsto_pi_nhds.mpr fun φ =>
    cutoff_integral_tendsto_cdf (eastwardRowMeasure α t φ) E

theorem measurable_eastwardRowMeasure (α : ℝ) (t : Hoppings) :
    Measurable (eastwardRowMeasure α t) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic
  rintro _ ⟨E,rfl⟩
  have h := (measurable_eastwardRow_CDF α t E).ennreal_ofReal
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

/-- The plane site spectral probability is exactly the normalized Haar
mean of the row site spectral probabilities, as a measure on energies. -/
theorem siteEnergyMeasure_eq_bind_rows (α : ℝ) (t : Hoppings) :
    siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      Measure.bind μ₀ (eastwardRowMeasure α t) := by
  apply Measure.ext_of_Iic
  intro E
  rw [Measure.bind_apply measurableSet_Iic (measurable_eastwardRowMeasure α t).aemeasurable]
  let F φ := (eastwardRowMeasure α t φ).real (Iic E)
  have hf : Measurable F := measurable_eastwardRow_CDF α t E
  have hi : Integrable F μ₀ := by
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    filter_upwards [] with φ
    change ‖((eastwardRowMeasure α t φ) (Iic E)).toReal‖ ≤ 1
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (prob_le_one (s := Iic E))).trans_eq ENNReal.toReal_one
  have he := integratedCount_eq_phase_mean_rowCDF α t E
  rw [integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α t)] at he
  have hh := congrArg ENNReal.ofReal he
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)] at hh
  exact hh.trans (lintegral_congr fun _ => ENNReal.ofReal_toReal (measure_ne_top _ _))

#print axioms siteEnergyMeasure_eq_bind_rows
/-- Compactly supported probabilities with identical power moments agree.
The route is exactly the polynomial approximation used for the row exchange. -/
theorem compact_probability_eq_of_moments (ν ν' : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (M : ℝ)
    (hν : ∀ᵐ e ∂ν, e ∈ Icc (-M) M) (hν' : ∀ᵐ e ∂ν', e ∈ Icc (-M) M)
    (hp : ∀ n : ℕ, (∫ e : ℝ, e^n ∂ν) = ∫ e : ℝ, e^n ∂ν') : ν = ν' := by
  have htest (f : ℝ → ℝ) (hf : Continuous f) : (∫ e, f e ∂ν) = ∫ e, f e ∂ν' := by
    apply eq_of_dist_eq_zero
    apply le_antisymm _ dist_nonneg
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨q,hq⟩ := approximate_on_compact (Icc (-M) M) isCompact_Icc f hf.continuousOn
      (ε/2) (by positivity)
    have hq₁ := integral_dist_le_of_ae_compact isCompact_Icc hν q.continuous hf
      (ε/2) (fun e he => (hq e he).le)
    have hq₂ := integral_dist_le_of_ae_compact isCompact_Icc hν' q.continuous hf
      (ε/2) (fun e he => (hq e he).le)
    have he : (∫ e, q.eval e ∂ν) = ∫ e, q.eval e ∂ν' := by
      rw [integral_poly_on_interval q hν, integral_poly_on_interval q hν']
      simp_rw [hp]
    have hh := dist_triangle (∫ e, f e ∂ν) (∫ e, q.eval e ∂ν) (∫ e, f e ∂ν')
    rw [dist_comm] at hq₁
    rw [← he] at hq₂
    linarith
  apply Measure.ext_of_Iic
  intro E
  have h := cutoff_integral_tendsto_cdf ν E
  have h' := cutoff_integral_tendsto_cdf ν' E
  simp_rw [fun n => htest (countCutoff E n) (continuous_countCutoff E n)] at h
  have hre := congrArg ENNReal.ofReal (tendsto_nhds_unique h h')
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hre

theorem eastwardRowMeasure_eq_of_moments (α : ℝ) (t u : Hoppings) (φ : AddCircle PhasePeriod)
    (h : ∀ n : ℕ, (((eastwardJacobiOperator α t φ)^n) rowOrigin) 0 =
      (((eastwardJacobiOperator α u φ)^n) rowOrigin) 0) :
    eastwardRowMeasure α t φ = eastwardRowMeasure α u φ := by
  obtain ⟨Mt, _, ht⟩ := exists_common_row_interval α t
  obtain ⟨Mu, _, hu⟩ := exists_common_row_interval α u
  apply compact_probability_eq_of_moments _ _ (max Mt Mu)
  · filter_upwards [ht φ] with x hx
    exact (Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)) hx
  · filter_upwards [hu φ] with x hx
    exact (Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _)) hx
  · intro n
    rw [integral_eastwardRow_pow, integral_eastwardRow_pow, h]

/-- Equality of the real origin moments of bounded self-adjoint plane
operators determines their site probabilities. -/
theorem planeSiteMeasure_eq_of_moments (A B : PlaneOperator)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ n : ℕ, (originTrace (A^n)).re = (originTrace (B^n)).re) :
    siteEnergyMeasure A hA = siteEnergyMeasure B hB := by
  let M := max ‖A‖ ‖B‖ * ‖(1 : PlaneOperator)‖
  have hmem (D : PlaneOperator) (hD : IsSelfAdjoint D) (hd : ‖D‖ ≤ max ‖A‖ ‖B‖) :
      ∀ᵐ x ∂siteEnergyMeasure D hD, x ∈ Icc (-M) M := by
    rw [siteEnergyMeasure]
    apply (ae_map_iff continuous_subtype_val.aemeasurable
      (show MeasurableSet (Icc (-M) M) from isClosed_Icc.measurableSet)).2
    exact Eventually.of_forall fun e => by
      apply abs_le.mp
      have hh := spectrum.norm_le_norm_mul_of_mem e.property
      rw [Real.norm_eq_abs] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  apply compact_probability_eq_of_moments _ _ M (hmem A hA (le_max_left _ _))
    (hmem B hB (le_max_right _ _))
  intro n
  rw [integral_siteEnergyMeasure_continuous A hA _ (by fun_prop), cfc_pow_id (R := ℝ) _ n hA,
    integral_siteEnergyMeasure_continuous B hB _ (by fun_prop), cfc_pow_id (R := ℝ) _ n hB]
  simpa only [originTrace_eq_inner, siteMeanReal, LinearMap.coe_mk, AddHom.coe_mk] using h n

end ExtendedHarper
