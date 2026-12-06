import ExtendedHarper.PeriodicPhysicalBloch
import ExtendedHarper.RationalBlochLog

/-! A periodic-orbit version of the Jacobi Thouless formula.  The density of
states for one orbit is the normalized average of its site probabilities.
Identify this probability with the within-orbit Bloch average, then use the
two reciprocal roots of the wrap determinant to compute its potential. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Real Topology
open scoped Matrix Matrix.Norms.L2Operator ENNReal InnerProductSpace
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def periodicOrbitEnergyMeasure (p : ℤ) (q : ℕ) (t : Hoppings) (φ : AddCircle PhasePeriod) : Measure ℝ :=
  (q : ℝ≥0∞)⁻¹ • ∑ j : Fin q, eastwardRowMeasure (rationalFlux p q) t
    (φ + longitudinalRotation (rationalFlux p q) (j.val : ℤ))

instance periodicOrbitEnergyMeasure_probability (p : ℤ) (q : ℕ) [NeZero q]
    (t : Hoppings) (φ : AddCircle PhasePeriod) :
    IsProbabilityMeasure (periodicOrbitEnergyMeasure p q t φ) := by
  constructor
  have hq' : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [periodicOrbitEnergyMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
    measure_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel hq' (ENNReal.natCast_ne_top q)

private theorem periodicOrbit_row_support (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    {M : ℝ} (hM : ‖eastwardJacobiOperator α t φ‖ * ‖(1 : RowOperator)‖ ≤ M) :
    ∀ᵐ e ∂eastwardRowMeasure α t φ, e ∈ Icc (-M) M := by
  unfold eastwardRowMeasure rowEnergyMeasure
  apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).2
  exact Eventually.of_forall fun e => abs_le.mp ((by
    simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_mul_of_mem e.property :
    |e.val| ≤ ‖eastwardJacobiOperator α t φ‖ * ‖(1 : RowOperator)‖).trans hM)

private theorem periodicOrbit_row_integrable (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    (f : ℝ → ℝ) (hf : Continuous f) : Integrable f (eastwardRowMeasure α t φ) := by
  let M := ‖eastwardJacobiOperator α t φ‖ * ‖(1 : RowOperator)‖
  obtain ⟨K,hK⟩ := (isCompact_Icc.image (s := Icc (-M) M) hf.norm).bddAbove
  refine (integrable_const K).mono' hf.aestronglyMeasurable ?_
  filter_upwards [periodicOrbit_row_support α t φ (M := M) le_rfl] with e he
  exact hK ⟨e,he,rfl⟩

theorem integral_periodicOrbitEnergyMeasure (p : ℤ) (q : ℕ)
    (t : Hoppings) (φ : AddCircle PhasePeriod) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ e, f e ∂periodicOrbitEnergyMeasure p q t φ =
      (q : ℝ)⁻¹ * ∑ j : Fin q, ∫ e, f e ∂eastwardRowMeasure (rationalFlux p q) t
        (φ + longitudinalRotation (rationalFlux p q) (j.val : ℤ)) := by
  rw [periodicOrbitEnergyMeasure,integral_smul_measure,
    integral_finsetSum_measure (fun j _ => periodicOrbit_row_integrable _ _ _ f hf)]
  simp [smul_eq_mul]

private def periodicOrbitBlochMeasure (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (φ : AddCircle PhasePeriod) : Measure ℝ :=
  (q : ℝ≥0∞)⁻¹ • ∑ j : Fin q, Measure.map (fun ψ => blochEigenvalue p q hq t j (ψ,φ)) μ₀

private theorem periodicOrbit_blochEigenvalue_continuous (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (j : Fin q) (φ : AddCircle PhasePeriod) :
    Continuous (fun ψ => blochEigenvalue p q hq t j (ψ,φ)) :=
  (continuous_blochEigenvalue p q hq t j).comp (continuous_id.prodMk continuous_const)

private instance periodicOrbitBlochMeasure_probability (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (φ : AddCircle PhasePeriod) :
    IsProbabilityMeasure (periodicOrbitBlochMeasure p q hq t φ) := by
  constructor
  have hq' : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [periodicOrbitBlochMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
    Measure.map_apply (periodicOrbit_blochEigenvalue_continuous p q hq t _ φ).measurable
      MeasurableSet.univ,Set.preimage_univ,measure_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel hq' (ENNReal.natCast_ne_top q)

private theorem periodicOrbit_bloch_integrable (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings)
    (φ : AddCircle PhasePeriod) (j : Fin q) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ψ => f (blochEigenvalue p q hq t j (ψ,φ))) μ₀ :=
  (hf.comp (periodicOrbit_blochEigenvalue_continuous p q hq t j φ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem integral_periodicOrbit_bloch (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (φ : AddCircle PhasePeriod) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ e, f e ∂periodicOrbitBlochMeasure p q hq t φ =
      (q : ℝ)⁻¹ * ∑ j : Fin q, ∫ ψ, f (blochEigenvalue p q hq t j (ψ,φ)) ∂μ₀ := by
  have hi (j : Fin q) : Integrable f (Measure.map (fun ψ => blochEigenvalue p q hq t j (ψ,φ)) μ₀) :=
    (integrable_map_measure hf.aestronglyMeasurable
      (periodicOrbit_blochEigenvalue_continuous p q hq t j φ).measurable.aemeasurable).2
      (periodicOrbit_bloch_integrable p q hq t φ j hf)
  rw [periodicOrbitBlochMeasure,integral_smul_measure,integral_finsetSum_measure (fun j _ => hi j)]
  simp_rw [integral_map (periodicOrbit_blochEigenvalue_continuous p q hq t _ φ).measurable.aemeasurable
    hf.aestronglyMeasurable]
  simp [smul_eq_mul]

private theorem periodicOrbit_row_pow_rotate (α : ℝ) (t : Hoppings) (n : ℕ)
    (φ : AddCircle PhasePeriod) (m : ℤ) :
    (∫ e : ℝ, e^n ∂eastwardRowMeasure α t (φ+longitudinalRotation α m)) =
      (((eastwardJacobiOperator α t φ)^n) (lp.single 2 m (1 : ℂ)) m).re := by
  have hshift : longitudinalShift m (lp.single 2 m (1 : ℂ)) = rowOrigin := by
    ext j
    rw [longitudinalShift_apply]
    by_cases h : j = 0
    · subst j
      simp [rowOrigin]
    · have hn : j+m ≠ m := by omega
      simp only [rowOrigin,lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 m _ hn,
        lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 0 _ h]
  have he := congrArg (fun A : RowOperator => A (lp.single 2 m (1 : ℂ)) 0)
      (longitudinalShift_pow_intertwine α t φ m n)
  change ((eastwardJacobiOperator α t (φ+longitudinalRotation α m))^n)
    (longitudinalShift m (lp.single 2 m (1 : ℂ))) 0 =
    longitudinalShift m (((eastwardJacobiOperator α t φ)^n) (lp.single 2 m (1 : ℂ))) 0 at he
  rw [hshift,longitudinalShift_apply,zero_add] at he
  rw [eastwardRowMeasure,integral_rowEnergyMeasure_continuous _ _ _ (by fun_prop),cfc_pow_id (R := ℝ) _ n (eastwardJacobiOperator_selfAdjoint α t _)]
  change (inner ℂ (lp.single 2 (0 : ℤ) (1 : ℂ) : Row)
    (((eastwardJacobiOperator α t (φ+longitudinalRotation α m))^n) rowOrigin)).re = _
  rw [lp.inner_single_left]
  simpa using congrArg Complex.re he

private theorem periodicOrbit_measure_eq_bloch (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (φ : AddCircle PhasePeriod) :
    periodicOrbitEnergyMeasure p q t φ = periodicOrbitBlochMeasure p q hq t φ := by
  let : NeZero q := ⟨hq.ne'⟩
  let B (j : Fin q) := ‖eastwardJacobiOperator (rationalFlux p q) t
    (φ + longitudinalRotation (rationalFlux p q) (j.val : ℤ))‖ * ‖(1 : RowOperator)‖
  have hmax (j : Fin q) : ∃ K : ℝ, ∀ ψ, |blochEigenvalue p q hq t j (ψ,φ)| ≤ K := by
    obtain ⟨ψ,_,hψ⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (periodicOrbit_blochEigenvalue_continuous p q hq t j φ).abs.continuousOn
    exact ⟨_,fun ψ' => hψ (mem_univ ψ')⟩
  choose K hK using hmax
  let M := max (∑ j : Fin q, B j) (∑ j : Fin q, K j)
  have hrow : ∀ᵐ e ∂periodicOrbitEnergyMeasure p q t φ, e ∈ Icc (-M) M := by
    rw [ae_iff]
    simp only [periodicOrbitEnergyMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    have hz (j : Fin q) : eastwardRowMeasure (rationalFlux p q) t
        (φ+longitudinalRotation (rationalFlux p q) (j.val : ℤ)) {e | ¬ e ∈ Icc (-M) M} = 0 := by
      apply (ae_iff).mp (periodicOrbit_row_support _ _ _ (M := M) ?_)
      exact (Finset.single_le_sum (f := B) (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ j)).trans (le_max_left _ _)
    simp only [hz,Finset.sum_const_zero,mul_zero]
  have hb : ∀ᵐ e ∂periodicOrbitBlochMeasure p q hq t φ, e ∈ Icc (-M) M := by
    rw [ae_iff]
    simp only [periodicOrbitBlochMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    have hz (j : Fin q) : Measure.map (fun ψ => blochEigenvalue p q hq t j (ψ,φ)) μ₀
      {e | ¬ e ∈ Icc (-M) M} = 0 := by
      change Measure.map _ _ (Icc (-M) M)ᶜ = 0
      rw [Measure.map_apply (periodicOrbit_blochEigenvalue_continuous p q hq t j φ).measurable
        isClosed_Icc.measurableSet.compl]
      have hpre : (fun ψ => blochEigenvalue p q hq t j (ψ,φ)) ⁻¹' (Icc (-M) M)ᶜ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ψ hn
        exact hn (abs_le.mp ((hK j ψ).trans ((Finset.single_le_sum (f := K)
          (fun i _ => (abs_nonneg _).trans (hK i (0 : AddCircle PhasePeriod))) (Finset.mem_univ j)).trans
          (le_max_right _ _))))
      rw [hpre,measure_empty]
    simp only [hz,Finset.sum_const_zero,mul_zero]
  apply compact_probability_eq_of_moments _ _ M hrow hb
  intro n
  rw [integral_periodicOrbitEnergyMeasure p q t φ _ (by fun_prop),
    integral_periodicOrbit_bloch p q hq t φ _ (by fun_prop)]
  congr 1
  let A (ψ) := boundaryTorusBlock p q hq t ψ φ ^ n
  have hA : Continuous A := ((continuous_boundaryTorusBlock p q hq t).comp
    (continuous_id.prodMk continuous_const)).pow n
  have hi (j : Fin q) : Integrable (fun ψ => A ψ j j) μ₀ :=
    ((continuous_apply j).comp ((continuous_apply j).comp hA)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hC (j : Fin q) : Integrable (fun ψ => (blochEigenvalue p q hq t j (ψ,φ) : ℂ)^n) μ₀ :=
    ((Complex.continuous_ofReal.comp (periodicOrbit_blochEigenvalue_continuous p q hq t j φ)).pow n)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (ψ : AddCircle PhasePeriod) : ∑ j : Fin q, A ψ j j =
      ∑ j : Fin q, (blochEigenvalue p q hq t j (ψ,φ) : ℂ)^n :=
    trace_pow_eq_sum_eigenvalue_pow _ (boundaryTorusBlock_isHermitian p q hq t (ψ,φ)) n
  have ht := calc
    ∑ j : Fin q, ∫ ψ, A ψ j j ∂μ₀ = ∫ ψ, ∑ j : Fin q, A ψ j j ∂μ₀ :=
      (integral_finsetSum _ (fun j _ => hi j)).symm
    _ = ∫ ψ, ∑ j : Fin q, (blochEigenvalue p q hq t j (ψ,φ) : ℂ)^n ∂μ₀ :=
      integral_congr_ae (Eventually.of_forall he)
    _ = ∑ j : Fin q, ∫ ψ, (blochEigenvalue p q hq t j (ψ,φ) : ℂ)^n ∂μ₀ :=
      integral_finsetSum _ (fun j _ => hC j)
  have htR := congrArg Complex.re ht
  simp only [Complex.re_sum,← Complex.ofReal_pow,integral_complex_ofReal,Complex.ofReal_re] at htR
  simp_rw [periodicOrbit_row_pow_rotate, rationalRow_pow_site_eq_bloch_mean p q hq t n φ]
  exact htR

theorem periodicOrbit_logPotential_eq_bloch (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (φ : AddCircle PhasePeriod) (z : ℂ) (hz : z.im ≠ 0) :
    siteLogPotentialOffReal (periodicOrbitEnergyMeasure p q t φ) z =
      (q : ℝ)⁻¹ * ∫ ψ : AddCircle PhasePeriod,
        Real.log ‖(z • 1-boundaryTorusBlock p q hq t ψ φ).det‖ ∂μ₀ := by
  unfold siteLogPotentialOffReal
  rw [periodicOrbit_measure_eq_bloch p q hq t φ,
    integral_periodicOrbit_bloch p q hq t φ _ (continuous_log_complex_distance z hz)]
  congr 1
  simp_rw [fun ψ : AddCircle PhasePeriod => bloch_log_norm_det_eq_sum p q hq t (ψ,φ) z hz]
  exact (integral_finsetSum _ (fun j _ => periodicOrbit_bloch_integrable p q hq t φ j
    (continuous_log_complex_distance z hz))).symm

/-- The Lyapunov exponent of the transfer divided by the bond, on a
periodic orbit. The exponent per site is the logarithmic period growth
divided by the number of sites. -/
def periodicOrbitNormalizedLyapunov (q : ℕ) (r V : ℤ → ℝ) (z : ℂ) : ℝ :=
  (q : ℝ)⁻¹ * Real.log (spectralRadius ℂ (weightedJacobiPeriod r V z q)).toReal

theorem periodicOrbitNormalizedLyapunov_growth (q : ℕ) (r V : ℤ → ℝ) (z : ℂ)
    (hr : ∀ j, 0 < r j) :
    Tendsto (fun n : ℕ => (q : ℝ)⁻¹ * (Real.log ‖(weightedJacobiPeriod r V z q)^n‖ / (n : ℝ)))
      atTop (𝓝 (periodicOrbitNormalizedLyapunov q r V z)) := by
  have hM : (weightedJacobiPeriod r V z q).det ≠ 0 := by
    rw [weightedJacobiPeriod_det r V z (fun j => (hr j).ne') q]
    exact one_ne_zero
  exact (log_matrix_powers_tendsto _ hM).const_mul _

/-- A checked periodic-orbit specialization of the Jacobi Thouless formula.
The measure on the left is the averaged site spectral probability of
that very orbit; the terms on the right are the exponent of the normalized
transfer of the displayed undivided recurrence in §4.2 and the orbit mean of the logarithmic bonds. The proof
of this specialization uses the within-orbit Floquet determinant. -/
theorem periodicOrbit_Thouless_offReal (p : ℤ) (q : ℕ) (hq : 0 < q)
    (C D x y s : ℝ) (φ : AddCircle PhasePeriod) (z : ℂ) (hz : z.im ≠ 0)
    (hr : ∀ j, 0 < restoringOrbitModulus C D x y s (rationalFlux p q) φ j) :
    let r := restoringOrbitModulus C D x y s (rationalFlux p q) φ
    let V := restoringOrbitSite C D x y s (rationalFlux p q) φ
    siteLogPotentialOffReal (periodicOrbitEnergyMeasure p q (restoringHops C D x y s) φ) z =
      periodicOrbitNormalizedLyapunov q r V z +
        (q : ℝ)⁻¹ * ∑ j : Fin q, Real.log (r (j.val : ℤ)) := by
  let r := restoringOrbitModulus C D x y s (rationalFlux p q) φ
  let V := restoringOrbitSite C D x y s (rationalFlux p q) φ
  change _ = periodicOrbitNormalizedLyapunov q r V z + (q : ℝ)⁻¹ * ∑ j : Fin q, Real.log (r (j.val : ℤ))
  rw [periodicOrbit_logPotential_eq_bloch p q hq _ φ z hz,periodicPhysicalBloch_logdet_circleAverage]
  change (q : ℝ)⁻¹ * circleAverage (fun u => Real.log ‖(z • 1-realJacobiTwist q hq r V u).det‖) 0 1 = _
  rw [periodicJacobi_logdet_mean q hq r V z hr (restoringOrbitModulus_periodic p q hq C D x y s φ),
    periodicOrbitNormalizedLyapunov,mul_add,add_comm]

/-- Averaging the uniform orbit probabilities over Haar phases gives the
plane site measure on continuous tests. No logarithmic calculation is
used in this averaging step. -/
theorem phase_mean_periodicOrbit_integral (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ e, f e ∂siteEnergyMeasure (hamiltonian (rationalFlux p q) t)
      (hamiltonian_selfAdjoint (rationalFlux p q) t)) =
      ∫ φ, (∫ e, f e ∂periodicOrbitEnergyMeasure p q t φ) ∂μ₀ := by
  let F (φ : AddCircle PhasePeriod) := ∫ e, f e ∂eastwardRowMeasure (rationalFlux p q) t φ
  rw [phase_mean_site_integral (rationalFlux p q) t f hf]
  simp_rw [integral_periodicOrbitEnergyMeasure p q t _ f hf]
  change (∫ φ, F φ ∂μ₀) = ∫ φ, (q : ℝ)⁻¹ *
    (∑ j : Fin q, F (φ+longitudinalRotation (rationalFlux p q) (j.val : ℤ))) ∂μ₀
  have hi : Continuous F := continuous_integral_eastwardRow _ t f hf
  rw [integral_const_mul,integral_finsetSum]
  · simp_rw [integral_add_right_eq_self (μ := μ₀) F]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hq.ne'),one_mul]
  · intro j _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact hi.comp (continuous_id.add continuous_const)

#print axioms periodicOrbit_logPotential_eq_bloch
#print axioms periodicOrbitNormalizedLyapunov_growth
#print axioms periodicOrbit_Thouless_offReal
#print axioms phase_mean_periodicOrbit_integral
end ExtendedHarper
