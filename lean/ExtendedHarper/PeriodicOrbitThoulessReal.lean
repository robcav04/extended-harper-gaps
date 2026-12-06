import ExtendedHarper.PeriodicOrbitThouless
import ExtendedHarper.RationalThoulessReal

/-! Lower the energy to the real axis on a *fixed* uncut periodic orbit.
The normalization of the growth and the logarithmic bond mean are
retained separately, as in manuscript §4.2. No averaging over starting
phases is needed for this limit. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology Real
open scoped Matrix Matrix.Norms.L2Operator ENNReal
set_option maxHeartbeats 1700000
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem continuous_weightedJacobiStep_energy (r V : ℤ → ℝ) (j : ℤ) :
    Continuous (fun z : ℂ => weightedJacobiStep r V z j) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  fin_cases i <;> fin_cases k
  · exact (continuous_id.sub continuous_const).div_const _
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

theorem continuous_weightedJacobiPeriod_energy (q : ℕ) (r V : ℤ → ℝ) :
    Continuous (fun z : ℂ => weightedJacobiPeriod r V z q) := by
  induction q with
  | zero => exact continuous_const
  | succ n ih =>
    exact (continuous_weightedJacobiStep_energy r V (n : ℤ)).mul ih

theorem continuous_periodicOrbitNormalizedLyapunov (q : ℕ) (r V : ℤ → ℝ)
    (hr : ∀ j, 0 < r j) : Continuous (periodicOrbitNormalizedLyapunov q r V) := by
  let A (z : ℂ) := weightedJacobiPeriod r V z q
  have hA : Continuous A := continuous_weightedJacobiPeriod_energy q r V
  have ht : Continuous (fun z => (A z).trace) := by
    simp_rw [Matrix.trace_fin_two]
    exact ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hA)).add
      ((continuous_apply (1 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hA))
  have hdet (z : ℂ) : (A z).det = 1 :=
    weightedJacobiPeriod_det r V z (fun j => (hr j).ne') q
  have hρ (z : ℂ) : periodRadiusFromTrace 1 (A z).trace = (spectralRadius ℂ (A z)).toReal := by
    refine periodRadiusFromTrace_eq (A z) (show (0 : ℝ) < 1 from zero_lt_one) ?_
    simpa using hdet z
  have hc : Continuous (fun z => periodRadiusFromTrace 1 (A z).trace) :=
    continuous_periodRadiusFromTrace.comp (continuous_const.prodMk ht)
  have hh (z : ℂ) : periodRadiusFromTrace 1 (A z).trace ≠ 0 := by
    rw [hρ]
    exact (matrix_spectralRadius_pos (A z) (by rw [hdet]; exact one_ne_zero)).ne'
  have he : (fun z => (q : ℝ)⁻¹ * Real.log (periodRadiusFromTrace 1 (A z).trace)) =
      periodicOrbitNormalizedLyapunov q r V := by
    funext z
    rw [hρ]
    rfl
  rw [← he]
  exact continuous_const.mul (hc.log hh)

private theorem periodicOrbitReal_row_support (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    {M : ℝ} (hM : ‖eastwardJacobiOperator α t φ‖ * ‖(1 : RowOperator)‖ ≤ M) :
    ∀ᵐ e ∂eastwardRowMeasure α t φ, e ∈ Icc (-M) M := by
  unfold eastwardRowMeasure rowEnergyMeasure
  apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).2
  exact Eventually.of_forall fun e => abs_le.mp ((by
    simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_mul_of_mem e.property :
    |e.val| ≤ ‖eastwardJacobiOperator α t φ‖ * ‖(1 : RowOperator)‖).trans hM)

theorem periodicOrbitEnergyMeasure_support (p : ℤ) (q : ℕ) (t : Hoppings)
    (φ : AddCircle PhasePeriod) :
    ∃ M : ℝ, ∀ᵐ e ∂periodicOrbitEnergyMeasure p q t φ, e ∈ Icc (-M) M := by
  let B (j : Fin q) := ‖eastwardJacobiOperator (rationalFlux p q) t
    (φ + longitudinalRotation (rationalFlux p q) (j.val : ℤ))‖ * ‖(1 : RowOperator)‖
  let M := ∑ j : Fin q, B j
  refine ⟨M,?_⟩
  rw [ae_iff]
  simp only [periodicOrbitEnergyMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
  have hz (j : Fin q) : eastwardRowMeasure (rationalFlux p q) t
      (φ+longitudinalRotation (rationalFlux p q) (j.val : ℤ)) {e | ¬ e ∈ Icc (-M) M} = 0 := by
    apply (ae_iff).mp (periodicOrbitReal_row_support _ _ _ (M := M) ?_)
    exact Finset.single_le_sum (f := B) (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.mem_univ j)
  simp only [hz,Finset.sum_const_zero,mul_zero]

/-- The real-energy specialization, before taking any average over
starting phases. The orbit potential is exactly the decreasing vertical
prescription for its own uniform mean site probability. -/
theorem periodicOrbit_Thouless_real (p : ℤ) (q : ℕ) (hq : 0 < q)
    (C D x y s : ℝ) (φ : AddCircle PhasePeriod) (E : ℝ)
    (hr : ∀ j, 0 < restoringOrbitModulus C D x y s (rationalFlux p q) φ j) :
    let r := restoringOrbitModulus C D x y s (rationalFlux p q) φ
    let V := restoringOrbitSite C D x y s (rationalFlux p q) φ
    siteLogPotential (periodicOrbitEnergyMeasure p q (restoringHops C D x y s) φ) E =
      ((periodicOrbitNormalizedLyapunov q r V (E : ℂ) +
        (q : ℝ)⁻¹ * ∑ j : Fin q, Real.log (r (j.val : ℤ)) : ℝ) : EReal) := by
  let r := restoringOrbitModulus C D x y s (rationalFlux p q) φ
  let V := restoringOrbitSite C D x y s (rationalFlux p q) φ
  let ν := periodicOrbitEnergyMeasure p q (restoringHops C D x y s) φ
  let : NeZero q := ⟨hq.ne'⟩
  let b := (q : ℝ)⁻¹ * ∑ j : Fin q, Real.log (r (j.val : ℤ))
  obtain ⟨M,hM⟩ := periodicOrbitEnergyMeasure_support p q (restoringHops C D x y s) φ
  have h₁ := siteLogPotential_vertical_tendsto (E := E) ν hM
  have h₂ := continuous_coe_real_ereal.continuousAt.tendsto.comp
    (((continuous_periodicOrbitNormalizedLyapunov q r V hr).continuousAt.tendsto.comp
      (verticalEnergy_tendsto E)).add_const b)
  apply tendsto_nhds_unique h₁
  convert h₂ using 1
  funext n
  exact congrArg (fun u : ℝ => (u : EReal))
    (periodicOrbit_Thouless_offReal p q hq C D x y s φ (verticalEnergy E n)
      (verticalEnergy_im_ne_zero E n) hr)

/-- The real-energy undivided identity on one uncut orbit. -/
theorem rationalOrbit_Thouless_undivided_real (p : ℤ) (q : ℕ) (hq : 0 < q)
    (C D x y s : ℝ) (φ : AddCircle PhasePeriod) (E : ℝ)
    (hr : ∀ j, 0 < restoringOrbitModulus C D x y s (rationalFlux p q) φ j) :
    siteLogPotential (periodicOrbitEnergyMeasure p q (restoringHops C D x y s) φ) E =
      (((q : ℝ)⁻¹ * Real.log (spectralRadius ℂ (jacobiCocycleProduct
          (undividedCircleTransfer C D x y s (rationalFlux p q) (E : ℂ))
          (longitudinalRotation (rationalFlux p q) 1) q φ)).toReal : ℝ) : EReal) := by
  rw [periodicOrbit_Thouless_real p q hq C D x y s φ E hr,
    physicalUndivided_period_logRadius _ _ _ _ _ _ _ _ q hr, periodicOrbitNormalizedLyapunov,
    mul_add,add_comm]

private theorem continuous_periodicOrbit_logPotential_offReal (p : ℤ) (q : ℕ) (t : Hoppings)
    (z : ℂ) (hz : z.im ≠ 0) :
    Continuous (fun φ => siteLogPotentialOffReal (periodicOrbitEnergyMeasure p q t φ) z) := by
  let f (e : ℝ) : ℝ := Real.log ‖z-(e : ℂ)‖
  let F (φ : AddCircle PhasePeriod) := ∫ e, f e ∂eastwardRowMeasure (rationalFlux p q) t φ
  have hf : Continuous f := continuous_log_complex_distance z hz
  have hF : Continuous F := continuous_integral_eastwardRow _ t f hf
  have he (φ : AddCircle PhasePeriod) : siteLogPotentialOffReal (periodicOrbitEnergyMeasure p q t φ) z =
      (q : ℝ)⁻¹ * ∑ j : Fin q, F (φ+longitudinalRotation (rationalFlux p q) (j.val : ℤ)) :=
    integral_periodicOrbitEnergyMeasure p q t φ f hf
  simp_rw [he]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro j _
  exact hF.comp (continuous_id.add continuous_const)

private theorem integrable_rationalOrbit_logRadius (p : ℤ) (q : ℕ)
    {C : ℝ} (hC : 0 < C) (D x y s : ℝ) (z : ℂ) :
    Integrable (fun φ => (q : ℝ)⁻¹ * Real.log (spectralRadius ℂ (jacobiCocycleProduct
      (undividedCircleTransfer C D x y s (rationalFlux p q) z)
      (longitudinalRotation (rationalFlux p q) 1) q φ)).toReal) μ₀ := by
  let a := physicalPeriodScale C D x y s (rationalFlux p q) q
  let F (φ : AddCircle PhasePeriod) := physicalPeriodRadius C D x y s (rationalFlux p q) q (z,φ)
  have hF : Continuous F :=
    (continuous_physicalPeriodRadius C D x y s (rationalFlux p q) q).comp (continuous_const.prodMk continuous_id)
  obtain ⟨φ₀,_,hM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hF.continuousOn
  let B := Real.log (max 1 (F φ₀))
  have hB : 0 ≤ B := Real.log_nonneg (le_max_left _ _)
  have hdom : Integrable (fun φ => |Real.log (a φ)| + B) μ₀ :=
    (physicalPeriodScale_log_integrable hC D x y s (rationalFlux p q) q).abs.add (integrable_const B)
  have hi : Integrable (fun φ => Real.log (F φ)) μ₀ := by
    apply hdom.mono' (Real.measurable_log.comp hF.measurable).aestronglyMeasurable
    filter_upwards [physicalPeriodScale_pos_ae hC D x y s (rationalFlux p q) q] with φ ha
    have hlo : a φ ≤ F φ := periodRadiusFromTrace_ge_scale ha.le _
    have hlow : Real.log (a φ) ≤ Real.log (F φ) := Real.log_le_log ha hlo
    have hhigh : Real.log (F φ) ≤ B :=
      Real.log_le_log (ha.trans_le hlo) ((hM (mem_univ φ)).trans (le_max_right _ _))
    change ‖Real.log (F φ)‖ ≤ |Real.log (a φ)| + B
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [neg_abs_le (Real.log (a φ)),abs_nonneg (Real.log (a φ))]
  apply (hi.const_mul _).congr
  filter_upwards [physicalPeriodRadius_eq_ae hC D x y s (rationalFlux p q) q] with φ hφ
  rw [show F φ = _ from hφ z]

/-- At real energy the plane potential is the Haar average of the
individual real orbit potentials. First take the fixed-orbit limits
and only then average; integrable bounds on those limits justify the
interchange. -/
theorem rationalPlane_logPotential_eq_real_orbit_mean (p : ℤ) (q : ℕ) (hq : 0 < q)
    {C : ℝ} (hC : 0 < C) (D x y s E : ℝ) :
    siteLogPotential (siteEnergyMeasure (hamiltonian (rationalFlux p q) (restoringHops C D x y s))
        (hamiltonian_selfAdjoint (rationalFlux p q) (restoringHops C D x y s))) E =
      ((∫ φ, (siteLogPotential (periodicOrbitEnergyMeasure p q (restoringHops C D x y s) φ) E).toReal ∂μ₀ : ℝ) : EReal) := by
  let : NeZero q := ⟨hq.ne'⟩
  let t := restoringHops C D x y s
  let H := hamiltonian (rationalFlux p q) t
  let hH := hamiltonian_selfAdjoint (rationalFlux p q) t
  let ν := periodicOrbitEnergyMeasure p q t
  let F (n : ℕ) (φ : AddCircle PhasePeriod) :=
    siteLogPotentialOffReal (ν φ) (verticalEnergy E n)
  let g (φ : AddCircle PhasePeriod) := (siteLogPotential (ν φ) E).toReal
  let ρ (φ : AddCircle PhasePeriod) := (q : ℝ)⁻¹ * Real.log (spectralRadius ℂ (jacobiCocycleProduct
      (undividedCircleTransfer C D x y s (rationalFlux p q) (E : ℂ))
      (longitudinalRotation (rationalFlux p q) 1) q φ)).toReal
  have hgr : g =ᵐ[μ₀] ρ := by
    filter_upwards [restoringOrbit_noncut_ae hC D x y s (rationalFlux p q)] with φ hφ
    have he := rationalOrbit_Thouless_undivided_real p q hq C D x y s φ E hφ
    simpa only [g,ρ,ν,t,EReal.toReal_coe] using congrArg EReal.toReal he
  have hg : Integrable g μ₀ := (integrable_rationalOrbit_logRadius p q hC D x y s _).congr hgr.symm
  have hF (n : ℕ) : Continuous (F n) :=
    continuous_periodicOrbit_logPotential_offReal _ _ _ _ (verticalEnergy_im_ne_zero E n)
  have hFi : Integrable (F 0) μ₀ :=
    (hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hν : ∀ᵐ e ∂siteEnergyMeasure H hH, e ∈ Icc (-(‖H‖*‖(1 : PlaneOperator)‖)) (‖H‖*‖(1 : PlaneOperator)‖) := by
    rw [siteEnergyMeasure]
    apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).2
    exact Eventually.of_forall fun e => abs_le.mp (by
      simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_mul_of_mem e.property)
  have hpoint (φ : AddCircle PhasePeriod)
      (hr : ∀ j, 0 < restoringOrbitModulus C D x y s (rationalFlux p q) φ j) :
      Tendsto (fun n => F n φ) atTop (𝓝 (g φ)) := by
    let r := restoringOrbitModulus C D x y s (rationalFlux p q) φ
    let V := restoringOrbitSite C D x y s (rationalFlux p q) φ
    let b := (q : ℝ)⁻¹ * ∑ j : Fin q, Real.log (r (j.val : ℤ))
    have he : ∀ n, F n φ = periodicOrbitNormalizedLyapunov q r V (verticalEnergy E n) + b :=
      fun n => periodicOrbit_Thouless_offReal p q hq C D x y s φ _ (verticalEnergy_im_ne_zero E n) hr
    have hg' : g φ = periodicOrbitNormalizedLyapunov q r V (E : ℂ) + b := by
      change (siteLogPotential (ν φ) E).toReal = _
      rw [periodicOrbit_Thouless_real p q hq C D x y s φ E hr, EReal.toReal_coe]
    simp_rw [he,hg']
    exact ((continuous_periodicOrbitNormalizedLyapunov q r V hr).continuousAt.tendsto.comp
      (verticalEnergy_tendsto E)).add_const b
  have hdom (n : ℕ) : ∀ᵐ φ ∂μ₀, ‖F n φ‖ ≤ |g φ| + |F 0 φ| := by
    filter_upwards [restoringOrbit_noncut_ae hC D x y s (rationalFlux p q)] with φ hφ
    obtain ⟨M,hM⟩ := periodicOrbitEnergyMeasure_support p q t φ
    have hanti : Antitone (fun n => F n φ) :=
      siteLogPotentialOffReal_vertical_antitone (ν φ) hM
    have hlo : g φ ≤ F n φ :=
      le_of_tendsto (hpoint φ hφ) (eventually_atTop.mpr ⟨n,fun _ hn => hanti hn⟩)
    have hhi : F n φ ≤ F 0 φ := hanti (Nat.zero_le n)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [neg_abs_le (g φ),le_abs_self (F 0 φ),abs_nonneg (g φ),abs_nonneg (F 0 φ)]
  have hi := tendsto_integral_of_dominated_convergence (fun φ => |g φ| + |F 0 φ|)
    (fun n => (hF n).aestronglyMeasurable) (hg.abs.add hFi.abs) hdom
    ((restoringOrbit_noncut_ae hC D x y s (rationalFlux p q)).mono hpoint)
  have h₁ := siteLogPotential_vertical_tendsto (E := E) _ hν
  have h₂ := continuous_coe_real_ereal.continuousAt.tendsto.comp hi
  apply tendsto_nhds_unique h₁
  convert h₂ using 1
  funext n
  apply congrArg (fun u : ℝ => (u : EReal))
  exact phase_mean_periodicOrbit_integral p q hq t _ (continuous_log_complex_distance _ (verticalEnergy_im_ne_zero E n))

/-- The manuscript's real rational identity, obtained by applying the
real orbit Thouless formula prior to starting-phase averaging. -/
theorem rationalPlane_Thouless_real_via_orbits (p : ℤ) (q : ℕ) (hq : 0 < q)
    {C : ℝ} (hC : 0 < C) (D x y s E : ℝ) :
    siteLogPotential (siteEnergyMeasure (hamiltonian (rationalFlux p q) (restoringHops C D x y s))
        (hamiltonian_selfAdjoint (rationalFlux p q) (restoringHops C D x y s))) E =
      (undividedLyapunov hC D x y s (rationalFlux p q) (E : ℂ) : EReal) := by
  rw [rationalPlane_logPotential_eq_real_orbit_mean p q hq hC D x y s E,
    rational_undividedLyapunov_eq_spectralRadius_mean p q hq hC D x y s _, ← integral_const_mul]
  apply congrArg (fun u : ℝ => (u : EReal))
  apply integral_congr_ae
  filter_upwards [restoringOrbit_noncut_ae hC D x y s (rationalFlux p q)] with φ hφ
  rw [rationalOrbit_Thouless_undivided_real p q hq C D x y s φ E hφ,EReal.toReal_coe]

#print axioms continuous_periodicOrbitNormalizedLyapunov
#print axioms periodicOrbit_Thouless_real
#print axioms rationalPlane_logPotential_eq_real_orbit_mean
#print axioms rationalPlane_Thouless_real_via_orbits
end ExtendedHarper
