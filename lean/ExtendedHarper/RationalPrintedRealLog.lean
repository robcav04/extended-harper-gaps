import ExtendedHarper.RationalPrintedLog
import ExtendedHarper.RationalPotentialLower
import ExtendedHarper.FluxSiteContinuity

/-! The real-axis version of the double mean (4.2) is an actual
integral, not just an infimum of regularized integrals. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology
open scoped Matrix
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 800000

private theorem integrable_of_antitone_of_integral_lower {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℝ} {F : X → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hF : Measurable F) (hdown : ∀ᵐ a ∂μ, Antitone (fun n ↦ f n a))
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ f n a) atTop (𝓝 (F a))) {L : ℝ}
    (hL : ∀ n, L ≤ ∫ a, f n a ∂μ) : Integrable F μ := by
  let g (n : ℕ) (a : X) := f 0 a - f n a
  let G (a : X) := f 0 a - F a
  have hg (n : ℕ) : Integrable (g n) μ := (hf 0).sub (hf n)
  have hgn (n : ℕ) : 0 ≤ᵐ[μ] g n := hdown.mono fun a ha ↦ sub_nonneg.mpr (ha (Nat.zero_le n))
  have hGn : 0 ≤ᵐ[μ] G := by
    filter_upwards [hdown,hlim] with a ha ht
    exact sub_nonneg.mpr (le_of_tendsto' ht (fun n ↦ ha (Nat.zero_le n)))
  have ht : Tendsto (fun n ↦ ∫⁻ a, ENNReal.ofReal (g n a) ∂μ) atTop
      (𝓝 (∫⁻ a, ENNReal.ofReal (G a) ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n ↦ (hg n).aemeasurable.ennreal_ofReal
    · exact hdown.mono fun a ha n m hnm ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left (ha hnm) _)
    · exact hlim.mono fun a ha ↦ (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.sub ha)
  have hb : (∫⁻ a, ENNReal.ofReal (G a) ∂μ) ≤ ENNReal.ofReal ((∫ a, f 0 a ∂μ) - L) := by
    apply le_of_tendsto' ht
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (hgn n),show (∫ a, g n a ∂μ) =
      (∫ a, f 0 a ∂μ) - ∫ a, f n a ∂μ from integral_sub (hf 0) (hf n)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hL n) _)
  have hGi : Integrable G μ := by
    refine ⟨(hf 0).1.sub hF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    calc
      _ = ∫⁻ a, ENNReal.ofReal (G a) ∂μ := lintegral_congr_ae
        (hGn.mono fun a ha ↦ by simp [Real.norm_eq_abs,abs_of_nonneg ha])
      _ < ⊤ := hb.trans_lt ENNReal.ofReal_lt_top
  convert (hf 0).sub hGi using 1
  ext a
  simp [G]

private theorem boundaryTorus_det_continuous (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (z : ℂ) :
    Continuous (fun k : BlochTorus => (z • 1-boundaryTorusBlock p q hq t k.1 k.2).det) :=
  (continuous_const.sub (continuous_boundaryTorusBlock p q hq t)).matrix_det

private theorem phaseHaar_nullSingleton : NullSingletonClass μ₀ := by
  constructor
  intro y
  have hp := AddCircle.measurePreserving_mk PhasePeriod 0
  have hv : (volume : Measure (AddCircle PhasePeriod)) {y} = 0 := by
    rw [← hp.map_eq,Measure.map_apply hp.measurable (measurableSet_singleton y),
      Measure.restrict_apply (hp.measurable (measurableSet_singleton y))]
    apply measure_mono_null (t := {(AddCircle.equivIoc PhasePeriod 0 y).val}) _ (measure_singleton _)
    rintro x ⟨hx,hi⟩
    have hh : (x : AddCircle PhasePeriod) = y := hx
    exact Set.mem_singleton_iff.mpr (congrArg Subtype.val
      ((AddCircle.equivIoc_coe_eq hi).symm.trans
        (congrArg (AddCircle.equivIoc PhasePeriod 0) hh)))
  rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply,smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by positivity)

private theorem windingLaurent_high_ae_ne_zero (a b c : ℂ) (hc : c ≠ 0) :
    ∀ᵐ φ : AddCircle PhasePeriod ∂μ₀, windingLaurent a b c (fourier 1 φ) ≠ 0 := by
  have hP : windingQuadratic a b c ≠ 0 := by
    intro h
    apply hc
    simpa only [windingQuadratic_coeff_two,Polynomial.coeff_zero] using
      congrArg (fun P : Polynomial ℂ => P.coeff 2) h
  have hf : Function.Injective (fun φ : AddCircle PhasePeriod => fourier 1 φ) := by
    intro x y hxy
    simp only [fourier_one] at hxy
    exact AddCircle.injective_toCircle phasePeriod_pos.out.ne' (Subtype.ext hxy)
  have hfinite : {φ : AddCircle PhasePeriod | windingLaurent a b c (fourier 1 φ) = 0}.Finite := by
    refine ((Polynomial.finite_setOfPred_isRoot hP).preimage hf.injOn).subset ?_
    intro φ hφ
    change (windingQuadratic a b c).eval (fourier 1 φ) = 0
    apply norm_eq_zero.mp
    have hn : ‖fourier 1 φ‖ = 1 := Circle.norm_coe _
    change windingLaurent a b c (fourier 1 φ) = 0 at hφ
    rw [windingQuadratic_norm a b c (fourier 1 φ) hn,hφ,norm_zero]
  let := phaseHaar_nullSingleton
  rw [ae_iff]
  simpa only [not_ne_iff] using hfinite.measure_zero μ₀

private theorem ae_blochHaar_of_ae_swap {P : BlochTorus → Prop}
    (hP : MeasurableSet {k | P k})
    (h : ∀ᵐ φ ∂μ₀, ∀ᵐ ψ ∂μ₀, P (ψ,φ)) :
    ∀ᵐ k ∂blochHaar, P k :=
  (Measure.ae_prod_iff_ae_ae (μ := μ₀) (ν := μ₀) hP).mpr
    ((Measure.ae_ae_comm (μ := μ₀) (ν := μ₀)
      (p := fun ψ φ => P (ψ,φ)) hP).mpr h)

theorem boundaryTorus_det_ae_ne_zero (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (E : ℝ) :
    ∀ᵐ k ∂blochHaar, ((E : ℂ) • 1-boundaryTorusBlock p q hq (restoringHops C D x y s) k.1 k.2).det ≠ 0 := by
  let t := restoringHops C D x y s
  let a := windingCoefficient p q hq t (E : ℂ) (q : ℤ) (-(q : ℤ))
  let b := windingCoefficient p q hq t (E : ℂ) (q : ℤ) 0
  let c := windingCoefficient p q hq t (E : ℂ) (q : ℤ) (q : ℤ)
  have ha : a ≠ 0 := by
    rw [← norm_ne_zero_iff,show ‖a‖ = C^q from windingCoefficient_southeast_norm p q hq hC _]
    exact pow_ne_zero _ hC.ne'
  have hφ : ∀ᵐ φ ∂μ₀, torusWindingSlice p q hq t (E : ℂ) (q : ℤ) φ ≠ 0 :=
    windingLaurent_nat_ae_ne_zero q hq a b c ha
  let F (k : BlochTorus) := ((E : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det
  let P (k : BlochTorus) : Prop := F k ≠ 0
  have hm : MeasurableSet {k : BlochTorus | P k} := by
    change MeasurableSet {k : BlochTorus | F k ≠ 0}
    have hF : Continuous F := boundaryTorus_det_continuous p q hq t (E : ℂ)
    exact (isOpen_ne_fun (g := fun _ => (0 : ℂ)) hF continuous_const).measurableSet
  have hs : ∀ᵐ φ ∂μ₀, ∀ᵐ ψ ∂μ₀, P (ψ,φ) := by
    filter_upwards [hφ] with φ hφ
    let lo := torusWindingSlice p q hq t (E : ℂ) (-(q : ℤ)) φ
    let mid := torusWindingSlice p q hq t (E : ℂ) 0 φ
    let hi := torusWindingSlice p q hq t (E : ℂ) (q : ℤ) φ
    have hψ := windingLaurent_high_ae_ne_zero lo mid hi hφ
    filter_upwards [hψ] with ψ hψ
    change ((E : ℂ) • 1-boundaryTorusBlock p q hq t ψ φ).det ≠ 0
    rw [boundaryTorus_det_windingLaurent p q hq hpq]
    exact hψ
  exact ae_blochHaar_of_ae_swap hm hs

theorem rationalPlane_logPotential_real_Haar (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (E : ℝ) :
    let t := restoringHops C D x y s
    let ν := siteEnergyMeasure (hamiltonian (rationalFlux p q) t)
        (hamiltonian_selfAdjoint (rationalFlux p q) t)
    let F (k : BlochTorus) := Real.log ‖((E : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖
    Integrable F blochHaar ∧
      siteLogPotential ν E = (((q : ℝ)⁻¹ * ∫ k, F k ∂blochHaar : ℝ) : EReal) := by
  dsimp only
  let t := restoringHops C D x y s
  let ν := siteEnergyMeasure (hamiltonian (rationalFlux p q) t)
        (hamiltonian_selfAdjoint (rationalFlux p q) t)
  let f (n : ℕ) (k : BlochTorus) :=
    Real.log ‖((verticalEnergy E n) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖
  let F (k : BlochTorus) := Real.log ‖((E : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖
  have hf (n : ℕ) : Integrable (f n) blochHaar :=
    (boundaryTorus_log_continuous p q hq t _ (verticalEnergy_im_ne_zero E n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF : Measurable F := Real.measurable_log.comp ((boundaryTorus_det_continuous p q hq t _).norm.measurable)
  have hdown : ∀ᵐ k ∂blochHaar, Antitone (fun n ↦ f n k) := Eventually.of_forall (fun k a b hab ↦ by
    change f b k ≤ f a k
    simp only [f,bloch_log_norm_det_eq_sum p q hq t k _ (verticalEnergy_im_ne_zero E _)]
    apply Finset.sum_le_sum
    intro j _
    exact Real.log_le_log (norm_pos_iff.mpr (sub_real_ne_zero_of_im
      (verticalEnergy_im_ne_zero E b) (blochEigenvalue p q hq t j k)))
      (verticalEnergy_dist_antitone E _ hab))
  have hlim : ∀ᵐ k ∂blochHaar, Tendsto (fun n ↦ f n k) atTop (𝓝 (F k)) := by
    filter_upwards [boundaryTorus_det_ae_ne_zero p q hq hpq hC (D := D) (x := x) (y := y) (s := s) E] with k hk
    have hdet : Continuous (fun z : ℂ => (z • 1-boundaryTorusBlock p q hq t k.1 k.2).det) :=
      ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
    exact (hdet.continuousAt.tendsto.comp (verticalEnergy_tendsto E)).norm.log (norm_ne_zero_iff.mpr hk)
  have he (n : ℕ) : ∫ k, f n k ∂blochHaar = (q : ℝ)*siteLogPotentialOffReal ν (verticalEnergy E n) := by
    rw [rationalPlane_logPotential_offReal p q hq t _ (verticalEnergy_im_ne_zero E n)]
    exact integral_prod_symm _ (hf n)
  have hL (n : ℕ) : (q : ℝ)*Real.log C ≤ ∫ k, f n k ∂blochHaar := by
    rw [he n]
    exact mul_le_mul_of_nonneg_left
      (rationalPlane_potential_lower_offReal p q hq hpq hC _ (verticalEnergy_im_ne_zero E n)) (by positivity)
  have hFi : Integrable F blochHaar := integrable_of_antitone_of_integral_lower hf hF hdown hlim hL
  refine ⟨hFi,?_⟩
  have hM := integral_tendsto_of_tendsto_of_antitone hf hFi hdown hlim
  have hM' := continuous_coe_real_ereal.continuousAt.tendsto.comp (hM.const_mul ((q : ℝ)⁻¹))
  have heq (n : ℕ) : (q : ℝ)⁻¹ * (∫ k, f n k ∂blochHaar) =
      siteLogPotentialOffReal ν (verticalEnergy E n) := by
    rw [he n,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0),one_mul]
  simp only [Function.comp_def,heq] at hM'
  have hsite : Tendsto (fun n ↦ (siteLogPotentialOffReal ν (verticalEnergy E n) : EReal)) atTop
      (𝓝 (siteLogPotential ν E)) := siteLogPotential_vertical_tendsto ν (fluxSite_support t (rationalFlux p q))
  exact tendsto_nhds_unique hsite hM'

#print axioms rationalPlane_logPotential_real_Haar

private theorem phase_haar_real_log_interval (f : AddCircle PhasePeriod → ℝ) :
    ∫ u, f u ∂μ₀ = (2*Real.pi)⁻¹ * ∫ u in 0..2*Real.pi, f (u : AddCircle PhasePeriod) := by
  rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage PhasePeriod 0]
  simp [PhasePeriod,smul_eq_mul]

/-- Equation (4.2) on the real axis: the double phase mean is finite
and the determinant's null set is negligible. -/
theorem rationalPlane_logPotential_printed_real (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (E : ℝ) :
    let t := restoringHops C D x y s
    let ν := siteEnergyMeasure (hamiltonian (rationalFlux p q) t)
      (hamiltonian_selfAdjoint (rationalFlux p q) t)
    siteLogPotential ν E =
      (((q : ℝ)⁻¹ * ((2*Real.pi)⁻¹ * ∫ φ in 0..2*Real.pi, (2*Real.pi)⁻¹ *
        ∫ θ in 0..2*Real.pi, Real.log ‖rationalCharacteristic p q hq θ φ t (E : ℂ)‖) : ℝ) : EReal) := by
  dsimp only
  let t := restoringHops C D x y s
  obtain ⟨hFi,hEq⟩ := rationalPlane_logPotential_real_Haar p q hq hpq hC
    (D := D) (x := x) (y := y) (s := s) E
  rw [hEq,integral_prod_symm _ hFi,phase_haar_real_log_interval]
  congr 3
  apply intervalIntegral.integral_congr
  intro φ _
  let f (ψ : AddCircle PhasePeriod) :=
    Real.log ‖((E : ℂ) • 1-boundaryTorusBlock p q hq t ψ (φ : AddCircle PhasePeriod)).det‖
  have hf : Measurable f := by
    have hpair : Continuous (fun ψ : AddCircle PhasePeriod => (ψ,(φ : AddCircle PhasePeriod))) := by fun_prop
    exact Real.measurable_log.comp (((boundaryTorus_det_continuous p q hq t _).comp hpair).norm.measurable)
  have hm := rational_nsmul_measurePreserving q hq
  have hmap := integral_map (μ := μ₀) hm.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [hm.map_eq] at hmap
  change (∫ ψ, f ψ ∂μ₀) = _
  rw [hmap,phase_haar_real_log_interval]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change f (q • (θ : AddCircle PhasePeriod)) = _
  unfold f
  rw [← QuotientAddGroup.mk_nsmul,nsmul_eq_mul,boundaryTorusBlock_real,boundaryCircleBlock_real,
    rationalBoundaryBlock_residual_det]

#print axioms rationalPlane_logPotential_printed_real
end ExtendedHarper
