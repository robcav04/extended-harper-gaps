import ExtendedHarper.SpectralTrial
import ExtendedHarper.DirectIntegralNorm
import Mathlib.Analysis.Normed.Ring.Units

/-! The direct-integral spectrum argument in §2.2. -/

noncomputable section

namespace ExtendedHarper

open MeasureTheory Filter Set
open scoped ENNReal NNReal

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private def residual {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : ℝ) (A : F →L[ℂ] F) : F →L[ℂ] F :=
  (e : ℂ) • 1 - A

private theorem residual_selfAdjoint {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (e : ℝ) {A : F →L[ℂ] F}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (residual e A) := by
  exact ((show IsSelfAdjoint (e : ℂ) by exact Complex.conj_ofReal e).smul (show IsSelfAdjoint (1 : F →L[ℂ] F) by simp)).sub hA

private theorem not_mem_spectrum_iff_residual {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (e : ℝ) (A : F →L[ℂ] F) :
    (e : ℂ) ∉ spectrum ℂ A ↔ IsUnit (residual e A) := by
  rw [spectrum.notMem_iff]
  rfl

theorem selfAdjoint_of_landauGauge_intertwines (α : ℝ) (L H : PlaneOperator)
    (hH : IsSelfAdjoint H) (hw : landauGauge α * L = H * landauGauge α) :
    IsSelfAdjoint L := by
  -- The gauge is a unit by its explicit inverse and is unitary since its
  -- pointwise multiplier has modulus one.
  obtain ⟨u, hu⟩ := landauGauge_isUnit α
  have hn (x : Plane) : ‖landauGauge α x‖ = ‖x‖ :=
    twistedShiftLinear_norm _ _ (fun p => intMagneticPhase_norm α (gaugeExponent p)) x
  have ha : (landauGauge α).adjoint * landauGauge α = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp hn
  have hstar : star (u : PlaneOperator) = (↑u⁻¹ : PlaneOperator) := by
    have hh := congrArg (fun x : PlaneOperator => x * ↑u⁻¹) ha
    rwa [← hu, mul_assoc, Units.mul_inv, mul_one, one_mul] at hh
  have he := congrArg (fun x : PlaneOperator => (↑u⁻¹ : PlaneOperator) * x) hw
  simp only [← hu, ← mul_assoc, Units.inv_mul, one_mul] at he
  rw [he, ← hstar]
  exact hH.conjugate' (u : PlaneOperator)

/-- The partial Fourier transform represents a plane operator as the given
family, almost everywhere on every transformed vector. -/
def TransverseActsBy (L : PlaneOperator) (J : AddCircle PhasePeriod → RowOperator) : Prop :=
  ∀ x : Plane, ∀ᵐ φ ∂μ₀, ∀ z : Row, (∀ j, transverseFourier x j φ = z j) →
    ∀ j, transverseFourier (L x) j φ = J φ z j

private theorem transverse_residual_acts (L : PlaneOperator) (J : AddCircle PhasePeriod → RowOperator)
    (hLJ : TransverseActsBy L J) (e : ℝ) :
    TransverseActsBy (residual e L) (fun φ => residual e (J φ)) := by
  intro x
  have hc j : ⇑(transverseFourier (residual e L x) j) =ᵐ[μ₀] fun φ =>
      (e : ℂ)*transverseFourier x j φ - transverseFourier (L x) j φ := by
    let a := transverseFourier x j
    let b := transverseFourier (L x) j
    have he : transverseFourier (residual e L x) j = (e : ℂ) • a - b := by
      change transverseFourier ((e : ℂ) • x - L x) j = _
      simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, a, b]
    rw [he]
    filter_upwards [Lp.coeFn_sub ((e : ℂ) • a) b, Lp.coeFn_smul (e : ℂ) a] with φ h₁ h₂
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂
    rw [h₁,h₂]
  filter_upwards [ae_all_iff.mpr hc, hLJ x] with φ hφ hLφ
  intro z hz j
  change transverseFourier (residual e L x) j φ = (e : ℂ)*z j - J φ z j
  rw [hφ j, hz j, hLφ z hz j]

private theorem row_resolvents_uniform (e : ℝ) (J : AddCircle PhasePeriod → RowOperator)
    (hJ : Continuous J)
    (h : ∀ φ, (e : ℂ) ∉ spectrum ℂ (J φ)) :
    ∃ K : ℝ≥0, ∀ φ x, ‖x‖ ≤ K * ‖residual e (J φ) x‖ := by
  let A φ := residual e (J φ)
  have hU φ : IsUnit (A φ) := (not_mem_spectrum_iff_residual _ _).mp (h φ)
  have hc : Continuous A :=
    continuous_const.sub hJ
  have hi : Continuous (fun φ => Ring.inverse (A φ)) := by
    apply continuous_iff_continuousAt.mpr
    intro φ
    obtain ⟨u, hu⟩ := hU φ
    have hh : ContinuousAt Ring.inverse (A φ) := hu ▸ NormedRing.inverse_continuousAt u
    exact hh.comp hc.continuousAt
  obtain ⟨ψ, _, hψ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hi.norm.continuousOn
  exact ⟨‖Ring.inverse (A ψ)‖₊, fun φ x => (norm_le_norm_unit_inverse _ (hU φ) x).trans
    (mul_le_mul_of_nonneg_right (hψ (Set.mem_univ _)) (norm_nonneg _))⟩

/-- A real energy outside every row spectrum is outside the plane spectrum.
The row inverse is uniformly bounded on the phase circle, and the
pointwise estimate integrates to a lower bound for the plane residual. -/
theorem not_mem_spectrum_of_fibre_resolvents (L : PlaneOperator) (J : AddCircle PhasePeriod → RowOperator)
    (hL : IsSelfAdjoint L) (hJ : Continuous J) (hLJ : TransverseActsBy L J) (e : ℝ)
    (h : ∀ φ, (e : ℂ) ∉ spectrum ℂ (J φ)) :
    (e : ℂ) ∉ spectrum ℂ L := by
  obtain ⟨K,hK⟩ := row_resolvents_uniform e J hJ h
  rw [not_mem_spectrum_iff_residual]
  apply isUnit_of_selfAdjoint_lowerBound _ (residual_selfAdjoint _ hL) K
  intro x
  let y := residual e L x
  let u := transverseFourier x
  let v := transverseFourier y
  have hae : ∀ᵐ φ ∂μ₀, (∑' j, ‖u j φ‖ₑ ^ 2) ≤ ((K : ℝ≥0∞)^2) * ∑' j, ‖v j φ‖ₑ ^ 2 := by
    filter_upwards [fourierRows_ae_mem u, transverse_residual_acts L J hLJ e x] with φ hu huv
    let z : Row := ⟨fun j => u j φ, hu⟩
    let w := residual e (J φ) z
    have hv j : w j = v j φ := (huv z (fun _ => rfl) j).symm
    have hh := ENNReal.ofReal_le_ofReal (hK φ z)
    rw [ofReal_norm, ENNReal.ofReal_mul K.coe_nonneg, ofReal_norm, ENNReal.ofReal_coe_nnreal] at hh
    have h2 := pow_le_pow_left' hh 2
    rw [mul_pow, lp_sq_eq_tsum_enorm z, lp_sq_eq_tsum_enorm w] at h2
    simpa only [hv] using h2
  have hm : AEMeasurable (fun φ => ∑' j, ‖v j φ‖ₑ ^ 2) μ₀ :=
    AEMeasurable.tsum (fun j => (Lp.aestronglyMeasurable (v j)).enorm.pow_const _)
  have hsq := lintegral_mono_ae hae
  rw [lintegral_const_mul'' _ hm, ← fourierRows_sq_eq_lintegral u,
    ← fourierRows_sq_eq_lintegral v, ← mul_pow] at hsq
  have ht : ((K : ℝ≥0∞) * ‖v‖ₑ)^2 ≠ ∞ := by
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp))
  have hr := ENNReal.toReal_mono ht hsq
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm] at hr
  have hh : ‖u‖ ≤ (K : ℝ) * ‖v‖ := by
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hr
  simpa [u,v,y] using hh

private def phaseTensor (z : Row) (g : PhaseFibre) : FourierRows :=
  ⟨fun j => z j • g, Memℓp.of_norm (by
    have h := (lp.memℓp z).norm.const_smul ‖g‖
    convert h using 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, norm_smul]
    exact mul_comm _ _)⟩

private theorem phaseTensor_norm (z : Row) (g : PhaseFibre) :
    ‖phaseTensor z g‖ = ‖z‖ * ‖g‖ := by
  have h : ‖phaseTensor z g‖ₑ ^ 2 = (‖g‖ₑ * ‖z‖ₑ)^2 := by
    rw [lp_sq_eq_tsum_enorm, mul_pow, lp_sq_eq_tsum_enorm z, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    change ‖z j • g‖ₑ ^ 2 = _
    rw [← ofReal_norm, norm_smul, ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, ofReal_norm, mul_pow, mul_comm]
  have hh := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, toReal_enorm, mul_comm ‖g‖ ‖z‖] at hh
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hh

private theorem phaseTensor_ae (z : Row) (g : PhaseFibre) :
    ∀ᵐ φ ∂μ₀, ∀ j, phaseTensor z g j φ = z j * g φ := by
  apply ae_all_iff.mpr
  intro j
  exact Lp.coeFn_smul (z j) g

private theorem exists_phase_cutoff {U : Set (AddCircle PhasePeriod)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ g : PhaseFibre, ‖g‖ = 1 ∧ ∀ᵐ φ ∂μ₀, φ ∉ U → g φ = 0 := by
  let g₀ : PhaseFibre := indicatorConstLp 2 hU.measurableSet (measure_ne_top μ₀ U) (1 : ℂ)
  have hm : 0 < (μ₀ U).toReal := ENNReal.toReal_pos (hU.measure_pos μ₀ hne).ne' (measure_ne_top μ₀ U)
  have hp : 0 < ‖g₀‖ := by
    unfold g₀
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact Real.rpow_pos_of_pos hm _
  let c : ℂ := ((‖g₀‖⁻¹ : ℝ) : ℂ)
  refine ⟨c • g₀, ?_, ?_⟩
  · rw [norm_smul, show ‖c‖ = ‖g₀‖⁻¹ by simp [c], inv_mul_cancel₀ hp.ne']
  · filter_upwards [Lp.coeFn_smul c g₀,
      indicatorConstLp_coeFn_notMem (p := 2) (hs := hU.measurableSet)
        (hμs := measure_ne_top μ₀ U) (c := (1 : ℂ))] with φ h₁ h₂ hφ
    rw [h₁]
    change c * g₀ φ = 0
    rw [h₂ hφ, mul_zero]

/-- A finite longitudinal trial, multiplied by a unit phase cutoff supported
where the row residual stays small, supplies a plane trial. -/
theorem mem_spectrum_of_fibre_spectral (L : PlaneOperator) (J : AddCircle PhasePeriod → RowOperator)
    (hJ : Continuous J) (hJs : ∀ φ, IsSelfAdjoint (J φ)) (hLJ : TransverseActsBy L J) (e : ℝ)
    (ψ : AddCircle PhasePeriod) (hψ : (e : ℂ) ∈ spectrum ℂ (J ψ)) :
    (e : ℂ) ∈ spectrum ℂ L := by
  by_contra hplane
  let A := residual e L
  let B φ := residual e (J φ)
  have hA : IsUnit A := (not_mem_spectrum_iff_residual _ _).mp hplane
  have hB : ¬ IsUnit (B ψ) := fun hu => (not_mem_spectrum_iff_residual _ _).mpr hu hψ
  let ε := (2 * (‖Ring.inverse A‖ + 1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨z, _, hz, hres⟩ := exists_finite_small_residual (B ψ)
    (residual_selfAdjoint _ (hJs ψ)) hB ε hε
  let U := {φ | ‖B φ z‖ < ε}
  have hBc : Continuous B := continuous_const.sub hJ
  have hU : IsOpen U := isOpen_lt ((hBc.clm_apply continuous_const).norm) continuous_const
  obtain ⟨g,hg,hgU⟩ := exists_phase_cutoff hU ⟨ψ,hres⟩
  let u := phaseTensor z g
  let x := transverseFourier.symm u
  let v := transverseFourier (A x)
  have hxu : transverseFourier x = u := transverseFourier.apply_symm_apply u
  have hx : ‖x‖ = 1 := by
    rw [← transverseFourier.norm_map, hxu]
    simp [u, phaseTensor_norm, hz, hg]
  have hae : ∀ᵐ φ ∂μ₀, (∑' j, ‖v j φ‖ₑ ^ 2) ≤ ENNReal.ofReal (ε^2) * ‖g φ‖ₑ ^ 2 := by
    have ht := phaseTensor_ae z g
    have haction := transverse_residual_acts L J hLJ e x
    rw [hxu] at haction
    filter_upwards [ht, haction, hgU] with φ hφ hact hzoff
    have hf j : v j φ = (B φ z) j * g φ := by
      have hh : ∀ k, u k φ = ((g φ) • z : Row) k := by
        intro k
        rw [hφ k]
        change z k * g φ = g φ * z k
        exact mul_comm _ _
      have hv := hact ((g φ) • z) hh j
      change v j φ = _
      rw [hv]
      change B φ (g φ • z) j = _
      rw [map_smul]
      exact mul_comm _ _
    have hs : (∑' j, ‖v j φ‖ₑ ^ 2) = ‖g φ‖ₑ ^ 2 * ‖B φ z‖ₑ ^ 2 := by
      rw [lp_sq_eq_tsum_enorm, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro j
      rw [hf, ← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
        ofReal_norm, ofReal_norm, mul_pow, mul_comm]
    rw [hs, mul_comm (ENNReal.ofReal (ε^2))]
    by_cases hφU : φ ∈ U
    · apply mul_le_mul' le_rfl
      have hh : ‖B φ z‖ < ε := hφU
      rw [ENNReal.ofReal_pow hε.le]
      exact pow_le_pow_left' (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hh.le) 2
    · simp [hzoff hφU]
  have hsq := lintegral_mono_ae hae
  rw [← fourierRows_sq_eq_lintegral v,
    lintegral_const_mul'' _ ((Lp.aestronglyMeasurable g).enorm.pow_const _),
    phaseFibre_sq, show ‖g‖ₑ = 1 by rw [← ofReal_norm, hg, ENNReal.ofReal_one],
    one_pow, mul_one] at hsq
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
  have hv : ‖v‖ ≤ ε := by
    rw [ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_ofReal (sq_nonneg _)] at hr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num : 2 ≠ 0)).mp hr
  have hh := norm_le_norm_unit_inverse _ hA x
  rw [hx, ← transverseFourier.norm_map (A x)] at hh
  have hle := hh.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  dsimp [ε] at hle
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul] at hle
  linarith [norm_nonneg (Ring.inverse A)]

theorem spectrum_eq_of_landauGauge_intertwines (α : ℝ) (L H : PlaneOperator)
    (hw : landauGauge α * L = H * landauGauge α) :
    spectrum ℂ L = spectrum ℂ H := by
  obtain ⟨u, hu⟩ := landauGauge_isUnit α
  have he := congrArg (fun x : PlaneOperator => (↑u⁻¹ : PlaneOperator) * x) hw
  simp only [← hu, ← mul_assoc, Units.inv_mul, one_mul] at he
  rw [he]
  exact spectrum.units_conjugate' (u := u)

/-- The common spectrum of a continuous self-adjoint row family is the
spectrum of the plane via the manuscript's two direct-integral arguments. -/
theorem fibre_spectrum_eq_of_common (L : PlaneOperator) (J : AddCircle PhasePeriod → RowOperator)
    (hL : IsSelfAdjoint L) (hJ : Continuous J) (hJs : ∀ φ, IsSelfAdjoint (J φ))
    (hLJ : TransverseActsBy L J) (ψ : AddCircle PhasePeriod)
    (hcommon : ∀ φ, spectrum ℂ (J φ) = spectrum ℂ (J ψ)) :
    spectrum ℂ (J ψ) = spectrum ℂ L := by
  apply le_antisymm
  · intro z hz
    have he := (hJs ψ).mem_spectrum_eq_re hz
    rw [he] at hz ⊢
    exact mem_spectrum_of_fibre_spectral L J hJ hJs hLJ z.re ψ hz
  · intro z hz
    have he := hL.mem_spectrum_eq_re hz
    rw [he] at hz ⊢
    by_contra hn
    have hrows φ : (z.re : ℂ) ∉ spectrum ℂ (J φ) := by rwa [hcommon]
    exact not_mem_spectrum_of_fibre_resolvents L J hL hJ hLJ z.re hrows hz

private theorem eastward_transverseActsBy (α : ℝ) (t : Hoppings) :
    TransverseActsBy (landauHamiltonian α t) (eastwardJacobiOperator α t) := by
  intro x
  filter_upwards [ae_all_iff.mpr (transverse_jacobi_row α t x)] with φ h
  intro f hf j
  rw [h j, eastwardJacobiOperator_apply]
  exact congrArg (fun g => jacobiRowAction α t φ g j) (funext hf)

/-- At irrational flux every ordinary eastward Jacobi row has exactly
the plane spectrum, by the manuscript's direct-integral argument. -/
theorem eastwardJacobi_spectrum_eq_plane (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (ψ : AddCircle PhasePeriod) :
    spectrum ℂ (eastwardJacobiOperator α t ψ) = spectrum ℂ (hamiltonian α t) := by
  rw [← spectrum_eq_of_landauGauge_intertwines α _ _ (landauGauge_intertwines_H α t)]
  exact fibre_spectrum_eq_of_common _ _
    (selfAdjoint_of_landauGauge_intertwines α _ _ (hamiltonian_selfAdjoint α t)
      (landauGauge_intertwines_H α t)) (eastwardJacobiOperator_continuous α t)
    (eastwardJacobiOperator_selfAdjoint α t) (eastward_transverseActsBy α t) ψ
    (fun φ => spectrum_eastwardJacobi_eq_of_irrational α hα t φ ψ)

#print axioms eastwardJacobi_spectrum_eq_plane
#print axioms mem_spectrum_of_fibre_spectral
#print axioms not_mem_spectrum_of_fibre_resolvents

end ExtendedHarper
