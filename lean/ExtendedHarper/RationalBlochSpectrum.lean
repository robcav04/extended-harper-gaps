import ExtendedHarper.RationalBlochMatrix
import ExtendedHarper.DirectIntegralSpectrum

/-! The spectrum of the actual periodic row is the union of its finite
Bloch spectra. Use the same compact-family inverse and localized trial
arguments as for the transverse direct integral. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter WithLp
open scoped Matrix ENNReal NNReal

set_option maxHeartbeats 650000

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem blochRows_sq_eq_lintegral {q : ℕ} (u : BlochRows q) :
    ‖u‖ₑ^2 = ∫⁻ ψ, ∑ j : Fin q, ‖u j ψ‖ₑ^2 ∂μ₀ := by
  calc
    _ = ∫⁻ ψ, ∑' j : Fin q, ‖u j ψ‖ₑ^2 ∂μ₀ := by
      rw [lintegral_tsum (fun j => (Lp.aestronglyMeasurable (u j)).enorm.pow_const _),
        lp_sq_eq_tsum_enorm]
      simp_rw [phaseFibre_sq]
    _ = _ := by simp only [tsum_fintype]

private theorem euclidean_enorm_sq {q : ℕ} (z : EuclideanSpace ℂ (Fin q)) :
    ‖z‖ₑ^2 = ∑ j : Fin q, ‖z j‖ₑ^2 := by
  calc
    _ = ENNReal.ofReal (‖z‖^2) := by rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    _ = _ := by
      rw [EuclideanSpace.norm_sq_eq,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

private def asFibreOperator {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q) :=
  (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)) M

private theorem asFibreOperator_apply {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ)
    (z : EuclideanSpace ℂ (Fin q)) (j : Fin q) :
    asFibreOperator M z j = (M *ᵥ ofLp z) j := rfl

private theorem asFibreOperator_continuous {q : ℕ} : Continuous (@asFibreOperator q) :=
  (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional

private theorem asFibreOperator_selfAdjoint {q : ℕ} {M : Matrix (Fin q) (Fin q) ℂ}
    (h : M.IsHermitian) : IsSelfAdjoint (asFibreOperator M) := by
  unfold asFibreOperator
  rw [IsSelfAdjoint,← map_star]
  exact congrArg (fun T : Matrix (Fin q) (Fin q) ℂ =>
    (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)) T) h.eq

private theorem asFibreOperator_isUnit_iff {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    IsUnit (asFibreOperator M) ↔ M.det ≠ 0 := by
  unfold asFibreOperator
  rw [isUnit_map_iff,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

private theorem bloch_uniform_bound {q : ℕ}
    (M : AddCircle PhasePeriod → Matrix (Fin q) (Fin q) ℂ)
    (hM : Continuous M) (h : ∀ ψ, (M ψ).det ≠ 0) :
    ∃ K : ℝ≥0, ∀ ψ z, ‖z‖ ≤ K * ‖asFibreOperator (M ψ) z‖ := by
  let B ψ := asFibreOperator (M ψ)
  have hU ψ : IsUnit (B ψ) := (asFibreOperator_isUnit_iff _).2 (h ψ)
  have hc : Continuous B := asFibreOperator_continuous.comp hM
  have hi : Continuous (fun ψ => Ring.inverse (B ψ)) := by
    apply continuous_iff_continuousAt.mpr
    intro ψ
    obtain ⟨u,hu⟩ := hU ψ
    have hh : ContinuousAt Ring.inverse (B ψ) := hu ▸ NormedRing.inverse_continuousAt u
    exact hh.comp hc.continuousAt
  obtain ⟨ψ,_,hψ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hi.norm.continuousOn
  exact ⟨‖Ring.inverse (B ψ)‖₊, fun φ z => (norm_le_norm_unit_inverse _ (hU φ) z).trans
    (mul_le_mul_of_nonneg_right (hψ (Set.mem_univ _)) (norm_nonneg _))⟩

theorem isUnit_of_bloch_det_nonzero {q : ℕ} {hq : 0 < q} {A : RowOperator}
    {M : AddCircle PhasePeriod → Matrix (Fin q) (Fin q) ℂ}
    (hA : IsSelfAdjoint A) (hM : Continuous M) (h : BlochIntertwines hq A M)
    (hd : ∀ ψ, (M ψ).det ≠ 0) : IsUnit A := by
  obtain ⟨K,hK⟩ := bloch_uniform_bound M hM hd
  apply isUnit_of_selfAdjoint_lowerBound _ hA K
  intro x
  let u := longitudinalBloch hq x
  let v := longitudinalBloch hq (A x)
  have hr : ∀ᵐ ψ ∂μ₀, ∀ j, v j ψ = (M ψ *ᵥ fun l => u l ψ) j :=
    ae_all_iff.mpr (h x)
  have hae : ∀ᵐ ψ ∂μ₀, (∑ j : Fin q, ‖u j ψ‖ₑ^2) ≤ ((K : ℝ≥0∞)^2) * ∑ j : Fin q, ‖v j ψ‖ₑ^2 := by
    filter_upwards [hr] with ψ hψ
    let z : EuclideanSpace ℂ (Fin q) := toLp 2 (fun j => u j ψ)
    let w := asFibreOperator (M ψ) z
    have hw (j : Fin q) : w j = v j ψ := (hψ j).symm
    have hh := ENNReal.ofReal_le_ofReal (hK ψ z)
    rw [ofReal_norm,ENNReal.ofReal_mul K.coe_nonneg,ofReal_norm,ENNReal.ofReal_coe_nnreal] at hh
    have h2 := pow_le_pow_left' hh 2
    rw [mul_pow,euclidean_enorm_sq z,euclidean_enorm_sq w] at h2
    simpa only [hw] using h2
  have hm : AEMeasurable (fun ψ => ∑ j : Fin q, ‖v j ψ‖ₑ^2) μ₀ := by
    have hm' : AEMeasurable (fun ψ => ∑' j : Fin q, ‖v j ψ‖ₑ^2) μ₀ :=
      AEMeasurable.tsum (fun j => (Lp.aestronglyMeasurable (v j)).enorm.pow_const _)
    simpa only [tsum_fintype] using hm'
  have hsq := lintegral_mono_ae hae
  rw [lintegral_const_mul'' _ hm,← blochRows_sq_eq_lintegral u,← blochRows_sq_eq_lintegral v,← mul_pow] at hsq
  have ht : ((K : ℝ≥0∞)*‖v‖ₑ)^2 ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp))
  have hr' := ENNReal.toReal_mono ht hsq
  simp only [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.coe_toReal,toReal_enorm] at hr'
  have hh : ‖u‖ ≤ (K : ℝ)*‖v‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hr'
  simpa [u,v] using hh

private theorem bloch_exists_cutoff {U : Set (AddCircle PhasePeriod)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ g : PhaseFibre, ‖g‖ = 1 ∧ ∀ᵐ ψ ∂μ₀, ψ ∉ U → g ψ = 0 := by
  let g₀ : PhaseFibre := indicatorConstLp 2 hU.measurableSet (measure_ne_top μ₀ U) (1 : ℂ)
  have hm : 0 < (μ₀ U).toReal := ENNReal.toReal_pos (hU.measure_pos μ₀ hne).ne' (measure_ne_top μ₀ U)
  have hp : 0 < ‖g₀‖ := by
    unfold g₀
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul]
    exact Real.rpow_pos_of_pos hm _
  let c : ℂ := ((‖g₀‖⁻¹ : ℝ) : ℂ)
  refine ⟨c • g₀,?_,?_⟩
  · rw [norm_smul,show ‖c‖ = ‖g₀‖⁻¹ by simp [c],inv_mul_cancel₀ hp.ne']
  · filter_upwards [Lp.coeFn_smul c g₀,
      indicatorConstLp_coeFn_notMem (p := 2) (hs := hU.measurableSet)
        (hμs := measure_ne_top μ₀ U) (c := (1 : ℂ))] with ψ h₁ h₂ hψ
    rw [h₁]
    change c * g₀ ψ = 0
    rw [h₂ hψ,mul_zero]

private def blochTensor {q : ℕ} (z : EuclideanSpace ℂ (Fin q)) (g : PhaseFibre) : BlochRows q :=
  ⟨fun j => z j • g,Memℓp.all _⟩

private theorem blochTensor_norm {q : ℕ} (z : EuclideanSpace ℂ (Fin q)) (g : PhaseFibre) :
    ‖blochTensor z g‖ = ‖z‖*‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← Real.rpow_two ‖blochTensor z g‖,
    ← show (2 : ENNReal).toReal = 2 by norm_num,lp.norm_rpow_eq_tsum (by norm_num),
    tsum_fintype,mul_pow,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  simp [blochTensor,norm_smul,mul_pow]

theorem not_isUnit_of_bloch_det_zero {q : ℕ} {hq : 0 < q} {A : RowOperator}
    {M : AddCircle PhasePeriod → Matrix (Fin q) (Fin q) ℂ}
    (hM : Continuous M) (h : BlochIntertwines hq A M)
    (ψ₀ : AddCircle PhasePeriod) (hs : (M ψ₀).IsHermitian) (hd : (M ψ₀).det = 0) :
    ¬ IsUnit A := by
  intro hA
  let B ψ := asFibreOperator (M ψ)
  have hB : ¬ IsUnit (B ψ₀) := fun hu => (asFibreOperator_isUnit_iff _).1 hu hd
  let ε := (2*(‖Ring.inverse A‖+1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨z,hz,hres⟩ := exists_small_residual (B ψ₀) (asFibreOperator_selfAdjoint hs) hB ε hε
  let U := {ψ | ‖B ψ z‖ < ε}
  have hBc : Continuous B := asFibreOperator_continuous.comp hM
  have hU : IsOpen U := isOpen_lt ((hBc.clm_apply continuous_const).norm) continuous_const
  obtain ⟨g,hg,hgU⟩ := bloch_exists_cutoff hU ⟨ψ₀,hres⟩
  let u := blochTensor z g
  let x := (longitudinalBloch hq).symm u
  let v := longitudinalBloch hq (A x)
  have hxu : longitudinalBloch hq x = u := (longitudinalBloch hq).apply_symm_apply u
  have hx : ‖x‖ = 1 := by
    rw [← (longitudinalBloch hq).norm_map,hxu]
    simp [u,blochTensor_norm,hz,hg]
  have ht : ∀ᵐ ψ ∂μ₀, ∀ j, u j ψ = z j * g ψ := by
    apply ae_all_iff.mpr
    intro j
    exact Lp.coeFn_smul (z j) g
  have ha : ∀ᵐ ψ ∂μ₀, ∀ j, v j ψ = (M ψ *ᵥ fun l => u l ψ) j := by
    have hh := h x
    rw [hxu] at hh
    exact ae_all_iff.mpr hh
  have hae : ∀ᵐ ψ ∂μ₀, (∑ j : Fin q, ‖v j ψ‖ₑ^2) ≤ ENNReal.ofReal (ε^2)*‖g ψ‖ₑ^2 := by
    filter_upwards [ht,ha,hgU] with ψ htψ haψ hoff
    have hv (j : Fin q) : v j ψ = (B ψ z) j*g ψ := by
      rw [haψ,show (fun l => u l ψ) = (g ψ) • ofLp z from funext fun l => (htψ l).trans (mul_comm _ _)]
      rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
      rfl
    have hh : (∑ j : Fin q, ‖v j ψ‖ₑ^2) = ‖B ψ z‖ₑ^2*‖g ψ‖ₑ^2 := by
      rw [euclidean_enorm_sq,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hv,← ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm,mul_pow]
    rw [hh]
    by_cases hp : ψ ∈ U
    · apply mul_le_mul' _ le_rfl
      have hlt : ‖B ψ z‖ < ε := hp
      rw [ENNReal.ofReal_pow hε.le]
      exact pow_le_pow_left' (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hlt.le) 2
    · simp [hoff hp]
  have hsq := lintegral_mono_ae hae
  rw [← blochRows_sq_eq_lintegral v,lintegral_const_mul'' _ ((Lp.aestronglyMeasurable g).enorm.pow_const _),
    phaseFibre_sq,show ‖g‖ₑ = 1 by rw [← ofReal_norm,hg,ENNReal.ofReal_one],one_pow,mul_one] at hsq
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
  have hv : ‖v‖ ≤ ε := by
    rw [ENNReal.toReal_pow,toReal_enorm,ENNReal.toReal_ofReal (sq_nonneg _)] at hr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num : 2 ≠ 0)).mp hr
  have hh := norm_le_norm_unit_inverse _ hA x
  rw [hx,← (longitudinalBloch hq).norm_map (A x)] at hh
  have hle := hh.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  dsimp [ε] at hle
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at hle
  linarith [norm_nonneg (Ring.inverse A)]

#print axioms isUnit_of_bloch_det_nonzero
#print axioms not_isUnit_of_bloch_det_zero

end ExtendedHarper
