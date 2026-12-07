import ExtendedHarper.JMLargeShift
import ExtendedHarper.AnalyticJointLyapunovContinuity

/-! From the first-harmonic transfer to its positive imaginary
Lyapunov asymptote. This applies fixed-strip joint continuity only where the
limiting constant matrix has a nonzero determinant. -/

noncomputable section

namespace ExtendedHarper

open Filter Topology Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 800000

private theorem jmPhasePeriod_ne : (PhasePeriod : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (phasePeriod_pos.out.ne')

private def jmReducedRadians (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E q z : ℂ) : TransferMatrix :=
  jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E q (z/(PhasePeriod : ℂ))

private def jmRawRadians (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) (z : ℂ) : TransferMatrix :=
  jmTransfer ℓ₁ ℓ₂ ℓ₃ β E (z/(PhasePeriod : ℂ)+(y : ℂ)*Complex.I)

private theorem jmReducedRadians_per (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E q z : ℂ) :
    jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E q (z+(PhasePeriod : ℂ)) =
      jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E q z := by
  unfold jmReducedRadians
  rw [add_div, div_self jmPhasePeriod_ne]
  exact jmReducedFamily_periodic ℓ₁ ℓ₂ ℓ₃ β E q _

private theorem jmReducedRadians_entire (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E q : ℂ) :
    AnalyticOnNhd ℂ (jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E q) Set.univ := by
  intro z _
  exact (jmReducedFamily_entire ℓ₁ ℓ₂ ℓ₃ β E q _ (mem_univ _)).comp
    (show AnalyticAt ℂ (fun w : ℂ => w/(PhasePeriod : ℂ)) z by fun_prop)

private theorem jmReducedRadians_joint (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) :
    Continuous (Function.uncurry (jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E)) := by
  have hm : Continuous (fun p : ℂ × ℂ => (p.1,p.2/(PhasePeriod : ℂ))) := by fun_prop
  have hh := (jmReducedFamily_joint_continuous ℓ₁ ℓ₂ ℓ₃ β E).comp hm
  change Continuous (fun p : ℂ × ℂ =>
    jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E p.1 (p.2/(PhasePeriod : ℂ)))
  exact hh

private theorem jmRadians_phase_exp (z : ℂ) :
    Complex.exp (2*(Real.pi : ℂ)*Complex.I*(z/(PhasePeriod : ℂ))) =
      Complex.exp (z*Complex.I) := by
  congr 1
  simp only [PhasePeriod, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem jmRadians_demod_raw (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) (z : ℂ) :
    jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E (jmDamping y : ℂ) z =
      (Complex.exp (z*Complex.I)*(jmDamping y : ℂ)) • jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y z := by
  rw [jmReducedRadians, jmReducedFamily_at_damping]
  change Complex.exp (2*(Real.pi : ℂ)*Complex.I*(z/(PhasePeriod : ℂ))) •
    ((jmDamping y : ℂ) • jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y z) = _
  rw [jmRadians_phase_exp, smul_smul]

private theorem jmDamping_pos (y : ℝ) : 0 < jmDamping y := Real.exp_pos _
private theorem jmDamping_ne (y : ℝ) : (jmDamping y : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (jmDamping_pos y).ne'

private theorem jmRadians_raw_demod (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) (z : ℂ) :
    jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y z =
      (Complex.exp (z*Complex.I)*(jmDamping y : ℂ))⁻¹ •
        jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E (jmDamping y : ℂ) z := by
  rw [jmRadians_demod_raw, smul_smul, inv_mul_cancel₀
    (mul_ne_zero (Complex.exp_ne_zero _) (jmDamping_ne y)), one_smul]

private theorem jmRadians_factor_per (y : ℝ) (z : ℂ) :
    Complex.exp ((z+(PhasePeriod : ℂ))*Complex.I)*(jmDamping y : ℂ) =
      Complex.exp (z*Complex.I)*(jmDamping y : ℂ) := by
  rw [add_mul, Complex.exp_add]
  simp [PhasePeriod, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]

private theorem jmRawRadians_per (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) (z : ℂ) :
    jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y (z+(PhasePeriod : ℂ)) = jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y z := by
  rw [jmRadians_raw_demod, jmRadians_raw_demod, jmRadians_factor_per, jmReducedRadians_per]

private theorem jmRawRadians_entire (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) :
    AnalyticOnNhd ℂ (jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y) Set.univ := by
  intro z _
  rw [show jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y =
      fun w => (Complex.exp (w*Complex.I)*(jmDamping y : ℂ))⁻¹ •
        jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E (jmDamping y : ℂ) w from
    funext (jmRadians_raw_demod ℓ₁ ℓ₂ ℓ₃ β E y)]
  have ha : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w*Complex.I)*(jmDamping y : ℂ)) z := by
    fun_prop
  exact (ha.inv (mul_ne_zero (Complex.exp_ne_zero _) (jmDamping_ne y))).smul
    (jmReducedRadians_entire ℓ₁ ℓ₂ ℓ₃ β E _ _ (mem_univ _))

private theorem jmLeadingPlus_det_ne {ℓ₁ ℓ₃ : ℝ} (β : ℝ) (h : ℓ₁*ℓ₃ ≠ 0) :
    (jmLeadingPlus ℓ₁ ℓ₃ β).det ≠ 0 := by
  have he := congrArg (fun p : Polynomial ℂ => p.eval 0)
    (jmLeadingPlus_charpoly ℓ₁ ℓ₃ β)
  rw [Matrix.eval_charpoly] at he
  simp at he
  rw [Matrix.det_neg, Fintype.card_fin] at he
  norm_num at he
  rw [he]
  exact_mod_cast h

private theorem jmReducedRadians_zero (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E 0 z = jmLeadingPlus ℓ₁ ℓ₃ β := by
  simp [jmReducedRadians]

private theorem jmReducedRadians_det_eventually (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (h : ℓ₁*ℓ₃ ≠ 0) :
    ∀ᶠ q : ℂ in 𝓝 0, (jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E q 0).det ≠ 0 := by
  have hm : Continuous (fun q : ℂ => (q,(0:ℂ))) := continuous_id.prodMk continuous_const
  have hc : Continuous (fun q : ℂ => jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E q 0) := by
    simpa only [Function.comp_def, Function.uncurry] using
      (jmReducedRadians_joint ℓ₁ ℓ₂ ℓ₃ β E).comp hm
  have hentry (i j : Fin 2) : Continuous (fun q : ℂ => jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E q 0 i j) := by
    let L : TransferMatrix →ₗ[ℂ] ℂ :=
      ⟨⟨fun M => M i j, fun P Q => rfl⟩, fun c P => rfl⟩
    exact L.continuous_of_finiteDimensional.comp hc
  have hd : Continuous (fun q : ℂ => (jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E q 0).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  apply hd.continuousAt.eventually (isOpen_ne.mem_nhds ?_)
  change (jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E 0 0).det ≠ 0
  rw [jmReducedRadians_zero]
  exact jmLeadingPlus_det_ne β h

private theorem jmRawRadians_det_of_reduced (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ)
    (h : (jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E (jmDamping y : ℂ) 0).det ≠ 0) :
    (jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y 0).det ≠ 0 := by
  intro he
  rw [jmRadians_demod_raw, Matrix.det_smul, he, mul_zero] at h
  exact h rfl

private theorem jmStrip_zero : (0 : ℂ) ∈ analyticDetStrip (-1) 1 := by
  norm_num [analyticDetStrip, mem_Ioo]

private theorem jmZeroShift : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num

private def jmReducedL (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E q : ℂ) : ℝ :=
  analyticShiftLyapunov (l := -1) (r := 1) (jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E q)
    (PhasePeriod*β) 0 (fun z _ => jmReducedRadians_per ℓ₁ ℓ₂ ℓ₃ β E q z)

/-- At a complex displacement of `y` turns, take the top exponent of the
undivided transfer, sampled along real phases at fixed frequency. -/
def jmShiftLyapunov (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) : ℝ :=
  analyticShiftLyapunov (l := -1) (r := 1) (jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y)
    (PhasePeriod*β) 0 (fun z _ => jmRawRadians_per ℓ₁ ℓ₂ ℓ₃ β E y z)

private theorem jmReducedL_continuousAt_zero (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hβ : Irrational β) (h : ℓ₁*ℓ₃ ≠ 0) :
    ContinuousAt (jmReducedL ℓ₁ ℓ₂ ℓ₃ β E) 0 := by
  apply jm_theorem_2_19_fixedStrip (by norm_num) (by norm_num)
    (jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E) (fun _ => β)
    (jmReducedRadians_joint ℓ₁ ℓ₂ ℓ₃ β E).continuousOn continuous_const hβ
  · intro q
    exact (jmReducedRadians_entire ℓ₁ ℓ₂ ℓ₃ β E q).mono (subset_univ _)
  · exact ⟨0, jmStrip_zero, by rw [jmReducedRadians_zero]; exact jmLeadingPlus_det_ne β h⟩

private theorem jmPhaseCharacter (r : ℝ) :
    fourier 1 (r : 𝕋) = Complex.exp ((r : ℂ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  simp only [PhasePeriod, Complex.ofReal_mul, Complex.ofReal_ofNat, Int.cast_one, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem jmFourierOne_norm (φ : 𝕋) : ‖fourier 1 φ‖ = 1 := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [jmPhaseCharacter, Complex.norm_exp]
  simp [Complex.mul_re]

private theorem jm_cocycle_scalar_norm (A B : JacobiCocycle) (c : 𝕋 → ℂ)
    (h : ∀ φ, B φ = c φ • A φ) (ω : 𝕋) (u : ℝ)
    (hc : ∀ φ, ‖c φ‖ = u) (n : ℕ) (φ : 𝕋) :
    ‖jacobiCocycleProduct B ω n φ‖ = u^n * ‖jacobiCocycleProduct A ω n φ‖ := by
  have he : jacobiCocycleProduct B ω n φ =
      (∏ j ∈ Finset.range n, c (φ+j • ω)) • jacobiCocycleProduct A ω n φ := by
    induction n with
    | zero => simp [jacobiCocycleProduct]
    | succ n ih =>
      rw [jacobiCocycleProduct, jacobiCocycleProduct, ih, h, Finset.prod_range_succ,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  rw [he, norm_smul, norm_prod]
  simp [hc]

private theorem jm_logMean_add_scalar (A B : JacobiCocycle) (c : 𝕋 → ℂ)
    (h : ∀ φ, B φ = c φ • A φ) (ω : 𝕋) {u : ℝ} (hu : 0 < u)
    (hc : ∀ φ, ‖c φ‖ = u) (n : ℕ)
    (hn : ∀ᵐ φ ∂μ₀, jacobiCocycleProduct A ω n φ ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖jacobiCocycleProduct A ω n φ‖) μ₀) :
    jacobiCocycleLogMean B ω n =
      (n : ℝ)*Real.log u + jacobiCocycleLogMean A ω n := by
  unfold jacobiCocycleLogMean
  have he : (fun φ => Real.log ‖jacobiCocycleProduct B ω n φ‖) =ᵐ[μ₀]
      fun φ => (n : ℝ)*Real.log u + Real.log ‖jacobiCocycleProduct A ω n φ‖ := by
    filter_upwards [hn] with φ hφ
    rw [jm_cocycle_scalar_norm A B c h ω u hc, Real.log_mul (pow_ne_zero n hu.ne')
      (norm_ne_zero_iff.mpr hφ), Real.log_pow]
  rw [integral_congr_ae he, integral_add (integrable_const _) hi]
  simp

private def jmReducedSample (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E q : ℂ) : JacobiCocycle :=
  analyticShiftCircleTransfer (jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E q) 0 jmZeroShift
    (fun z _ => jmReducedRadians_per ℓ₁ ℓ₂ ℓ₃ β E q z)

private def jmRawSample (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) : JacobiCocycle :=
  analyticShiftCircleTransfer (jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y) 0 jmZeroShift
    (fun z _ => jmRawRadians_per ℓ₁ ℓ₂ ℓ₃ β E y z)

private theorem jmSample_demod (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) (φ : 𝕋) :
    jmReducedSample ℓ₁ ℓ₂ ℓ₃ β E (jmDamping y : ℂ) φ =
      (fourier 1 φ*(jmDamping y : ℂ)) • jmRawSample ℓ₁ ℓ₂ ℓ₃ β E y φ := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
  simp only [jmReducedSample, jmRawSample, analyticShiftCircleTransfer_repr,
    Complex.ofReal_zero, zero_mul, add_zero]
  rw [jmRadians_demod_raw, jmPhaseCharacter]

private theorem jmReducedL_zero (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (h : ℓ₁*ℓ₃ ≠ 0) :
    jmReducedL ℓ₁ ℓ₂ ℓ₃ β E 0 =
      Real.log ‖((1+jmDiscriminantRoot ℓ₁ ℓ₃)/2 : ℂ)‖ := by
  let M := jmLeadingPlus ℓ₁ ℓ₃ β
  let A := jmReducedSample ℓ₁ ℓ₂ ℓ₃ β E 0
  let ω : 𝕋 := (PhasePeriod*β : ℝ)
  have ht : Tendsto (fun n : ℕ => jacobiCocycleLogMean A ω n/(n : ℝ))
      atTop (𝓝 (jmReducedL ℓ₁ ℓ₂ ℓ₃ β E 0)) :=
    analyticShiftLyapunov_tendsto
      ((jmReducedRadians_entire ℓ₁ ℓ₂ ℓ₃ β E 0).mono (subset_univ _))
      ⟨0, jmStrip_zero, by rw [jmReducedRadians_zero]; exact jmLeadingPlus_det_ne β h⟩
      (PhasePeriod*β) jmZeroShift (fun z _ => jmReducedRadians_per ℓ₁ ℓ₂ ℓ₃ β E 0 z)
  have hA (φ : 𝕋) : A φ = M := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [show A (r : 𝕋) = jmReducedSample ℓ₁ ℓ₂ ℓ₃ β E 0 (r : 𝕋) from rfl,
      jmReducedSample, analyticShiftCircleTransfer_repr, jmReducedRadians_zero]
  have hP (n : ℕ) (φ : 𝕋) : jacobiCocycleProduct A ω n φ = M^n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [jacobiCocycleProduct, hA, ih, pow_succ']
  simp only [jacobiCocycleLogMean, hP, integral_const, probReal_univ, one_smul] at ht
  exact (tendsto_nhds_unique ht (log_matrix_powers_tendsto M (jmLeadingPlus_det_ne β h))).trans
    (congrArg Real.log (jmLeadingPlus_spectralRadius ℓ₁ ℓ₃ β))

private theorem jmReducedL_eq_raw_sub (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ)
    (h : (jmReducedRadians ℓ₁ ℓ₂ ℓ₃ β E (jmDamping y : ℂ) 0).det ≠ 0) :
    jmReducedL ℓ₁ ℓ₂ ℓ₃ β E (jmDamping y : ℂ) =
      jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E y - 2*Real.pi*y := by
  let X := jmRawSample ℓ₁ ℓ₂ ℓ₃ β E y
  let Y := jmReducedSample ℓ₁ ℓ₂ ℓ₃ β E (jmDamping y : ℂ)
  let ω : 𝕋 := (PhasePeriod*β : ℝ)
  let c : 𝕋 → ℂ := fun φ => fourier 1 φ*(jmDamping y : ℂ)
  have hc (φ : 𝕋) : ‖c φ‖ = jmDamping y := by
    change ‖fourier 1 φ*(jmDamping y : ℂ)‖ = _
    rw [Complex.norm_mul, jmFourierOne_norm, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (jmDamping_pos y)]
  have hS (φ : 𝕋) : Y φ = c φ • X φ := jmSample_demod ℓ₁ ℓ₂ ℓ₃ β E y φ
  have hXa : AnalyticOnNhd ℂ (jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y) (analyticDetStrip (-1) 1) :=
    (jmRawRadians_entire ℓ₁ ℓ₂ ℓ₃ β E y).mono (subset_univ _)
  have hXd : ∃ z ∈ analyticDetStrip (-1) 1, (jmRawRadians ℓ₁ ℓ₂ ℓ₃ β E y z).det ≠ 0 :=
    ⟨0, jmStrip_zero, jmRawRadians_det_of_reduced ℓ₁ ℓ₂ ℓ₃ β E y h⟩
  obtain ⟨hXo,hXi⟩ := analyticShiftCircleTransfer_log_det_hypotheses hXa hXd jmZeroShift
    (fun z _ => jmRawRadians_per ℓ₁ ℓ₂ ℓ₃ β E y z)
  have hXc : Continuous X := analyticShiftCircleTransfer_continuous hXa jmZeroShift
    (fun z _ => jmRawRadians_per ℓ₁ ℓ₂ ℓ₃ β E y z)
  have hXt : Tendsto (fun n : ℕ => jacobiCocycleLogMean X ω n/(n : ℝ)) atTop
      (𝓝 (jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E y)) :=
    analyticShiftLyapunov_tendsto hXa hXd (PhasePeriod*β) jmZeroShift
      (fun z _ => jmRawRadians_per ℓ₁ ℓ₂ ℓ₃ β E y z)
  have hYt : Tendsto (fun n : ℕ => jacobiCocycleLogMean Y ω n/(n : ℝ)) atTop
      (𝓝 (jmReducedL ℓ₁ ℓ₂ ℓ₃ β E (jmDamping y : ℂ))) :=
    analyticShiftLyapunov_tendsto
      ((jmReducedRadians_entire ℓ₁ ℓ₂ ℓ₃ β E _).mono (subset_univ _))
      ⟨0, jmStrip_zero, h⟩ (PhasePeriod*β) jmZeroShift
      (fun z _ => jmReducedRadians_per ℓ₁ ℓ₂ ℓ₃ β E _ z)
  have hh := (hXt.const_add (Real.log (jmDamping y))).congr' (f₂ := fun n : ℕ =>
    jacobiCocycleLogMean Y ω n/(n : ℝ)) ?_
  · rw [tendsto_nhds_unique hYt hh, jmDamping, Real.log_exp]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hp : ∀ᵐ φ ∂μ₀, jacobiCocycleProduct X ω n φ ≠ 0 := by
      filter_upwards [jacobiCocycleProduct_det_ae_ne_zero X ω hXo n] with φ hp
      exact fun hz => hp (by simp [hz])
    rw [jm_logMean_add_scalar X Y c hS ω (jmDamping_pos y) hc n hp
      (jacobiCocycleProduct_log_norm_integrable X ω hXc hXo hXi n),
      add_div, mul_div_cancel_left₀ _ hn']

/-- Large-phase asymptote of the undivided Jitomirskaya–Marx transfer. The hypothesis
keeps the limiting constant matrix in the nonsingular domain of the fixed-strip
continuity theorem. -/
theorem jmShiftLyapunov_sub_tendsto (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hβ : Irrational β) (h : ℓ₁*ℓ₃ ≠ 0) :
    Tendsto (fun y : ℝ => jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E y - 2*Real.pi*y)
      atTop (𝓝 (Real.log ‖((1+jmDiscriminantRoot ℓ₁ ℓ₃)/2 : ℂ)‖)) := by
  have hd : Tendsto (fun y : ℝ => (jmDamping y : ℂ)) atTop (𝓝 0) := by
    have hc : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt
    have hcomp := hc.comp jmDamping_tendsto_zero
    rw [Complex.ofReal_zero] at hcomp
    exact hcomp.congr (fun _ => rfl)
  have ht := (jmReducedL_continuousAt_zero ℓ₁ ℓ₂ ℓ₃ β E hβ h).tendsto.comp hd
  rw [jmReducedL_zero ℓ₁ ℓ₂ ℓ₃ β E h] at ht
  apply ht.congr'
  filter_upwards [hd.eventually (jmReducedRadians_det_eventually ℓ₁ ℓ₂ ℓ₃ β E h)] with y hy
  exact jmReducedL_eq_raw_sub ℓ₁ ℓ₂ ℓ₃ β E y hy

/-- Pulling back a Haar-sampled orbit by phase negation reverses its frequency.
The transfer simultaneously exchanges the diagonal coefficients. -/
theorem jmShiftLyapunov_reverse (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) :
    jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E (-y) =
      jmShiftLyapunov ℓ₃ ℓ₂ ℓ₁ (-β) E y := by
  let A := jmRawSample ℓ₁ ℓ₂ ℓ₃ β E (-y)
  let B := jmRawSample ℓ₃ ℓ₂ ℓ₁ (-β) E y
  let ω : 𝕋 := (PhasePeriod*β : ℝ)
  have hω : ((PhasePeriod*(-β) : ℝ) : 𝕋) = -ω := by
    rw [mul_neg]
    rfl
  have hA (φ : 𝕋) : A φ = B (-φ) := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    change jmRawSample ℓ₁ ℓ₂ ℓ₃ β E (-y) (t : 𝕋) =
      jmRawSample ℓ₃ ℓ₂ ℓ₁ (-β) E y ((-t : ℝ) : 𝕋)
    simp only [jmRawSample, analyticShiftCircleTransfer_repr, Complex.ofReal_zero, zero_mul,
      add_zero, jmRawRadians, Complex.ofReal_neg, neg_div]
    rw [jmTransfer_reverse ℓ₁]
    congr 1
    ring
  have hP (n : ℕ) (φ : 𝕋) :
      jacobiCocycleProduct A ω n φ = jacobiCocycleProduct B (-ω) n (-φ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [jacobiCocycleProduct, jacobiCocycleProduct, hA, ih, neg_add, smul_neg]
  have hM (n : ℕ) : jacobiCocycleLogMean A ω n = jacobiCocycleLogMean B (-ω) n := by
    unfold jacobiCocycleLogMean
    simp_rw [hP]
    exact integral_neg_eq_self (fun φ => Real.log ‖jacobiCocycleProduct B (-ω) n φ‖) μ₀
  simp only [jmShiftLyapunov, analyticShiftLyapunov, dite_eq_left jmZeroShift]
  change limUnder atTop (fun n : ℕ => jacobiCocycleLogMean A ω n/(n:ℝ)) =
    limUnder atTop (fun n : ℕ => jacobiCocycleLogMean B ((PhasePeriod*(-β) : ℝ) : 𝕋) n/(n:ℝ))
  simp only [hω, hM]

/-- Corresponding asymptote for the negative imaginary end, with `y`
the positive magnitude of the shift. -/
theorem jmShiftLyapunov_neg_sub_tendsto (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hβ : Irrational β) (h : ℓ₁*ℓ₃ ≠ 0) :
    Tendsto (fun y : ℝ => jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E (-y) - 2*Real.pi*y)
      atTop (𝓝 (Real.log ‖((1+jmDiscriminantRoot ℓ₁ ℓ₃)/2 : ℂ)‖)) := by
  have hs : jmDiscriminantRoot ℓ₃ ℓ₁ = jmDiscriminantRoot ℓ₁ ℓ₃ := by
    unfold jmDiscriminantRoot
    rw [show 4*ℓ₃*ℓ₁ = 4*ℓ₁*ℓ₃ by ring]
  have hu : ℓ₃*ℓ₁ ≠ 0 := by rwa [mul_comm]
  have hl := jmShiftLyapunov_sub_tendsto ℓ₃ ℓ₂ ℓ₁ (-β) E hβ.neg hu
  rw [hs] at hl
  apply hl.congr
  intro y
  rw [jmShiftLyapunov_reverse]

end ExtendedHarper
