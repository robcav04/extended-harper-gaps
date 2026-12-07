import ExtendedHarper.ParityReduction
import ExtendedHarper.AxialSignReduction
import ExtendedHarper.JMRegions
import ExtendedHarper.ScalarThoulessIntegral
import ExtendedHarper.JMPhysicalAcceleration
import ExtendedHarper.JMDenseExtension

/-! Theorem 4.1, Step 3, case ii: when both axial hops vanish, each parity sublattice is
a square lattice of flux `2α` with a constant bond, in the closed region II. The
zero-exponent theorem is applied there and transferred by the scalar Thouless formula
and the parity-plane identifications. -/
noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
local notation "T" => PhasePeriod

theorem jmParitySquare_potential {a β E : ℝ} (ha : 0 < a) :
    siteLogPotential (siteEnergyMeasure (hamiltonian β (paritySquareHops a 1))
      (hamiltonian_selfAdjoint β _)) E =
      (jmShiftLyapunov 0 a 0 β (E : ℂ) 0 : EReal) := by
  let t := paritySquareHops a 1
  let b := fun _ : AddCircle T => (a : ℂ)
  let V := fun φ : AddCircle T => eastwardSiteEnergy β t φ 0
  let ω := longitudinalRotation β 1
  let ν := siteEnergyMeasure (hamiltonian β t) (hamiltonian_selfAdjoint β t)
  let μ := @AddCircle.haarAddCircle T phasePeriod_pos
  have hb' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hc : Continuous b := continuous_const
  have hv : Continuous V := eastwardSite_continuous_phase β t 0
  have hb : ∀ᵐ φ ∂μ, b φ ≠ 0 := Eventually.of_forall (fun _ => hb')
  have hi : Integrable (fun φ => Real.log ‖b φ‖) μ := by simpa only [b] using (integrable_const (μ := μ) (Real.log ‖(a : ℂ)‖))
  have hlog : (∫ φ, Real.log ‖b φ‖ ∂μ) = Real.log a := by
    simp only [b,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,integral_const,
      probReal_univ,one_smul]
  have heq (n : ℕ) : siteLogPotentialOffReal ν (verticalEnergy E n) =
      dividedScalarLyapunov b V ω (verticalEnergy E n) + Real.log a := by
    let z := verticalEnergy E n
    have hz := verticalEnergy_im_ne_zero E n
    have hw := complexDirichletAverage_tendsto_physical β t b V
      (by intro φ; simp [b,t,eastwardBond,paritySquareHops]) (fun _ => rfl)
      (offRealKernel z) (offRealKernel_continuous hz)
    have hl := scalarThouless_offReal_limit b V ω hc hv hb hi hz ha.le
      (by intro φ; simp [b,abs_of_pos ha])
      (cocycle_log_norm_integrable_offReal_succ_succ b V hc hv ω hb hi hz ha.le (by intro φ; simp [b,abs_of_pos ha]))
      (fun k => dirichlet_log_entry_integrable_offReal b V hc hv ω z hz k hb hi) ν hw
    have hg := dividedScalarLyapunov_growth b V ω z hc hv hb hi
    have he := tendsto_nhds_unique hl hg
    rw [hlog] at he
    change siteLogPotentialOffReal ν z - Real.log a = dividedScalarLyapunov b V ω z at he
    linarith
  have hTh : siteLogPotential ν E = ((dividedScalarLyapunov b V ω (E : ℂ) +
      Real.log a : ℝ) : EReal) := by
    have hL := (dividedScalarLyapunov_vertical_tendsto b V ω E hc hv hb hi).add_const
      (Real.log a)
    have hE := continuous_coe_real_ereal.continuousAt.tendsto.comp hL
    have hU := siteLogPotential_vertical_tendsto (E := E) ν (fluxSite_support t β)
    exact tendsto_nhds_unique hU (hE.congr (fun n => by simp only [Function.comp_apply, heq n]))
  have hLyap : jmShiftLyapunov 0 a 0 β (E : ℂ) 0 =
      unscaledScalarLyapunov b V ω (E : ℂ) := by
    unfold jmShiftLyapunov analyticShiftLyapunov
    have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
    rw [dite_eq_left hzero]
    have hω : ((T*β : ℝ) : AddCircle T) = ω := by
      simp [ω, longitudinalRotation, PhasePeriod]
    rw [hω]
    rw [← (unscaledScalarLyapunov_growth b V ω _ hc hv hb hi).limUnder_eq]
    congr 1
    funext n
    congr 1
    apply congrArg (fun A => jacobiCocycleLogMean A ω n)
    funext φ
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [analyticShiftCircleTransfer_repr]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    change jmTransfer 0 a 0 β (E : ℂ) ((u : ℂ)/(T : ℂ) + ((0 : ℝ) : ℂ)*Complex.I) = _
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    change jmPairedNumerator 0 a 0 β (E : ℂ) (u : ℂ) = _
    have hsite : V (u : AddCircle T) = 2*Real.cos u := by
      change eastwardSiteEnergy β t _ 0 = _
      rw [eastwardSiteEnergy_at_angle]
      simp [t, paritySquareHops]
    rw [jmPairedNumerator_explicit, unscaledScalarCocycle, hsite]
    simp [b, jmPairedBond_formula]
  rw [hTh, hLyap, dividedScalarLyapunov, hlog, sub_add_cancel]

theorem jmParity_measure_normalize {α C D x y s : ℝ}
    (hC : 0 < C) (hx : s*x = 0) (hy : s*y = 0) (hF : s^2*D ≠ 0) :
    let ν := siteEnergyMeasure (hamiltonian α (restoringHops C D x y s))
      (hamiltonian_selfAdjoint α _)
    siteEnergyMeasure (hamiltonian (2*α) (paritySquareHops (C/|s^2*D|) 1))
      (hamiltonian_selfAdjoint (2*α) _) =
      Measure.map (fun u : ℝ => u/(s^2*D)) ν := by
  dsimp only
  rw [parity_restoring_siteEnergyMeasure α C D x y s hx hy]
  let F := s^2*D
  let t := paritySquareHops C F
  have ht : axialUnitHops t = paritySquareHops (C/|F|) 1 := by
    simp [t, axialUnitHops, paritySquareHops, abs_of_pos hC, show F ≠ 0 from hF]
  have he := axialUnitHops_siteEnergyMeasure (2*α) t
  rw [ht] at he
  rw [he]
  congr 1
  funext u
  simp only [t,paritySquareHops,axialEnergySign,axialSign,
    ite_eq_left hC.le, one_mul]
  by_cases h : 0 ≤ F
  · simp [h, abs_of_nonneg h, F]
  · rw [ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
    ring

theorem jmParity_spectral_normalize {α C D x y s E : ℝ}
    (hC : 0 < C) (hx : s*x = 0) (hy : s*y = 0) (hF : s^2*D ≠ 0)
    (hE : E ∈ realSpectrum (hamiltonian α (restoringHops C D x y s))) :
    E/(s^2*D) ∈ realSpectrum
      (hamiltonian (2*α) (paritySquareHops (C/|s^2*D|) 1)) := by
  let t := restoringHops C D x y s
  let F := s^2*D
  let u := paritySquareHops (C/|F|) 1
  let A := hamiltonian (2*α) u
  let ν := siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)
  let ξ := siteEnergyMeasure A (hamiltonian_selfAdjoint (2*α) u)
  have hm : ξ = Measure.map (fun z : ℝ => z/F) ν := jmParity_measure_normalize hC hx hy hF
  let p := fun z : ℝ => z/F
  let U := (realSpectrum A)ᶜ
  by_contra! hnot
  have hU : IsOpen U := ((spectrum.isClosed _).preimage Complex.continuous_ofReal).isOpen_compl
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hU.preimage (by fun_prop : Continuous p)) E hnot
  have hpos := siteEnergyMeasure_Ioo_pos α t E (E-r) (E+r) (by linarith) (by linarith) hE
  have hsub : Ioo (E-r) (E+r) ⊆ p ⁻¹' U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hzero : ξ U = 0 := by
    change siteEnergyMeasure A _ U = 0
    rw [siteEnergyMeasure, Measure.map_apply continuous_subtype_val.measurable hU.measurableSet]
    have he : Subtype.val ⁻¹' U = (∅ : Set (spectrum ℝ A)) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      apply hz
      rw [realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint (2*α) u)]
      exact z.property
    rw [he,measure_empty]
  rw [hm, Measure.map_apply (by fun_prop : Measurable p) hU.measurableSet] at hzero
  exact (not_lt_of_ge ((measure_mono hsub).trans_eq hzero)) hpos

/-- Theorem 4.1, Step 3, case ii: the zero exponent on the spectrum for the parity
square with a constant bond, with the signed diagonal, the energy rescaling and the
change of density of states made explicit. -/
theorem jmParity_real_floor {α C D x y s E : ℝ}
    (hα : Irrational α) (hC : 0 < C) (hD : |D| ≤ C) (hx : s*x = 0)
    (hy : s*y = 0) (hxs : |x| ≤ C+D) (hs : s ∈ Icc 0 1) (hF : s^2*D ≠ 0)
    (hJM : let a := C/|s^2*D|
      Irrational (2*α) → (parityCouplings C D s).regionII →
      jmShiftLyapunov 0 a 0 (2*α) ((E/(s^2*D) : ℝ) : ℂ) 0 = Real.log a) :
    let t := restoringHops C D x y s
    siteLogPotential (siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) E =
      (Real.log C : EReal) := by
  dsimp only
  let F := s^2*D
  let a := C/|F|
  let e := E/F
  let t := restoringHops C D x y s
  let ν := siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)
  let u := paritySquareHops a 1
  let ξ := siteEnergyMeasure (hamiltonian (2*α) u) (hamiltonian_selfAdjoint (2*α) u)
  have ha : 0 < a := div_pos hC (abs_pos.mpr hF)
  have hj := hJM (parity_irrational hα) (parityCouplings_regionII hD hs hF)
  have hp : siteLogPotential ξ e = (Real.log a : EReal) := by
    exact (jmParitySquare_potential ha).trans (congrArg ((↑) : ℝ → EReal) hj)
  have hb (n : ℕ) : Real.log a ≤ siteLogPotentialOffReal ξ (verticalEnergy e n) :=
    EReal.coe_le_coe_iff.mp (hp ▸ iInf_le
      (fun n => (siteLogPotentialOffReal ξ (verticalEnergy e n) : EReal)) n)
  obtain ⟨-, hix, hpx⟩ := realLogIntegral_of_verticalLower ξ (fluxSite_support u (2*α)) hb
  obtain ⟨hatom, hin, hpn⟩ := southeastThouless_real_integral α C D x y s E hC hD hxs hs
  have hxn : Real.log a = ∫ z, Real.log |e-z| ∂ξ :=
    EReal.coe_injective (hp.symm.trans hpx)
  have hμ : ξ = Measure.map (fun z : ℝ => z/F) ν :=
    jmParity_measure_normalize hC hx hy hF
  have hmap : (∫ z, Real.log |e-z| ∂ξ) = ∫ z, Real.log |E-z| - Real.log |F| ∂ν := by
    have hme : Measurable (fun z : ℝ => Real.log |e-z|) :=
      Real.measurable_log.comp (continuous_abs.measurable.comp
        (show Measurable (fun z : ℝ => e-z) by fun_prop))
    rw [hμ, integral_map (by fun_prop : AEMeasurable (fun z : ℝ => z/F) ν)
      hme.aestronglyMeasurable]
    apply integral_congr_ae
    have hne : ∀ᵐ z ∂ν, z ≠ E := by
      rw [ae_iff]
      simp only [not_ne_iff]
      change ν {E} = 0
      exact hatom
    filter_upwards [hne] with z hz
    change Real.log |E/F-z/F| = _
    rw [← sub_div, abs_div, Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hz)))
      (abs_ne_zero.mpr hF)]
  rw [hmap, integral_sub hin (integrable_const _), integral_const, probReal_univ, one_smul,
    Real.log_div hC.ne' (abs_ne_zero.mpr hF)] at hxn
  have hE : (∫ z, Real.log |E-z| ∂ν) = Real.log C := by linarith
  have hlo := physicalPotential_logC_le α C D x y s E hC hD hxs hs
  have hlow (n : ℕ) : Real.log C ≤ siteLogPotentialOffReal ν (verticalEnergy E n) :=
    EReal.coe_le_coe_iff.mp (hlo.trans (iInf_le
      (fun n => (siteLogPotentialOffReal ν (verticalEnergy E n) : EReal)) n))
  obtain ⟨-, -, hu⟩ := realLogIntegral_of_verticalLower ν (fluxSite_support t α) hlow
  exact hu.trans (congrArg ((↑) : ℝ → EReal) hE)

end ExtendedHarper
