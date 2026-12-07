import ExtendedHarper.ParitySquareFloor
import ExtendedHarper.AxialCouplingReduction
import ExtendedHarper.AnalyticJointLyapunovContinuity
import ExtendedHarper.FloorAssembly
import ExtendedHarper.WeakEdgesLocal
import ExtendedHarper.RestoringSymmetries

/-! Pulling the floor back along a rescaling of the energy (Theorem 4.1, Step 3): when
the site spectral probability of a plane Hamiltonian is the image of that of a restoring
path under `E ↦ q E`, spectral energies correspond, and the potential shifts by
`log |q|`. -/
noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
local notation "T" => PhasePeriod

theorem jmAllPaths_spectral_map {β q E : ℝ} {t u : Hoppings}
    (hm : siteEnergyMeasure (hamiltonian β u) (hamiltonian_selfAdjoint β u) =
      Measure.map (fun z : ℝ => q*z)
        (siteEnergyMeasure (hamiltonian β t) (hamiltonian_selfAdjoint β t)))
    (hE : E ∈ realSpectrum (hamiltonian β t)) :
    q*E ∈ realSpectrum (hamiltonian β u) := by
  let A := hamiltonian β u
  let ν := siteEnergyMeasure (hamiltonian β t) (hamiltonian_selfAdjoint β t)
  let ξ := siteEnergyMeasure A (hamiltonian_selfAdjoint β u)
  let p := fun z : ℝ => q*z
  let U := (realSpectrum A)ᶜ
  by_contra! hnot
  have hU : IsOpen U := ((spectrum.isClosed _).preimage Complex.continuous_ofReal).isOpen_compl
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hU.preimage (by fun_prop : Continuous p)) E hnot
  have hpos := siteEnergyMeasure_Ioo_pos β t E (E-r) (E+r) (by linarith) (by linarith) hE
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
      rw [realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint β u)]
      exact z.property
    rw [he,measure_empty]
  change ξ = Measure.map p ν at hm
  rw [hm, Measure.map_apply (by fun_prop : Measurable p) hU.measurableSet] at hzero
  exact (not_lt_of_ge ((measure_mono hsub).trans_eq hzero)) hpos

theorem jmAllPaths_pullback_floor {β C D x y s E q L : ℝ} {u : Hoppings}
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Icc 0 1) (hq : q ≠ 0)
    (hm : siteEnergyMeasure (hamiltonian β u) (hamiltonian_selfAdjoint β u) =
      Measure.map (fun z : ℝ => q*z)
        (siteEnergyMeasure (hamiltonian β (restoringHops C D x y s))
          (hamiltonian_selfAdjoint β _)))
    (hp : siteLogPotential (siteEnergyMeasure (hamiltonian β u) (hamiltonian_selfAdjoint β u))
      (q*E) = (L : EReal)) :
    physicalDividedLyapunov β C D x y s (E : ℂ) = L - Real.log |q| - Real.log C := by
  let t := restoringHops C D x y s
  let e := q*E
  let ν := siteEnergyMeasure (hamiltonian β t) (hamiltonian_selfAdjoint β t)
  let ξ := siteEnergyMeasure (hamiltonian β u) (hamiltonian_selfAdjoint β u)
  have hb (n : ℕ) : L ≤ siteLogPotentialOffReal ξ (verticalEnergy e n) :=
    EReal.coe_le_coe_iff.mp (hp ▸ iInf_le (fun n => (siteLogPotentialOffReal ξ (verticalEnergy e n) : EReal)) n)
  obtain ⟨-, -, hpx⟩ := realLogIntegral_of_verticalLower ξ (fluxSite_support u β) hb
  obtain ⟨hatom, hin, hpn⟩ := southeastThouless_real_integral β C D x y s E hC hD hx hs
  have hxn : L = ∫ z, Real.log |e-z| ∂ξ := EReal.coe_injective (hp.symm.trans hpx)
  have hmap : (∫ z, Real.log |e-z| ∂ξ) = ∫ z, Real.log |q| + Real.log |E-z| ∂ν := by
    have hme : Measurable (fun z : ℝ => Real.log |e-z|) :=
      Real.measurable_log.comp (continuous_abs.measurable.comp
        (show Measurable (fun z : ℝ => e-z) by fun_prop))
    change ξ = Measure.map (fun z : ℝ => q*z) ν at hm
    rw [hm, integral_map (by fun_prop : AEMeasurable (fun z : ℝ => q*z) ν) hme.aestronglyMeasurable]
    apply integral_congr_ae
    have hne : ∀ᵐ z ∂ν, z ≠ E := by
      rw [ae_iff]
      simp only [not_ne_iff]
      change ν {E} = 0
      exact hatom
    filter_upwards [hne] with z hz
    change Real.log |q*E-q*z| = _
    rw [← mul_sub, abs_mul, Real.log_mul (abs_ne_zero.mpr hq)
      (abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hz)))]
  rw [hmap, integral_add (integrable_const _) hin, integral_const, probReal_univ, one_smul, hpn] at hxn
  linarith

end ExtendedHarper
