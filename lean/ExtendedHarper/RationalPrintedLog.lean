import ExtendedHarper.RationalCircleMeans

/-! Express the Haar average using the manuscript's two real angles
and its distributed (rather than boundary) wraps. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory
open scoped Matrix

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem phase_haar_integral_interval (f : AddCircle PhasePeriod → ℝ) :
    ∫ u, f u ∂μ₀ = (2*Real.pi)⁻¹ * ∫ u in 0..2*Real.pi, f (u : AddCircle PhasePeriod) := by
  rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage PhasePeriod 0]
  simp [PhasePeriod,smul_eq_mul]

theorem rationalPlane_logPotential_printed_wraps (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings)
    (z : ℂ) (hz : z.im ≠ 0) :
    (q : ℝ)*siteLogPotentialOffReal
      (siteEnergyMeasure (hamiltonian (rationalFlux p q) t) (hamiltonian_selfAdjoint (rationalFlux p q) t)) z =
      (2*Real.pi)⁻¹ * ∫ φ in 0..2*Real.pi, (2*Real.pi)⁻¹ *
        ∫ θ in 0..2*Real.pi, Real.log ‖rationalCharacteristic p q hq θ φ t z‖ := by
  rw [rationalPlane_logPotential_offReal p q hq t z hz,phase_haar_integral_interval]
  congr 1
  apply intervalIntegral.integral_congr
  intro φ _
  let f (ψ : AddCircle PhasePeriod) :=
    Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t ψ (φ : AddCircle PhasePeriod)).det‖
  have hf : Measurable f := by
    have hc := boundaryTorus_log_continuous p q hq t z hz
    have hpair : Continuous (fun ψ : AddCircle PhasePeriod => (ψ,(φ : AddCircle PhasePeriod))) := by fun_prop
    exact (hc.comp hpair).measurable
  have hm := rational_nsmul_measurePreserving q hq
  have hmap := integral_map (μ := μ₀) hm.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [hm.map_eq] at hmap
  change (∫ ψ, f ψ ∂μ₀) = _
  rw [hmap,phase_haar_integral_interval]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change f (q • (θ : AddCircle PhasePeriod)) = _
  unfold f
  rw [← QuotientAddGroup.mk_nsmul,nsmul_eq_mul,boundaryTorusBlock_real,boundaryCircleBlock_real,
    rationalBoundaryBlock_residual_det]

/-- Real form of the printed double mean, via its decreasing
vertical prescription. -/
theorem rationalPlane_logPotential_printed_vertical (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (E : ℝ) :
    siteLogPotential
      (siteEnergyMeasure (hamiltonian (rationalFlux p q) t) (hamiltonian_selfAdjoint (rationalFlux p q) t)) E =
      let b (n : ℕ) : ℝ := (q : ℝ)⁻¹*((2*Real.pi)⁻¹ *
        ∫ φ in 0..2*Real.pi, (2*Real.pi)⁻¹ *
          ∫ θ in 0..2*Real.pi, Real.log ‖rationalCharacteristic p q hq θ φ t (verticalEnergy E n)‖)
      ⨅ n : ℕ, (b n : EReal) := by
  unfold siteLogPotential
  congr 1
  funext n
  dsimp only
  rw [← rationalPlane_logPotential_printed_wraps p q hq t _
    (verticalEnergy_im_ne_zero E n),← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0),one_mul]

#print axioms rationalPlane_logPotential_printed_wraps
#print axioms rationalPlane_logPotential_printed_vertical

end ExtendedHarper
