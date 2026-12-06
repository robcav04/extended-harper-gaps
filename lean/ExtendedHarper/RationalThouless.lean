import ExtendedHarper.PeriodicOrbitThouless

/-! First apply the periodic-orbit Jacobi Thouless formula on each
uncut orbit, then replace the normalized transfer by the actual undivided
transfer. Average the orbit laws to obtain the rational plane identity. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Real
open scoped Matrix Matrix.Norms.L2Operator ENNReal
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem physicalUndivided_period_logRadius (C D x y s α : ℝ) (z : ℂ)
    (φ : AddCircle PhasePeriod) (n : ℕ)
    (hr : ∀ j, 0 < restoringOrbitModulus C D x y s α φ j) :
    Real.log (spectralRadius ℂ (jacobiCocycleProduct (undividedCircleTransfer C D x y s α z)
        (longitudinalRotation α 1) n φ)).toReal =
      (∑ j : Fin n, Real.log (restoringOrbitModulus C D x y s α φ (j.val : ℤ))) +
      Real.log (spectralRadius ℂ (weightedJacobiPeriod (restoringOrbitModulus C D x y s α φ)
        (restoringOrbitSite C D x y s α φ) z n)).toReal := by
  let r := restoringOrbitModulus C D x y s α φ
  let V := restoringOrbitSite C D x y s α φ
  let M := weightedJacobiPeriod r V z n
  let a := ∏ j ∈ Finset.range n, r (j : ℤ)
  have ha : 0 < a := Finset.prod_pos (fun j _ => hr (j : ℤ))
  have hm : M.det = 1 := weightedJacobiPeriod_det r V z (fun j => (hr j).ne') n
  have hρ := matrix_spectralRadius_pos M (by rw [hm]; exact one_ne_zero)
  rw [physicalUndivided_period_product C D x y s α z φ (fun j => (hr j).ne'),
    matrix_spectralRadius_smul, ENNReal.toReal_mul]
  change Real.log ((‖(a : ℂ)‖₊ : ℝ≥0∞).toReal * (spectralRadius ℂ M).toReal) = _
  rw [ENNReal.coe_toReal, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    Real.log_mul ha.ne' hρ.ne']
  congr 1
  unfold a
  rw [Real.log_prod (f := fun j : ℕ => r (j : ℤ)) (fun j _ => (hr (j : ℤ)).ne'), ← Fin.sum_univ_eq_sum_range]

/-- On an uncut rational orbit, the bond-log mean of the Jacobi Thouless
formula is exactly the correction from multiplying every normalized transfer
by its bond modulus. -/
theorem rationalOrbit_Thouless_undivided_ae (p : ℤ) (q : ℕ) (hq : 0 < q)
    {C : ℝ} (hC : 0 < C) (D x y s : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    ∀ᵐ φ ∂μ₀,
      siteLogPotentialOffReal (periodicOrbitEnergyMeasure p q (restoringHops C D x y s) φ) z =
        (q : ℝ)⁻¹ * Real.log (spectralRadius ℂ (jacobiCocycleProduct
          (undividedCircleTransfer C D x y s (rationalFlux p q) z)
          (longitudinalRotation (rationalFlux p q) 1) q φ)).toReal := by
  filter_upwards [restoringOrbit_noncut_ae hC D x y s (rationalFlux p q)] with φ hr
  rw [periodicOrbit_Thouless_offReal p q hq C D x y s φ z hz hr,
    physicalUndivided_period_logRadius _ _ _ _ _ _ _ _ q hr, periodicOrbitNormalizedLyapunov,
    mul_add,add_comm]

theorem rationalPlane_Thouless_offReal (p : ℤ) (q : ℕ) (hq : 0 < q)
    {C : ℝ} (hC : 0 < C) (D x y s : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    siteLogPotentialOffReal
      (siteEnergyMeasure (hamiltonian (rationalFlux p q) (restoringHops C D x y s))
        (hamiltonian_selfAdjoint (rationalFlux p q) (restoringHops C D x y s))) z =
      undividedLyapunov hC D x y s (rationalFlux p q) z := by
  rw [siteLogPotentialOffReal,
    phase_mean_periodicOrbit_integral p q hq _ _ (continuous_log_complex_distance z hz)]
  change (∫ φ, siteLogPotentialOffReal
    (periodicOrbitEnergyMeasure p q (restoringHops C D x y s) φ) z ∂μ₀) = _
  rw [rational_undividedLyapunov_eq_spectralRadius_mean p q hq hC D x y s z, ← integral_const_mul]
  exact integral_congr_ae (rationalOrbit_Thouless_undivided_ae p q hq hC D x y s z hz)

#print axioms physicalUndivided_period_logRadius
#print axioms rationalOrbit_Thouless_undivided_ae
#print axioms rationalPlane_Thouless_offReal
end ExtendedHarper
