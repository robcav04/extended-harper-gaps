import ExtendedHarper.RationalPrintedRealLog

/-! Two Jensen steps in the actual real-axis double logarithmic mean. The
off-real lower bound is needed only upstream to justify integrability when
passing to that real mean. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter
open scoped Matrix
set_option maxHeartbeats 800000

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- Taking the high east power then the low transverse power in the real
determinant mean selects the southeast circuit and yields the floor. -/
theorem rationalPlane_potential_lower_via_real_Haar (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (E : ℝ) :
    (Real.log C : EReal) ≤ siteLogPotential
      (siteEnergyMeasure (hamiltonian (rationalFlux p q) (restoringHops C D x y s))
      (hamiltonian_selfAdjoint (rationalFlux p q) (restoringHops C D x y s))) E := by
  let z : ℂ := E
  let t := restoringHops C D x y s
  let a := windingCoefficient p q hq t z (q : ℤ) (-(q : ℤ))
  let b := windingCoefficient p q hq t z (q : ℤ) 0
  let c := windingCoefficient p q hq t z (q : ℤ) (q : ℤ)
  let G (φ : AddCircle PhasePeriod) := torusWindingSlice p q hq t z (q : ℤ) φ
  let F (k : BlochTorus) := Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖
  have ha : ‖a‖ = C^q := windingCoefficient_southeast_norm p q hq hC z
  have ha' : a ≠ 0 := by rw [← norm_ne_zero_iff,ha]; exact pow_ne_zero _ hC.ne'
  have hGae : ∀ᵐ φ ∂μ₀, G φ ≠ 0 := windingLaurent_nat_ae_ne_zero q hq a b c ha'
  have hGi : Integrable (fun φ => Real.log ‖G φ‖) μ₀ := windingLaurent_log_nat_integrable q hq a b c
  obtain ⟨hFi,hreal⟩ := rationalPlane_logPotential_real_Haar p q hq hpq hC
    (D := D) (x := x) (y := y) (s := s) E
  have hi : Integrable (fun φ => ∫ ψ, F (ψ,φ) ∂μ₀) μ₀ := hFi.integral_prod_right
  have hinner : ∀ᵐ φ ∂μ₀, Real.log ‖G φ‖ ≤ ∫ ψ, F (ψ,φ) ∂μ₀ := by
    filter_upwards [hGae] with φ hφ
    let lo := torusWindingSlice p q hq t z (-(q : ℤ)) φ
    let mid := torusWindingSlice p q hq t z 0 φ
    have he (ψ : AddCircle PhasePeriod) :
        F (ψ,φ) = Real.log ‖windingLaurent lo mid (G φ) (fourier 1 ψ)‖ := by
      unfold F lo mid G
      rw [boundaryTorus_det_windingLaurent p q hq hpq]
    have hEq : (∫ ψ, F (ψ,φ) ∂μ₀) =
        ∫ ψ, Real.log ‖windingLaurent lo mid (G φ) (fourier 1 ψ)‖ ∂μ₀ :=
      integral_congr_ae (Eventually.of_forall he)
    rw [hEq, fourier_one_integral_circleAverage (fun w => Real.log ‖windingLaurent lo mid (G φ) w‖)]
    exact windingLaurent_jensen_high lo mid (G φ) hφ
  have hbound := integral_mono_ae hGi hi hinner
  have he : (∫ φ, Real.log ‖G φ‖ ∂μ₀) =
      Real.circleAverage (fun w => Real.log ‖windingLaurent a b c w‖) 0 1 :=
    fourier_nat_integral_circleAverage q hq _ (windingLaurent_log_measurable a b c)
  rw [he] at hbound
  have hlo := (windingLaurent_jensen_low a b c ha').trans hbound
  change Real.log ‖a‖ ≤ ∫ φ, ∫ ψ, F (ψ,φ) ∂μ₀ ∂μ₀ at hlo
  rw [← integral_prod_symm F hFi,ha,Real.log_pow] at hlo
  rw [hreal,EReal.coe_le_coe_iff]
  change Real.log C ≤ (q : ℝ)⁻¹ * ∫ k, F k ∂blochHaar
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (by positivity : 0 < (q : ℝ))).mpr (by simpa [mul_comm] using hlo)

#print axioms rationalPlane_potential_lower_via_real_Haar
end ExtendedHarper
