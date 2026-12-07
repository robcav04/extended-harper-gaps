import ExtendedHarper.RationalPrintedRealLog

/-! Two Jensen steps in the real-axis double logarithmic mean. The
off-real lower bound is needed only upstream to justify integrability when
passing to that real mean. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Polynomial
open scoped Matrix
set_option maxHeartbeats 800000

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- The polynomial obtained by reversing the east wrap and clearing both
Laurent denominators. The outer variable is the east wrap. -/
def rationalChambersShiftedPolynomial (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (z : ℂ) : Polynomial (Polynomial ℂ) :=
  let Q (u : ℤ) := windingQuadratic
    (windingCoefficient p q hq t z u (-(q : ℤ)))
    (windingCoefficient p q hq t z u 0)
    (windingCoefficient p q hq t z u (q : ℤ))
  monomial 0 (Q (q : ℤ)) + monomial 1 (Q 0) + monomial 2 (Q (-(q : ℤ)))

theorem rationalChambersShiftedPolynomial_constant (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (z : ℂ) :
    ((rationalChambersShiftedPolynomial p q hq t z).coeff 0).coeff 0 =
      windingCoefficient p q hq t z (q : ℤ) (-(q : ℤ)) := by
  simp [rationalChambersShiftedPolynomial, coeff_monomial, windingQuadratic_coeff_zero]

private theorem rationalChambersShiftedPolynomial_specialize (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (z : ℂ) (φ : AddCircle PhasePeriod) :
    (rationalChambersShiftedPolynomial p q hq t z).map (evalRingHom (fourier (q : ℤ) φ)) =
      windingQuadratic
        (fourier (q : ℤ) φ * torusWindingSlice p q hq t z (q : ℤ) φ)
        (fourier (q : ℤ) φ * torusWindingSlice p q hq t z 0 φ)
        (fourier (q : ℤ) φ * torusWindingSlice p q hq t z (-(q : ℤ)) φ) := by
  have hw : fourier (q : ℤ) φ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [show ‖fourier (q : ℤ) φ‖ = 1 from Circle.norm_coe _]; exact one_ne_zero)
  have he (a b c : ℂ) :
      (windingQuadratic a b c).eval (fourier (q : ℤ) φ) =
        fourier (q : ℤ) φ * windingLaurent a b c (fourier (q : ℤ) φ) := by
    simp only [windingQuadratic,windingLaurent,eval_add,eval_monomial,pow_zero,pow_one,mul_one]
    field_simp
  have he' (a b c : ℂ) :
      evalRingHom (fourier (q : ℤ) φ) (windingQuadratic a b c) =
        fourier (q : ℤ) φ * windingLaurent a b c (fourier (q : ℤ) φ) :=
    he a b c
  simp only [rationalChambersShiftedPolynomial, Polynomial.map_add, map_monomial,
    he', torusWindingSlice]
  rfl

theorem rationalChambersShiftedPolynomial_eval_wraps (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (t : Hoppings) (z : ℂ) (ψ φ : AddCircle PhasePeriod) :
    ((rationalChambersShiftedPolynomial p q hq t z).map
      (evalRingHom (fourier (q : ℤ) φ))).eval (fourier 1 ψ) =
      fourier 1 ψ * fourier (q : ℤ) φ *
        ((z : ℂ) • 1-boundaryTorusBlock p q hq t (-ψ) φ).det := by
  have hx : fourier 1 ψ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [show ‖fourier 1 ψ‖ = 1 from Circle.norm_coe _]; exact one_ne_zero)
  have hinv : fourier 1 (-ψ) = (fourier 1 ψ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [fourier_apply, fourier_apply, one_zsmul, one_zsmul,
      ← Circle.coe_mul, ← AddCircle.toCircle_add]
    simp
  rw [rationalChambersShiftedPolynomial_specialize, boundaryTorus_det_windingLaurent p q hq hpq, hinv]
  simp only [windingQuadratic,windingLaurent,eval_add,eval_monomial,pow_zero,pow_one,mul_one,inv_inv]
  field_simp
  ring

/-- Reversing the first wrap and multiplying by the two unit-modulus wraps
leaves the iterated logarithmic mean unchanged. -/
theorem rationalChambersShiftedPolynomial_log_slice (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (t : Hoppings) (z : ℂ) (φ : AddCircle PhasePeriod) :
    (((rationalChambersShiftedPolynomial p q hq t z).map
      (evalRingHom (fourier (q : ℤ) φ))).logMahlerMeasure) =
      ∫ ψ, Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t ψ φ).det‖ ∂μ₀ := by
  rw [Polynomial.logMahlerMeasure_def, ← fourier_one_integral_circleAverage]
  have he (ψ : AddCircle PhasePeriod) :
      ‖((rationalChambersShiftedPolynomial p q hq t z).map
        (evalRingHom (fourier (q : ℤ) φ))).eval (fourier 1 ψ)‖ =
        ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t (-ψ) φ).det‖ := by
    rw [rationalChambersShiftedPolynomial_eval_wraps p q hq hpq, norm_mul, norm_mul,
      show ‖fourier 1 ψ‖ = 1 from Circle.norm_coe _,
      show ‖fourier (q : ℤ) φ‖ = 1 from Circle.norm_coe _, one_mul, one_mul]
  simp_rw [he]
  exact integral_neg_eq_self (fun ψ : AddCircle PhasePeriod => Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t ψ φ).det‖) μ₀

/-- Applying Jensen twice to the shifted Chambers polynomial selects
its southeast constant coefficient and yields the floor. -/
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
    let P := (rationalChambersShiftedPolynomial p q hq t z).map
      (evalRingHom (fourier (q : ℤ) φ))
    have hP : P.coeff 0 = fourier (q : ℤ) φ * G φ := by
      rw [show P = _ from rationalChambersShiftedPolynomial_specialize p q hq t z φ,
        windingQuadratic_coeff_zero]
    have hPn : ‖P.coeff 0‖ = ‖G φ‖ := by
      rw [hP, norm_mul, show ‖fourier (q : ℤ) φ‖ = 1 from Circle.norm_coe _,one_mul]
    rw [← hPn, ← rationalChambersShiftedPolynomial_log_slice p q hq hpq]
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    apply Real.log_le_log (by rw [hPn]; exact norm_pos_iff.mpr hφ)
    simpa only [Nat.choose_zero_right,Nat.cast_one,one_mul] using
      Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 P
  have hbound := integral_mono_ae hGi hi hinner
  have he : (∫ φ, Real.log ‖G φ‖ ∂μ₀) =
      Real.circleAverage (fun w => Real.log ‖windingLaurent a b c w‖) 0 1 :=
    fourier_nat_integral_circleAverage q hq _ (windingLaurent_log_measurable a b c)
  rw [he] at hbound
  let Q := (rationalChambersShiftedPolynomial p q hq t z).coeff 0
  have hQ : Q = windingQuadratic a b c := by
    simp [Q,rationalChambersShiftedPolynomial,coeff_monomial,a,b,c]
  have hQa : Q.coeff 0 = a := rationalChambersShiftedPolynomial_constant p q hq t z
  rw [windingLaurent_circleAverage, ← hQ] at hbound
  have hlo : Real.log ‖a‖ ≤ ∫ φ, ∫ ψ, F (ψ,φ) ∂μ₀ ∂μ₀ := by
    refine le_trans ?_ hbound
    rw [← hQa, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_le_log (by rw [hQa]; exact norm_pos_iff.mpr ha') (by
      simpa only [Nat.choose_zero_right,Nat.cast_one,one_mul] using
        Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 Q)
  change Real.log ‖a‖ ≤ ∫ φ, ∫ ψ, F (ψ,φ) ∂μ₀ ∂μ₀ at hlo
  rw [← integral_prod_symm F hFi,ha,Real.log_pow] at hlo
  rw [hreal,EReal.coe_le_coe_iff]
  change Real.log C ≤ (q : ℝ)⁻¹ * ∫ k, F k ∂blochHaar
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (by positivity : 0 < (q : ℝ))).mpr (by simpa [mul_comm] using hlo)

end ExtendedHarper
