import ExtendedHarper.RationalCircleMeans

/-! Two successive Jensen bounds select the southeast winding of
the actual rational magnetic determinant. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter
open scoped Matrix
set_option maxHeartbeats 800000

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem wholeWindingPowers_sum₃ {A : Type*} [AddCommMonoid A] (q : ℕ) (hq : 0 < q)
    (f : ℤ → A) :
    (∑ i ∈ wholeWindingPowers q, f i) = f (-(q : ℤ))+f 0+f (q : ℤ) := by
  have hq' : (0 : ℤ) < (q : ℤ) := by positivity
  have h₁ : -(q : ℤ) ∉ ({0,(q : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have h₂ : (0 : ℤ) ∉ ({(q : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [wholeWindingPowers,Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_singleton,add_assoc]

theorem phase_winding_sum (q : ℕ) (hq : 0 < q) (r : ℝ) (f : ℤ → ℂ) :
    (∑ i ∈ wholeWindingPowers q, f i * Reflection.phase ((i : ℝ)*r)) =
      windingLaurent (f (-(q : ℤ))) (f 0) (f (q : ℤ)) (Reflection.phase ((q : ℝ)*r)) := by
  rw [wholeWindingPowers_sum₃ q hq]
  simp [windingLaurent,neg_mul,← Reflection.phase_inv,show Reflection.phase 0 = 1 by simp [Reflection.phase]]

def torusWindingSlice (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (z : ℂ)
    (u : ℤ) (φ : AddCircle PhasePeriod) : ℂ :=
  windingLaurent (windingCoefficient p q hq t z u (-(q : ℤ)))
    (windingCoefficient p q hq t z u 0) (windingCoefficient p q hq t z u (q : ℤ)) (fourier (q : ℤ) φ)

theorem boundaryTorus_det_windingLaurent (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (t : Hoppings) (z : ℂ) (ψ φ : AddCircle PhasePeriod) :
    ((z : ℂ) • 1-boundaryTorusBlock p q hq t ψ φ).det =
      windingLaurent (torusWindingSlice p q hq t z (-(q : ℤ)) φ)
        (torusWindingSlice p q hq t z 0 φ) (torusWindingSlice p q hq t z (q : ℤ) φ)
          (fourier 1 ψ) := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective ψ
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
  let θ := s/(q : ℝ)
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs : (q : ℝ)*θ = s := by dsimp [θ]; rw [mul_comm,div_mul_cancel₀ _ hq']
  rw [boundaryTorusBlock_real,boundaryCircleBlock_real,← hs,rationalBoundaryBlock_residual_det,
    rationalCharacteristic_whole_windings p q hq hpq,phase_fourier_real]
  simp only [Int.cast_one,one_mul,torusWindingSlice,phase_fourier_real,Int.cast_natCast]
  have hh (u : ℤ) :
      (∑ v ∈ wholeWindingPowers q,
        windingCoefficient p q hq t z u v * Reflection.phase ((u : ℝ)*θ+(v : ℝ)*r)) =
        (∑ v ∈ wholeWindingPowers q,
          windingCoefficient p q hq t z u v * Reflection.phase ((v : ℝ)*r)) * Reflection.phase ((u : ℝ)*θ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    rw [add_comm,Reflection.phase_add,mul_assoc]
  simp_rw [hh,phase_winding_sum q hq r,phase_winding_sum q hq θ]

theorem rationalPlane_potential_lower_offReal (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (z : ℂ) (hz : z.im ≠ 0) :
    Real.log C ≤ siteLogPotentialOffReal
      (siteEnergyMeasure (hamiltonian (rationalFlux p q) (restoringHops C D x y s))
      (hamiltonian_selfAdjoint (rationalFlux p q) (restoringHops C D x y s))) z := by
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
  have hFc : Continuous F := boundaryTorus_log_continuous p q hq t z hz
  have hFi : Integrable F blochHaar := hFc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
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
  change Real.log ‖a‖ ≤ ∫ φ, ∫ ψ,
    Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t ψ φ).det‖ ∂μ₀ ∂μ₀ at hlo
  rw [← rationalPlane_logPotential_offReal p q hq t z hz,ha,Real.log_pow] at hlo
  exact le_of_mul_le_mul_left hlo (by positivity : 0 < (q : ℝ))

theorem rationalPlane_potential_lower (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (E : ℝ) :
    (Real.log C : EReal) ≤ siteLogPotential
      (siteEnergyMeasure (hamiltonian (rationalFlux p q) (restoringHops C D x y s))
      (hamiltonian_selfAdjoint (rationalFlux p q) (restoringHops C D x y s))) E := by
  apply le_iInf
  intro n
  exact EReal.coe_le_coe_iff.mpr (rationalPlane_potential_lower_offReal p q hq hpq hC
    (verticalEnergy E n) (verticalEnergy_im_ne_zero E n))

#print axioms rationalPlane_potential_lower

end ExtendedHarper
