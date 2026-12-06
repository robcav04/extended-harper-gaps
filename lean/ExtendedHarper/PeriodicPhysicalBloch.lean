import ExtendedHarper.PeriodicBondHolonomy
import ExtendedHarper.RationalBlochMoments
import ExtendedHarper.RationalCircleMeans
import ExtendedHarper.RationalPhysicalTransfer
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The finite boundary-wrap Bloch matrix is the twisted physical Jacobi row. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Real
open scoped Matrix ComplexConjugate
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem fourier_eq_one_zpow (d : ℤ) (ψ : AddCircle PhasePeriod) :
    fourier d ψ = (fourier 1 ψ)^d := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep ψ
  change fourier d (r : AddCircle PhasePeriod) = (fourier 1 (r : AddCircle PhasePeriod))^d
  rw [phase_fourier_real, phase_fourier_real]
  simp only [Int.cast_one,one_mul, Reflection.phase, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [mul_assoc, Complex.exp_int_mul]

theorem boundaryTorusHop_twisted (p : ℤ) (q : ℕ) (hq : 0 < q) (v : Site)
    (ψ φ : AddCircle PhasePeriod) (f : Fin q → ℂ) (j : Fin q) :
    (boundaryTorusHop p q hq v ψ φ *ᵥ f) j =
      eastwardWeight (rationalFlux p q) (j.val : ℤ) v φ *
        twistedSequence q hq (fourier 1 ψ) f ((j.val : ℤ)+v.1) := by
  simp only [Matrix.mulVec,dotProduct,boundaryTorusHop,ite_mul,zero_mul]
  rw [Finset.sum_eq_single_of_mem (blockIndex q hq ((j.val : ℤ)+v.1)) (Finset.mem_univ _)]
  · simp only [ite_true,twistedSequence]
    rw [fourier_eq_one_zpow (longitudinalCell q _)]
    ring
  · intro b _ hb
    simp [Ne.symm hb]

theorem boundaryTorusBlock_eq_complexJacobiTwist (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (ψ φ : AddCircle PhasePeriod) :
    boundaryTorusBlock p q hq t ψ φ =
      complexJacobiTwist q hq (eastwardBond (rationalFlux p q) t φ)
        (eastwardSiteEnergy (rationalFlux p q) t φ) (fourier 1 ψ) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro f
  funext j
  simp only [Matrix.toLin'_apply,boundaryTorusBlock,boundaryTorusPair,Matrix.add_mulVec,
    Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,boundaryTorusHop_twisted,complexJacobiTwist_apply]
  simp only [eastwardWeight_neg,add_zero,eastwardWeight_east,map_one,one_mul,
    eastwardBond,eastwardSiteEnergy,map_add,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Prod.fst_neg,sub_eq_add_neg,neg_zero,add_zero,twistedSequence_cast]
  have hreal (z : ℂ) : z+(starRingEnd ℂ) z = 2*(z.re : ℂ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.add_conj z
  linear_combination ((t.north : ℂ)*f j) * hreal (eastwardWeight (rationalFlux p q) (j.val : ℤ) (0,1) φ)

private theorem fourier_one_surj_unit (g : ℂ) (hg : ‖g‖ = 1) :
    ∃ χ : AddCircle PhasePeriod, fourier 1 χ = g := by
  let u : Circle := ⟨g,by simpa [Submonoid.unitSphere, Metric.mem_sphere, dist_zero_right] using hg⟩
  refine ⟨(Complex.arg (u : ℂ) : AddCircle PhasePeriod),?_⟩
  rw [phase_fourier_real]
  simp only [Int.cast_one,one_mul,Reflection.phase,← Circle.coe_exp,Circle.exp_arg]
  rfl

theorem periodicPhysicalBloch_logdet_circleAverage (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (φ : AddCircle PhasePeriod) (z : ℂ) :
    (∫ ψ : AddCircle PhasePeriod, Real.log ‖(z • 1-boundaryTorusBlock p q hq t ψ φ).det‖ ∂μ₀) =
      circleAverage (fun w => Real.log ‖(z • 1-realJacobiTwist q hq
        (fun j => ‖eastwardBond (rationalFlux p q) t φ j‖)
        (eastwardSiteEnergy (rationalFlux p q) t φ) w).det‖) 0 1 := by
  let β := eastwardBond (rationalFlux p q) t φ
  let V := eastwardSiteEnergy (rationalFlux p q) t φ
  let g := bondGauge β (q : ℤ)
  let F (w : ℂ) := Real.log ‖(z • 1-realJacobiTwist q hq (fun j => ‖β j‖) V w).det‖
  obtain ⟨χ,hχ⟩ := fourier_one_surj_unit g (bondGauge_norm _ _)
  have hdet (ψ : AddCircle PhasePeriod) :
      Real.log ‖(z • 1-boundaryTorusBlock p q hq t ψ φ).det‖ =
        F (fourier 1 (ψ+χ)) := by
    rw [boundaryTorusBlock_eq_complexJacobiTwist,
      complexJacobiTwist_det_eq_real q hq β V (eastwardBond_at_rational_period p q hq t φ)]
    have hmul : fourier 1 (ψ+χ) = g*fourier 1 ψ := by
      rw [fourier_one,AddCircle.toCircle_add,Circle.coe_mul,← fourier_one,← fourier_one,hχ,mul_comm]
    rw [hmul]
  simp_rw [hdet]
  rw [integral_add_right_eq_self (μ := μ₀) (fun ψ => F (fourier 1 ψ)) χ]
  exact fourier_one_integral_circleAverage F

#print axioms boundaryTorusBlock_eq_complexJacobiTwist
#print axioms periodicPhysicalBloch_logdet_circleAverage
end ExtendedHarper
