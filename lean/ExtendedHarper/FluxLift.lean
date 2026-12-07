import ExtendedHarper.JacobiOperator

/-! Changing the lift of the flux by an integer (Theorem 4.1, Step 3), for the bounded
row, also when a bond vanishes. -/

noncomputable section
namespace ExtendedHarper

private theorem fluxLift_exp (j : ℤ) (z : ℂ) :
    Complex.exp (Complex.I * (z + (j : ℂ) * (2 * (Real.pi : ℂ)))) =
      Complex.exp (Complex.I * z) := by
  have hp : Complex.exp (Complex.I * ((j : ℂ) * (2 * (Real.pi : ℂ)))) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I j using 2
    ring
  rw [mul_add, Complex.exp_add, hp, mul_one]

private theorem fluxLift_negExp (j : ℤ) (z : ℂ) :
    Complex.exp (-Complex.I * (z + (j : ℂ) * (2 * (Real.pi : ℂ)))) =
      Complex.exp (-Complex.I * z) := by
  convert fluxLift_exp (-j) (-z) using 2 <;> push_cast <;> ring

/-- Increasing the flux lift by one agrees with a half-turn of the phase
in the right bond, including both diagonal hoppings. -/
theorem eastwardBond_add_one_flux (α φ : ℝ) (t : Hoppings) (j : ℤ) :
    eastwardBond (α+1) t (φ : AddCircle PhasePeriod) j =
      eastwardBond α t ((φ+Real.pi : ℝ) : AddCircle PhasePeriod) j := by
  rw [eastwardBond_at_angle, eastwardBond_at_angle]
  push_cast
  rw [show (φ : ℂ) + 2*(j : ℂ)*(Real.pi : ℂ)*((α : ℂ)+1) +
      (Real.pi : ℂ)*((α : ℂ)+1) =
        ((φ : ℂ)+(Real.pi : ℂ) + 2*(j : ℂ)*(Real.pi : ℂ)*(α : ℂ) +
          (Real.pi : ℂ)*(α : ℂ)) + (j : ℂ)*(2*(Real.pi : ℂ)) by ring,
    fluxLift_negExp, fluxLift_exp]

theorem eastwardSiteEnergy_add_one_flux (α φ : ℝ) (t : Hoppings) (j : ℤ) :
    eastwardSiteEnergy (α+1) t (φ : AddCircle PhasePeriod) j =
      -eastwardSiteEnergy α t ((φ+Real.pi : ℝ) : AddCircle PhasePeriod) j := by
  rw [eastwardSiteEnergy_at_angle, eastwardSiteEnergy_at_angle,
    show φ+2*(j : ℝ)*Real.pi*(α+1) =
      (φ+2*(j : ℝ)*Real.pi*α)+(j : ℝ)*(2*Real.pi) by ring,
    Real.cos_add_int_mul_two_pi,
    show φ+Real.pi+2*(j : ℝ)*Real.pi*α = (φ+2*(j : ℝ)*Real.pi*α)+Real.pi by ring,
    Real.cos_add_pi]
  ring

/-- The sign `(-1)^j` used together with reflection of the energy. -/
def eastwardFluxLiftSign (j : ℤ) : ℂ := (-1 : ℂ)^j

private theorem eastwardFluxLiftSign_square (j : ℤ) :
    eastwardFluxLiftSign j * eastwardFluxLiftSign j = 1 := by
  unfold eastwardFluxLiftSign
  rw [← mul_zpow]
  norm_num

private theorem eastwardFluxLiftSign_succ (j : ℤ) :
    eastwardFluxLiftSign (j+1) = -eastwardFluxLiftSign j := by
  unfold eastwardFluxLiftSign
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, mul_neg_one]

private theorem eastwardFluxLiftSign_pred (j : ℤ) :
    eastwardFluxLiftSign (j-1) = -eastwardFluxLiftSign j := by
  have h := eastwardFluxLiftSign_succ (j-1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

def eastwardFluxLiftGauge : RowOperator :=
  weightedRowShift 0 eastwardFluxLiftSign 1 zero_le_one (by
    intro j
    simp [eastwardFluxLiftSign, norm_zpow])

@[simp] theorem eastwardFluxLiftGauge_apply (f : Row) (j : ℤ) :
    eastwardFluxLiftGauge f j = eastwardFluxLiftSign j * f j := by
  simp [eastwardFluxLiftGauge]

/-- A change of flux lift by one is the phase half-turn and the gauge
`(-1)^j`, with the row energy reflected. -/
theorem eastwardJacobiOperator_add_one_flux (α φ : ℝ) (t : Hoppings) :
    eastwardJacobiOperator (α+1) t (φ : AddCircle PhasePeriod) =
      -(eastwardFluxLiftGauge *
        eastwardJacobiOperator α t ((φ+Real.pi : ℝ) : AddCircle PhasePeriod) *
        eastwardFluxLiftGauge) := by
  ext f j
  change eastwardJacobiOperator (α+1) t (φ : AddCircle PhasePeriod) f j =
    -(eastwardFluxLiftGauge
      (eastwardJacobiOperator α t ((φ+Real.pi : ℝ) : AddCircle PhasePeriod)
        (eastwardFluxLiftGauge f)) j)
  rw [eastwardJacobiOperator_apply, eastwardFluxLiftGauge_apply, eastwardJacobiOperator_apply]
  simp only [jacobiRowAction, eastwardBond_add_one_flux, eastwardSiteEnergy_add_one_flux,
    eastwardFluxLiftGauge_apply, eastwardFluxLiftSign_succ, eastwardFluxLiftSign_pred,
    Complex.ofReal_neg]
  linear_combination -(
    starRingEnd ℂ (eastwardBond α t ((φ+Real.pi : ℝ) : AddCircle PhasePeriod) (j-1)) * f (j-1) -
    (eastwardSiteEnergy α t ((φ+Real.pi : ℝ) : AddCircle PhasePeriod) j : ℂ) * f j +
    eastwardBond α t ((φ+Real.pi : ℝ) : AddCircle PhasePeriod) j * f (j+1)) *
    eastwardFluxLiftSign_square j

end ExtendedHarper
