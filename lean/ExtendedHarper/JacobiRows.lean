import ExtendedHarper.TransverseHops

/-! Ordinary eastward Jacobi rows in §2.2, with the actual signed axial
and diagonal hoppings. -/

noncomputable section

namespace ExtendedHarper

open Set MeasureTheory
open scoped ComplexConjugate

def landauPair (α r : ℝ) (v : Site) : PlaneOperator :=
  (r : ℂ) • (landauHop α v + landauHop α (-v))

def landauHamiltonian (α : ℝ) (t : Hoppings) : PlaneOperator :=
  landauPair α t.east (1,0) + landauPair α t.north (0,1) +
    landauPair α t.southeast (1,-1) + landauPair α t.northeast (1,1)

theorem landauGauge_intertwines_H (α : ℝ) (t : Hoppings) :
    landauGauge α * landauHamiltonian α t = hamiltonian α t * landauGauge α := by
  simp only [landauHamiltonian, hamiltonian, landauPair, pairedHop, magneticHop_adjoint,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc, landauGauge_intertwines]

def eastwardWeight (α : ℝ) (j : ℤ) (v : Site) (φ : AddCircle PhasePeriod) : ℂ :=
  intMagneticPhase α (landauExponent v (j,0)) * fourier v.2 φ

theorem eastwardWeight_neg (α : ℝ) (j : ℤ) (v : Site) (φ : AddCircle PhasePeriod) :
    eastwardWeight α j (-v) φ = conj (eastwardWeight α (j-v.1) v φ) := by
  have hi : landauExponent (-v) (j,0) = -landauExponent v (j-v.1,0) := by
    simp only [landauExponent, Prod.fst_neg, Prod.snd_neg]
    ring
  unfold eastwardWeight
  rw [hi, Prod.snd_neg, fourier_neg, map_mul]
  congr 1
  unfold intMagneticPhase
  rw [← Complex.exp_conj]
  congr 1
  simp

@[simp] theorem eastwardWeight_east (α : ℝ) (j : ℤ) (φ : AddCircle PhasePeriod) :
    eastwardWeight α j (1,0) φ = 1 := by
  unfold eastwardWeight intMagneticPhase landauExponent
  simp

/-- Complex forward bond `a + c exp(-i(t_j+w)) + d exp(i(t_j+w))`. -/
def eastwardBond (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℤ) : ℂ :=
  (t.east : ℂ) + (t.southeast : ℂ) * eastwardWeight α j (1,-1) φ +
    (t.northeast : ℂ) * eastwardWeight α j (1,1) φ

/-- Real site energy `2 b cos t_j`. -/
def eastwardSiteEnergy (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℤ) : ℝ :=
  2 * t.north * (eastwardWeight α j (0,1) φ).re

def jacobiRowAction (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    (z : ℤ → ℂ) (j : ℤ) : ℂ :=
  conj (eastwardBond α t φ (j-1)) * z (j-1) +
    (eastwardSiteEnergy α t φ j : ℂ) * z j + eastwardBond α t φ j * z (j+1)

theorem eastwardBond_at_angle (α φ : ℝ) (t : Hoppings) (j : ℤ) :
    eastwardBond α t (φ : AddCircle PhasePeriod) j =
      (t.east : ℂ) + (t.southeast : ℂ) *
        Complex.exp (-Complex.I * ((φ : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) * (α : ℂ) +
          (Real.pi : ℂ) * (α : ℂ))) +
      (t.northeast : ℂ) *
        Complex.exp (Complex.I * ((φ : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) * (α : ℂ) +
          (Real.pi : ℂ) * (α : ℂ))) := by
  unfold eastwardBond
  rw [show eastwardWeight α j (1,-1) (φ : AddCircle PhasePeriod) = _ from
    transverse_hop_phase α φ j (1,-1),
    show eastwardWeight α j (1,1) (φ : AddCircle PhasePeriod) = _ from
    transverse_hop_phase α φ j (1,1)]
  simp [mul_neg]

theorem eastwardSiteEnergy_at_angle (α φ : ℝ) (t : Hoppings) (j : ℤ) :
    eastwardSiteEnergy α t (φ : AddCircle PhasePeriod) j =
      2 * t.north * Real.cos (φ + 2 * (j : ℝ) * Real.pi * α) := by
  unfold eastwardSiteEnergy
  rw [show eastwardWeight α j (0,1) (φ : AddCircle PhasePeriod) = _ from
    transverse_hop_phase α φ j (0,1)]
  push_cast
  simp only [zero_mul, add_zero, mul_one]
  congr 1
  rw [mul_comm Complex.I, ← show ((φ + 2*(j : ℝ)*Real.pi*α : ℝ) : ℂ) =
    (φ : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) * (α : ℂ) by push_cast; rfl]
  exact Complex.exp_ofReal_mul_I_re _

private theorem transverse_straight_hop_ae (α : ℝ) (v : Site) (f : Plane) (j : ℤ) :
    ⇑(transverseFourier (landauHop α v f) j) =ᵐ[AddCircle.haarAddCircle]
      fun φ => eastwardWeight α j v φ * (transverseFourier f (j+v.1)) φ := by
  rw [transverse_straight_hop]
  filter_upwards [Lp.coeFn_smul (intMagneticPhase α (landauExponent v (j,0)))
    (characterMul v.2 (transverseFourier f (j+v.1))),
    characterMul_coe v.2 (transverseFourier f (j+v.1))] with φ h₁ h₂
  simp only [Pi.smul_apply, smul_eq_mul] at h₁
  rw [h₁, h₂, eastwardWeight, mul_assoc]

theorem transverse_landauPair_ae (α r : ℝ) (v : Site) (f : Plane) (j : ℤ) :
    ⇑(transverseFourier (landauPair α r v f) j) =ᵐ[AddCircle.haarAddCircle]
      fun φ => (r : ℂ) *
        (eastwardWeight α j v φ * (transverseFourier f (j+v.1)) φ +
         eastwardWeight α j (-v) φ * (transverseFourier f (j-v.1)) φ) := by
  simp only [landauPair, smul_apply, add_apply,
    map_smul, map_add, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply]
  let a := transverseFourier (landauHop α v f) j
  let b := transverseFourier (landauHop α (-v) f) j
  filter_upwards [Lp.coeFn_smul (r : ℂ) (a+b), Lp.coeFn_add a b,
    transverse_straight_hop_ae α v f j, transverse_straight_hop_ae α (-v) f j] with φ h₁ h₂ h₃ h₄
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h₁ h₂
  rw [h₁, h₂]
  change (r : ℂ) * (transverseFourier (landauHop α v f) j φ +
    transverseFourier (landauHop α (-v) f) j φ) = _
  rw [h₃, h₄, Prod.fst_neg, ← sub_eq_add_neg]

/-- The transformed Hamiltonian acts almost everywhere in phase by the
printed Jacobi row formula, with the site term and both bonds. -/
theorem transverse_jacobi_row (α : ℝ) (t : Hoppings) (f : Plane) (j : ℤ) :
    ⇑(transverseFourier (landauHamiltonian α t f) j) =ᵐ[AddCircle.haarAddCircle]
      fun φ => jacobiRowAction α t φ (fun k => (transverseFourier f k) φ) j := by
  simp only [landauHamiltonian, add_apply, map_add, lp.coeFn_add, Pi.add_apply]
  let a := transverseFourier (landauPair α t.east (1,0) f) j
  let b := transverseFourier (landauPair α t.north (0,1) f) j
  let c := transverseFourier (landauPair α t.southeast (1,-1) f) j
  let d := transverseFourier (landauPair α t.northeast (1,1) f) j
  filter_upwards [Lp.coeFn_add (a+b+c) d, Lp.coeFn_add (a+b) c, Lp.coeFn_add a b,
    transverse_landauPair_ae α t.east (1,0) f j, transverse_landauPair_ae α t.north (0,1) f j,
    transverse_landauPair_ae α t.southeast (1,-1) f j,
    transverse_landauPair_ae α t.northeast (1,1) f j] with φ h₁ h₂ h₃ ha hb hc hd
  simp only [Pi.add_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  change transverseFourier (landauPair α t.east (1,0) f) j φ +
    transverseFourier (landauPair α t.north (0,1) f) j φ +
    transverseFourier (landauPair α t.southeast (1,-1) f) j φ +
    transverseFourier (landauPair α t.northeast (1,1) f) j φ = _
  rw [ha, hb, hc, hd]
  simp only [eastwardWeight_neg, sub_zero, add_zero, eastwardWeight_east, map_one,
    one_mul, jacobiRowAction, eastwardBond, eastwardSiteEnergy, map_add, map_mul,
    Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hreal (q : ℂ) : q + conj q = 2 * (q.re : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.add_conj q
  linear_combination ((t.north : ℂ) * (transverseFourier f j) φ) *
    hreal (eastwardWeight α j (0,1) φ)

#print axioms transverse_jacobi_row

end ExtendedHarper
