import ExtendedHarper.DiagonalJacobi

/-! The manuscript's direct-integral spectrum argument applied to the
southeast/north basis: an irrational rotation gives a common phase
spectrum, which equals the plane spectrum by both trial estimates. -/

noncomputable section

namespace ExtendedHarper

open MeasureTheory
open scoped ComplexConjugate

theorem diagonalRow_eq_phasedPairs (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) :
    diagonalJacobiOperator α t φ =
      phasedLongitudinalPair α t.east (1,1) φ + phasedLongitudinalPair α t.north (0,1) φ +
      phasedLongitudinalPair α t.southeast (1,0) φ + phasedLongitudinalPair α t.northeast (1,2) φ := by
  ext f j
  rw [diagonalJacobiOperator_apply]
  simp only [add_apply, lp.coeFn_add, Pi.add_apply, phasedLongitudinalPair_apply, diagonalRowAction,
    add_zero, sub_zero, eastwardWeight_neg, eastwardWeight_east, diagonalBond,
    eastwardSiteEnergy, map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_ofNat, map_one, one_mul]
  have hreal (q : ℂ) : q + conj q = 2 * (q.re : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.add_conj q
  linear_combination -((t.north : ℂ) * f j) * hreal (eastwardWeight α j (0,1) φ)

theorem diagonalJacobiOperator_continuous (α : ℝ) (t : Hoppings) :
    Continuous (diagonalJacobiOperator α t) := by
  change Continuous (fun φ => diagonalJacobiOperator α t φ)
  simp_rw [diagonalRow_eq_phasedPairs]
  exact (((phasedLongitudinalPair_continuous α _ _).add
    (phasedLongitudinalPair_continuous α _ _)).add
    (phasedLongitudinalPair_continuous α _ _)).add
    (phasedLongitudinalPair_continuous α _ _)

private theorem diagonalBond_rotate (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    (j m : ℤ) :
    diagonalBond α t (φ + longitudinalRotation α m) j = diagonalBond α t φ (j+m) := by
  simp only [diagonalBond, eastwardWeight_rotate]

theorem diagonalJacobiOperator_rotate (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (m : ℤ) :
    diagonalJacobiOperator α t (φ + longitudinalRotation α m) * longitudinalShift m =
      longitudinalShift m * diagonalJacobiOperator α t φ := by
  ext f j
  change diagonalJacobiOperator α t (φ + longitudinalRotation α m) (longitudinalShift m f) j =
    longitudinalShift m (diagonalJacobiOperator α t φ f) j
  simp only [longitudinalShift_apply, diagonalJacobiOperator_apply, diagonalRowAction,
    diagonalBond_rotate, eastwardSiteEnergy_rotate]
  rw [show j-1+m = j+m-1 by ring, show j+1+m = j+m+1 by ring]

theorem diagonal_transverseActsBy (α : ℝ) (t : Hoppings) :
    TransverseActsBy (diagonalLandauHamiltonian α t) (diagonalJacobiOperator α t) := by
  intro x
  filter_upwards [ae_all_iff.mpr (transverse_diagonal_row α t x)] with φ h
  intro z hz j
  rw [h j, diagonalJacobiOperator_apply]
  exact congrArg (fun g => diagonalRowAction α t φ g j) (funext hz)

private def undoDiagonalBasis : Plane →ₗᵢ[ℂ] Plane where
  __ := twistedShiftLinear diagonalBasis.symm (fun _ => 1) (by simp)
  norm_map' f := twistedShiftLinear_norm diagonalBasis.symm (fun _ => 1) (by simp) f

private theorem undoDiagonalBasis_apply (f : Plane) (p : Site) :
    undoDiagonalBasis f p = f (diagonalBasis.symm p) := by
  change 1 * f (diagonalBasis.symm p) = _
  simp

private def diagonalBasisUnit : PlaneOperatorˣ where
  val := useDiagonalBasis.toContinuousLinearMap
  inv := undoDiagonalBasis.toContinuousLinearMap
  val_inv := by
    ext f p
    change useDiagonalBasis (undoDiagonalBasis f) p = f p
    rw [useDiagonalBasis_apply, undoDiagonalBasis_apply, Equiv.symm_apply_apply]
  inv_val := by
    ext f p
    change undoDiagonalBasis (useDiagonalBasis f) p = f p
    rw [undoDiagonalBasis_apply, useDiagonalBasis_apply, Equiv.apply_symm_apply]

theorem diagonalHamiltonian_spectrum_eq_plane (α : ℝ) (t : Hoppings) :
    spectrum ℂ (diagonalHamiltonian α t) = spectrum ℂ (hamiltonian α t) := by
  let U := diagonalBasisUnit
  have hi : (U : PlaneOperator) * hamiltonian α t =
      diagonalHamiltonian α t * (U : PlaneOperator) := by
    ext f p
    exact congrArg (fun x : Plane => x p) (diagonalBasis_intertwines α t f)
  have h := congrArg (fun A : PlaneOperator => A * (↑U⁻¹ : PlaneOperator)) hi
  simp only [mul_assoc, Units.mul_inv, mul_one] at h
  rw [← h, ← mul_assoc, spectrum.units_conjugate]

/-- Every actual southeast Jacobi row has the original plane spectrum
at irrational flux; in particular this applies at the reflected phase. -/
theorem diagonalJacobi_spectrum_eq_plane (α : ℝ) (hα : Irrational α)
    (t : Hoppings) (ψ : AddCircle PhasePeriod) :
    spectrum ℂ (diagonalJacobiOperator α t ψ) = spectrum ℂ (hamiltonian α t) := by
  rw [← diagonalHamiltonian_spectrum_eq_plane,
    ← spectrum_eq_of_landauGauge_intertwines α _ _ (landauGauge_intertwines_diagonal α t)]
  exact fibre_spectrum_eq_of_common _ _
    (selfAdjoint_of_landauGauge_intertwines α _ _ (diagonalHamiltonian_selfAdjoint α t)
      (landauGauge_intertwines_diagonal α t)) (diagonalJacobiOperator_continuous α t)
    (diagonalJacobiOperator_selfAdjoint α t) (diagonal_transverseActsBy α t) ψ
    (fun φ => spectrum_family_eq_of_irrational α hα _ (diagonalJacobiOperator_continuous α t)
      (diagonalJacobiOperator_rotate α t) φ ψ)

#print axioms diagonalJacobi_spectrum_eq_plane

end ExtendedHarper
