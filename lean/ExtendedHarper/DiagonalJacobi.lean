import ExtendedHarper.DiagonalCoordinates

/-! The Jacobi rows along the southeast chains, including the printed
reflected row at phase zero. -/

noncomputable section

namespace ExtendedHarper

open MeasureTheory
open scoped ComplexConjugate

def diagonalLandauHamiltonian (α : ℝ) (t : Hoppings) : PlaneOperator :=
  landauPair α t.east (1,1) + landauPair α t.north (0,1) +
    landauPair α t.southeast (1,0) + landauPair α t.northeast (1,2)

theorem landauGauge_intertwines_diagonal (α : ℝ) (t : Hoppings) :
    landauGauge α * diagonalLandauHamiltonian α t = diagonalHamiltonian α t * landauGauge α := by
  simp only [diagonalLandauHamiltonian, diagonalHamiltonian, landauPair, pairedHop,
    magneticHop_adjoint, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, landauGauge_intertwines]

def diagonalBond (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℤ) : ℂ :=
  (t.southeast : ℂ) + (t.east : ℂ) * eastwardWeight α j (1,1) φ +
    (t.northeast : ℂ) * eastwardWeight α j (1,2) φ

def diagonalRowAction (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    (z : ℤ → ℂ) (j : ℤ) : ℂ :=
  conj (diagonalBond α t φ (j-1)) * z (j-1) +
    (eastwardSiteEnergy α t φ j : ℂ) * z j + diagonalBond α t φ j * z (j+1)

theorem diagonalBond_at_angle (α φ : ℝ) (t : Hoppings) (j : ℤ) :
    let θ := φ + (2*(j : ℝ)+1)*Real.pi*α
    diagonalBond α t (φ : AddCircle PhasePeriod) j =
      (t.southeast : ℂ) + (t.east : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        (t.northeast : ℂ) * Complex.exp ((2*θ : ℝ) * Complex.I) := by
  dsimp only
  unfold diagonalBond
  rw [show eastwardWeight α j (1,1) (φ : AddCircle PhasePeriod) = _ from
    transverse_hop_phase α φ j (1,1),
    show eastwardWeight α j (1,2) (φ : AddCircle PhasePeriod) = _ from
    transverse_hop_phase α φ j (1,2)]
  push_cast
  congr 2 <;> ring

theorem transverse_diagonal_row (α : ℝ) (t : Hoppings) (f : Plane) (j : ℤ) :
    ⇑(transverseFourier (diagonalLandauHamiltonian α t f) j) =ᵐ[AddCircle.haarAddCircle]
      fun φ => diagonalRowAction α t φ (fun k => transverseFourier f k φ) j := by
  simp only [diagonalLandauHamiltonian, add_apply, map_add, lp.coeFn_add, Pi.add_apply]
  let a := transverseFourier (landauPair α t.east (1,1) f) j
  let b := transverseFourier (landauPair α t.north (0,1) f) j
  let c := transverseFourier (landauPair α t.southeast (1,0) f) j
  let d := transverseFourier (landauPair α t.northeast (1,2) f) j
  filter_upwards [Lp.coeFn_add (a+b+c) d, Lp.coeFn_add (a+b) c, Lp.coeFn_add a b,
    transverse_landauPair_ae α t.east (1,1) f j, transverse_landauPair_ae α t.north (0,1) f j,
    transverse_landauPair_ae α t.southeast (1,0) f j,
    transverse_landauPair_ae α t.northeast (1,2) f j] with φ h₁ h₂ h₃ ha hb hc hd
  simp only [Pi.add_apply] at h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  change transverseFourier (landauPair α t.east (1,1) f) j φ +
    transverseFourier (landauPair α t.north (0,1) f) j φ +
    transverseFourier (landauPair α t.southeast (1,0) f) j φ +
    transverseFourier (landauPair α t.northeast (1,2) f) j φ = _
  rw [ha,hb,hc,hd]
  simp only [eastwardWeight_neg, sub_zero, add_zero, eastwardWeight_east, map_one,
    one_mul, diagonalRowAction, diagonalBond, eastwardSiteEnergy, map_add, map_mul,
    Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hreal (q : ℂ) : q + conj q = 2 * (q.re : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.add_conj q
  linear_combination ((t.north : ℂ) * (transverseFourier f j) φ) *
    hreal (eastwardWeight α j (0,1) φ)

private def diagonalForward (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) : RowOperator :=
  weightedRowShift 1 (diagonalBond α t φ) (|t.southeast|+|t.east|+|t.northeast|)
    (by positivity) fun j => by
      unfold diagonalBond
      refine (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _ |>.trans ?_)
      simp [eastwardWeight_norm,Real.norm_eq_abs]

private def diagonalOnsite (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) : RowOperator :=
  weightedRowShift 0 (fun j => (eastwardSiteEnergy α t φ j : ℂ))
    (2*|t.north|) (by positivity) (fun j => by
      have h := Complex.abs_re_le_norm (eastwardWeight α j (0,1) φ)
      rw [eastwardWeight_norm] at h
      unfold eastwardSiteEnergy
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      simpa using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * |t.north|))

def diagonalJacobiOperator (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) : RowOperator :=
  (diagonalForward α t φ).adjoint + diagonalOnsite α t φ + diagonalForward α t φ

theorem diagonalJacobiOperator_apply (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    (f : Row) (j : ℤ) : diagonalJacobiOperator α t φ f j = diagonalRowAction α t φ f j := by
  simp [diagonalJacobiOperator, diagonalForward, diagonalOnsite, weightedRowShift_adjoint, diagonalRowAction,
    sub_eq_add_neg]

theorem diagonalJacobiOperator_selfAdjoint (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) :
    IsSelfAdjoint (diagonalJacobiOperator α t φ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have hon : (diagonalOnsite α t φ).adjoint = diagonalOnsite α t φ := by
    unfold diagonalOnsite
    rw [weightedRowShift_adjoint]
    ext f j
    simp
  simp [diagonalJacobiOperator, hon, add_comm, add_assoc]

#print axioms transverse_diagonal_row
#print axioms diagonalJacobiOperator_apply
#print axioms diagonalJacobiOperator_selfAdjoint

theorem diagonalBond_zero_angle (α : ℝ) (t : Hoppings) (j : ℤ) :
    let θ := (2*(j : ℝ)+1)*Real.pi*α
    diagonalBond α t 0 j = (t.southeast : ℂ) +
      (t.east : ℂ)*Complex.exp ((θ : ℂ)*Complex.I) +
      (t.northeast : ℂ)*Complex.exp ((2*θ : ℝ)*Complex.I) := by
  simpa using diagonalBond_at_angle α 0 t j

theorem diagonalOnsite_zero_angle (α : ℝ) (t : Hoppings) (j : ℤ) :
    eastwardSiteEnergy α t 0 j = 2*t.north*Real.cos (2*(j : ℝ)*Real.pi*α) := by
  simpa using eastwardSiteEnergy_at_angle α 0 t j

/-- The exact coefficients of equation (3.1) on the restoring path. -/
theorem restoring_mirror_coefficients (α C D x y s : ℝ) (j : ℤ) :
    let θ := (2*(j : ℝ)+1)*Real.pi*α
    diagonalBond α (restoringHops C D x y s) 0 j =
      (C : ℂ) + ((s*x : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        ((s^2*D : ℝ) : ℂ) * Complex.exp ((2*θ : ℝ) * Complex.I) ∧
    eastwardSiteEnergy α (restoringHops C D x y s) 0 j =
      2*(s*y)*Real.cos (2*(j : ℝ)*Real.pi*α) := by
  dsimp only
  rw [diagonalBond_zero_angle, diagonalOnsite_zero_angle]
  exact ⟨rfl,rfl⟩

theorem diagonalBond_reflect (α : ℝ) (t : Hoppings) (j : ℤ) :
    diagonalBond α t 0 (-j-1) = conj (diagonalBond α t 0 j) := by
  rw [diagonalBond_zero_angle, diagonalBond_zero_angle]
  simp only [map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, Int.cast_sub, Int.cast_neg, Int.cast_one]
  push_cast
  congr 2 <;> ring

theorem diagonalOnsite_reflect (α : ℝ) (t : Hoppings) (j : ℤ) :
    eastwardSiteEnergy α t 0 (-j) = eastwardSiteEnergy α t 0 j := by
  rw [diagonalOnsite_zero_angle, diagonalOnsite_zero_angle]
  simp

/-- The zero-phase southeast row is invariant under linear reflection
about site zero, with the directed magnetic bond phases retained. -/
theorem diagonalJacobiOperator_reflect (α : ℝ) (t : Hoppings) (f : Row) :
    diagonalJacobiOperator α t 0 (rowReflect f) =
      rowReflect (diagonalJacobiOperator α t 0 f) := by
  ext j
  rw [rowReflect_apply, diagonalJacobiOperator_apply, diagonalJacobiOperator_apply]
  simp only [diagonalRowAction, rowReflect_apply, diagonalBond_reflect, diagonalOnsite_reflect,
    starRingEnd_apply, star_star]
  have hh := diagonalBond_reflect α t (j-1)
  rw [show -(j-1)-1 = -j by ring] at hh
  change diagonalBond α t 0 (-j) = star (diagonalBond α t 0 (j-1)) at hh
  rw [← hh, show -(j-1) = -j+1 by ring, show -(j+1) = -j-1 by ring]
  ring

/-- Lemma 6.1 applied to the actual zero-phase row, not an abstract
reflection-symmetric surrogate. -/
theorem diagonalJacobi_origin_resolvent_ne_zero (α : ℝ) (t : Hoppings) (z : ℂ)
    (hz : z ∉ spectrum ℂ (diagonalJacobiOperator α t 0)) :
    inner ℂ rowOrigin (resolvent (diagonalJacobiOperator α t 0) z rowOrigin) ≠ 0 := by
  apply mirror_resolvent_at_origin_ne_zero _ _ (diagonalJacobiOperator_reflect α t) _ hz
  exact ⟨fun j => conj (diagonalBond α t 0 (j-1)),
    fun j => (eastwardSiteEnergy α t 0 j : ℂ), diagonalBond α t 0,
    diagonalJacobiOperator_apply α t 0⟩

#print axioms diagonalJacobiOperator_reflect
#print axioms diagonalJacobi_origin_resolvent_ne_zero

end ExtendedHarper
