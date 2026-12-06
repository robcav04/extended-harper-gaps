import ExtendedHarper.JacobiWalks
import ExtendedHarper.JacobiSiteMeasure

/-! The squared-bond identity and eastward exchange in §2.2. -/

noncomputable section

namespace ExtendedHarper

/-- The literal squared modulus on the midpoint of an eastward bond. -/
theorem squaredBond_formula (a c d θ : ℝ) :
    ‖(a : ℂ) + (c : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) +
      (d : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      a^2 + (c+d)^2 + 2*a*(c+d)*Real.cos θ - 4*c*d*(Real.sin θ)^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg, zero_mul, sub_zero, zero_add]
  linear_combination (c+d)^2 * (Real.sin_sq_add_cos_sq θ)

theorem eastwardBond_swap_norm_sq (α : ℝ) (t u : Hoppings)
    (h₁ : u.east = t.southeast+t.northeast) (h₂ : u.southeast+u.northeast = t.east)
    (h₃ : u.southeast*u.northeast = t.southeast*t.northeast)
    (φ : AddCircle PhasePeriod) (j : ℤ) :
    ‖eastwardBond α t φ j‖ ^ 2 = ‖eastwardBond α u φ j‖ ^ 2 := by
  obtain ⟨θ,rfl⟩ := Quotient.mk_surjective φ
  rw [eastwardBond_at_angle, eastwardBond_at_angle]
  let x := θ + 2 * (j : ℝ) * Real.pi * α + Real.pi * α
  have hx : (x : ℂ) = (θ : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) * (α : ℂ) +
      (Real.pi : ℂ) * (α : ℂ) := by dsimp [x]; push_cast; rfl
  have hpos : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have hneg : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [← hx, hpos, hneg, squaredBond_formula, squaredBond_formula, h₁,h₂]
  linear_combination 4 * (Real.sin x)^2 * h₃

/-- Keeping the northward hopping and the diagonal product fixed, the
exchange preserves every origin moment by counting closed row walks. -/
theorem eastwardRow_moments_swap (α : ℝ) (t u : Hoppings)
    (h₁ : u.east = t.southeast+t.northeast) (h₂ : u.southeast+u.northeast = t.east)
    (h₃ : u.southeast*u.northeast = t.southeast*t.northeast) (h₄ : u.north = t.north)
    (φ : AddCircle PhasePeriod) (n : ℕ) :
    (((eastwardJacobiOperator α t φ)^n) rowOrigin) 0 =
      (((eastwardJacobiOperator α u φ)^n) rowOrigin) 0 := by
  apply RowStep.pow_origin_swap _ _ (eastwardBond α t φ) (eastwardBond α u φ)
    (fun j => (eastwardSiteEnergy α t φ j : ℂ))
  · intro f j
    exact eastwardJacobiOperator_apply α t φ f j
  · intro f j
    rw [eastwardJacobiOperator_apply]
    simp only [jacobiRowAction, eastwardSiteEnergy, h₄]
  · exact eastwardBond_swap_norm_sq α t u h₁ h₂ h₃ φ

/-- The eastward exchange preserves the plane site spectral probability at
every field, by the closed-walk moments and polynomial approximation. -/
theorem siteEnergyMeasure_eastward_exchange (α : ℝ) (t u : Hoppings)
    (h₁ : u.east = t.southeast+t.northeast) (h₂ : u.southeast+u.northeast = t.east)
    (h₃ : u.southeast*u.northeast = t.southeast*t.northeast) (h₄ : u.north = t.north) :
    siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (hamiltonian α u) (hamiltonian_selfAdjoint α u) := by
  rw [siteEnergyMeasure_eq_bind_rows, siteEnergyMeasure_eq_bind_rows]
  congr 1
  funext φ
  exact eastwardRowMeasure_eq_of_moments α t u φ
    (eastwardRow_moments_swap α t u h₁ h₂ h₃ h₄ φ)

#print axioms siteEnergyMeasure_eastward_exchange

#print axioms squaredBond_formula
#print axioms eastwardRow_moments_swap

/-- Equal diagonal sums and products preserve the site probability by
the same paired closed-walk identity. In particular the two diagonals
can be interchanged without changing the probability. -/
theorem siteEnergyMeasure_diagonal_invariants (α : ℝ) (t u : Hoppings)
    (ha : u.east = t.east) (hb : u.north = t.north)
    (hs : u.southeast+u.northeast = t.southeast+t.northeast)
    (hp : u.southeast*u.northeast = t.southeast*t.northeast) :
    siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (hamiltonian α u) (hamiltonian_selfAdjoint α u) := by
  rw [siteEnergyMeasure_eq_bind_rows, siteEnergyMeasure_eq_bind_rows]
  congr 1
  funext φ
  apply eastwardRowMeasure_eq_of_moments α t u φ
  intro n
  apply RowStep.pow_origin_swap _ _ (eastwardBond α t φ) (eastwardBond α u φ)
    (fun j => (eastwardSiteEnergy α t φ j : ℂ))
  · exact eastwardJacobiOperator_apply α t φ
  · intro f j
    rw [eastwardJacobiOperator_apply]
    simp only [jacobiRowAction, eastwardSiteEnergy, hb]
  · intro j
    obtain ⟨θ,rfl⟩ := Quotient.mk_surjective φ
    rw [eastwardBond_at_angle, eastwardBond_at_angle]
    let x := θ + 2 * (j : ℝ) * Real.pi * α + Real.pi * α
    have hx : (x : ℂ) = (θ : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) * (α : ℂ) +
        (Real.pi : ℂ) * (α : ℂ) := by dsimp [x]; push_cast; rfl
    have hpos : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
    have hneg : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [← hx, hpos, hneg, squaredBond_formula, squaredBond_formula,
      ha, hs]
    linear_combination 4 * (Real.sin x)^2 * hp

#print axioms siteEnergyMeasure_diagonal_invariants

end ExtendedHarper
