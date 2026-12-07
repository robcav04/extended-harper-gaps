import ExtendedHarper.RestoringEndpointCases
import ExtendedHarper.JacobiSiteMeasure
import ExtendedHarper.Covariance

/-! The determinant-two parity sublattices of Theorem 4.1, Step 3, case ii. The two
affine images of the diagonal lattice are treated by the same gauge and restriction,
without assuming that they are centred at the origin. -/

noncomputable section

namespace ExtendedHarper
open Set MeasureTheory

/-- Ordered diagonal basis `(1,-1), (1,1)`. -/
def parityBasis (p : Site) : Site :=
  integralBasisCoordinates (1,-1) (1,1) p

theorem parityBasis_add (p q : Site) :
    parityBasis (p+q) = parityBasis p + parityBasis q :=
  integralBasisCoordinates_add _ _ p q

@[simp] theorem parityBasis_zero : parityBasis 0 = 0 := by
  norm_num [parityBasis, integralBasisCoordinates]

theorem parityBasis_injective : Function.Injective parityBasis := by
  rintro ⟨x,y⟩ ⟨z,t⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [parityBasis, integralBasisCoordinates] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

theorem parityBasis_det (p q : Site) :
    determinant (parityBasis p) (parityBasis q) = 2*determinant p q := by
  rw [parityBasis, parityBasis, determinant_integralBasisCoordinates]
  norm_num [determinant]

theorem parityBasis_straightPhase (α : ℝ) (p q : Site) :
    straightPhase α (parityBasis q) (parityBasis p) =
      straightPhase (2*α) q p := by
  rw [straightPhase, straightPhase, parityBasis_det]
  push_cast
  congr 1
  ring

/-- Restriction to one affine diagonal lattice, including the magnetic
translation phase correcting the offset `r`. -/
def parityRestrict (α : ℝ) (r : Site) (f : Plane) : Plane :=
  ⟨fun p => straightPhase α (parityBasis p) r * f (r+parityBasis p), by
    have h : Function.Injective (fun p : Site => r+parityBasis p) :=
      fun _ _ e => parityBasis_injective (add_left_cancel e)
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    simp only [norm_mul, norm_straightPhase, one_mul]
    exact ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).1 (lp.memℓp f)).comp_injective h⟩

@[simp] theorem parityRestrict_apply (α : ℝ) (r : Site) (f : Plane) (p : Site) :
    parityRestrict α r f p =
      straightPhase α (parityBasis p) r * f (r+parityBasis p) := rfl

private theorem parity_phase_mul (α : ℝ) (r p w : Site) :
    straightPhase α (parityBasis p) r *
      straightPhase α (parityBasis w) (r+parityBasis p) =
    straightPhase (2*α) w p * straightPhase α (parityBasis (p+w)) r := by
  rw [← parityBasis_straightPhase, parityBasis_add]
  simp only [straightPhase, determinant, Prod.fst_add, Prod.snd_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- A directed hop on either parity component is the corresponding
ordinary square hop at twice the flux after the restriction and gauge. -/
theorem parityRestrict_hop (α : ℝ) (r w : Site) (f : Plane) :
    parityRestrict α r (magneticHop α (parityBasis w) f) =
      magneticHop (2*α) w (parityRestrict α r f) := by
  ext p
  simp only [parityRestrict_apply, magneticHop_apply, ← mul_assoc]
  rw [parity_phase_mul, parityBasis_add, add_assoc]

private theorem parityBasis_neg (p : Site) :
    parityBasis (-p) = -parityBasis p := by
  apply eq_neg_of_add_eq_zero_left
  rw [← parityBasis_add, neg_add_cancel, parityBasis_zero]

def paritySquareHops (C F : ℝ) : Hoppings := ⟨C,F,0,0⟩

theorem parityRestrict_hamiltonian (α C F : ℝ) (r : Site) (f : Plane) :
    parityRestrict α r (hamiltonian α ⟨0,0,C,F⟩ f) =
      hamiltonian (2*α) (paritySquareHops C F) (parityRestrict α r f) := by
  ext p
  have h₁ := congrArg (fun F : Plane => F p) (parityRestrict_hop α r (1,0) f)
  have h₂ := congrArg (fun F : Plane => F p) (parityRestrict_hop α r (0,1) f)
  have h₃ := congrArg (fun F : Plane => F p) (parityRestrict_hop α r (-(1,0)) f)
  have h₄ := congrArg (fun F : Plane => F p) (parityRestrict_hop α r (-(0,1)) f)
  have hE : parityBasis (1,0) = (1,-1) := by norm_num [parityBasis, integralBasisCoordinates]
  have hN : parityBasis (0,1) = (1,1) := by norm_num [parityBasis, integralBasisCoordinates]
  simp only [parityBasis_neg, hE, hN, parityRestrict_apply, magneticHop_apply] at h₁ h₂ h₃ h₄
  simp only [hamiltonian, paritySquareHops, pairedHop, magneticHop_adjoint,
    Complex.ofReal_zero, zero_smul, zero_add, add_zero, add_apply,
    smul_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, parityRestrict_apply, magneticHop_apply]
  linear_combination (C : ℂ)*h₁ + (C : ℂ)*h₃ + (F : ℂ)*h₂ + (F : ℂ)*h₄

/-- Both parity components carry the same square dynamics: the magnetic
translation phase is one at the force site. -/
theorem parityRestrict_source (α : ℝ) (r : Site) :
    parityRestrict α r (lp.single 2 r 1) = origin := by
  ext p
  by_cases hp : p = 0
  · subst p
    change parityRestrict α r (lp.single 2 r (1 : ℂ)) (0 : Site) =
      lp.single (E := fun _ : Site => ℂ) 2 ((0,0) : Site) (1 : ℂ) (0 : Site)
    rw [parityRestrict_apply, parityBasis_zero, add_zero]
    have hr : straightPhase α (0 : Site) r = 1 := by simp [straightPhase, determinant]
    rw [hr, one_mul, lp.single_apply_self]
    exact (lp.single_apply_self (E := fun _ : Site => ℂ) 2 ((0,0) : Site) 1).symm
  · have hb : r+parityBasis p ≠ r := by
      intro he
      have hz : parityBasis p = parityBasis 0 := by
        rw [parityBasis_zero]
        exact add_left_cancel (he.trans (add_zero r).symm)
      exact hp (parityBasis_injective hz)
    simp only [parityRestrict_apply]
    have hp' : p ≠ ((0,0) : Site) := hp
    rw [lp.single_apply_ne 2 _ _ hb, mul_zero, origin, lp.single_apply_ne 2 _ _ hp']

theorem parityRestrict_pow (α C F : ℝ) (r : Site) (f : Plane) (n : ℕ) :
    parityRestrict α r (((hamiltonian α ⟨0,0,C,F⟩)^n) f) =
      ((hamiltonian (2*α) (paritySquareHops C F))^n) (parityRestrict α r f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change parityRestrict α r (hamiltonian α ⟨0,0,C,F⟩
      (((hamiltonian α ⟨0,0,C,F⟩)^n) f)) =
      hamiltonian (2*α) (paritySquareHops C F)
        (((hamiltonian (2*α) (paritySquareHops C F))^n) (parityRestrict α r f))
    rw [parityRestrict_hamiltonian, ih]

/-- At any site (of either parity), the local moments equal those of the
origin-centered parity square. -/
theorem parity_local_pow (α C F : ℝ) (r : Site) (n : ℕ) :
    (((hamiltonian α ⟨0,0,C,F⟩)^n) (lp.single 2 r 1)) r =
      originTrace ((hamiltonian (2*α) (paritySquareHops C F))^n) := by
  have h := congrArg (fun v : Plane => v (0 : Site))
    (parityRestrict_pow α C F r (lp.single 2 r 1) n)
  simpa [straightPhase, determinant, parityRestrict_source] using (show ((parityRestrict α r
      (((hamiltonian α ⟨0,0,C,F⟩)^n) (lp.single 2 r 1))) (0 : Site)) =
        (((hamiltonian (2*α) (paritySquareHops C F))^n)
          (parityRestrict α r (lp.single 2 r 1))) (0,0) from h)

/-- The original plane spectral probability is that of the parity square,
for any signed value of the second diagonal. -/
theorem parity_siteEnergyMeasure (α C F : ℝ) :
    siteEnergyMeasure (hamiltonian α ⟨0,0,C,F⟩) (hamiltonian_selfAdjoint α _) =
      siteEnergyMeasure (hamiltonian (2*α) (paritySquareHops C F))
        (hamiltonian_selfAdjoint (2*α) _) := by
  apply planeSiteMeasure_eq_of_moments
  intro n
  exact congrArg Complex.re (parity_local_pow α C F 0 n)

theorem parity_restoring_siteEnergyMeasure (α C D x y s : ℝ)
    (hx : s*x = 0) (hy : s*y = 0) :
    siteEnergyMeasure (hamiltonian α (restoringHops C D x y s)) (hamiltonian_selfAdjoint α _) =
      siteEnergyMeasure (hamiltonian (2*α) (paritySquareHops C (s^2*D)))
        (hamiltonian_selfAdjoint (2*α) _) := by
  simpa [restoringHops, hx, hy] using parity_siteEnergyMeasure α C (s^2*D)

/-- The parity-square row uses constant right bond (C), before rescaling. -/
@[simp] theorem paritySquare_bond (α C F : ℝ) (φ : AddCircle PhasePeriod) (j : ℤ) :
    eastwardBond (2*α) (paritySquareHops C F) φ j = (C : ℂ) := by
  simp [eastwardBond, paritySquareHops]

theorem parity_irrational {α : ℝ} (hα : Irrational α) : Irrational (2*α) := by
  simpa [mul_comm] using
    (irrational_mul_natCast_iff (x := α) (n := 2)).mpr ⟨by decide, hα⟩

end ExtendedHarper
