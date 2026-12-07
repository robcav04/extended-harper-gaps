import ExtendedHarper.RestoringSymmetries

/-! The unimodular southeast/north basis `(1,-1), (0,1)` of the chain coordinates. A
site with coordinates `(j,k)` in this basis has original coordinates `(j,k-j)`. -/

noncomputable section

namespace ExtendedHarper

def diagonalBasis : Site ≃ Site where
  toFun p := (p.1,p.2-p.1)
  invFun p := (p.1,p.2+p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp] theorem diagonalBasis_add (p q : Site) :
    diagonalBasis (p+q) = diagonalBasis p + diagonalBasis q := by
  apply Prod.ext
  · rfl
  · change p.2+q.2-(p.1+q.1) = p.2-p.1+(q.2-q.1)
    ring

@[simp] theorem diagonalBasis_neg (p : Site) :
    diagonalBasis (-p) = -diagonalBasis p := by
  apply Prod.ext
  · rfl
  · change -p.2 - -p.1 = -(p.2-p.1)
    ring

@[simp] theorem determinant_diagonalBasis (p q : Site) :
    determinant (diagonalBasis p) (diagonalBasis q) = determinant p q := by
  unfold determinant diagonalBasis
  dsimp
  ring

/-- Reindex the lattice in the southeast/north basis, without changing
the symmetric-gauge phase. -/
def useDiagonalBasis : Plane →ₗᵢ[ℂ] Plane where
  __ := twistedShiftLinear diagonalBasis (fun _ => 1) (by simp)
  norm_map' f := twistedShiftLinear_norm diagonalBasis (fun _ => 1) (by simp) f

@[simp] theorem useDiagonalBasis_apply (f : Plane) (p : Site) :
    useDiagonalBasis f p = f (diagonalBasis p) := by
  change 1 * f (diagonalBasis p) = _
  simp

theorem diagonalBasis_hop (α : ℝ) (v : Site) (f : Plane) :
    useDiagonalBasis (magneticHop α (diagonalBasis v) f) =
      magneticHop α v (useDiagonalBasis f) := by
  ext p
  simp only [useDiagonalBasis_apply, magneticHop_apply, ← diagonalBasis_add, straightPhase,
    determinant_diagonalBasis]

def diagonalHamiltonian (α : ℝ) (t : Hoppings) : PlaneOperator :=
  pairedHop α t.east (1,1) + pairedHop α t.north (0,1) +
    pairedHop α t.southeast (1,0) + pairedHop α t.northeast (1,2)

theorem diagonalHamiltonian_selfAdjoint (α : ℝ) (t : Hoppings) :
    IsSelfAdjoint (diagonalHamiltonian α t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [diagonalHamiltonian, map_add]
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp (pairedHop_selfAdjoint α t.east (1,1)),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (pairedHop_selfAdjoint α t.north (0,1)),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (pairedHop_selfAdjoint α t.southeast (1,0)),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (pairedHop_selfAdjoint α t.northeast (1,2))]

theorem diagonalBasis_intertwines (α : ℝ) (t : Hoppings) (f : Plane) :
    useDiagonalBasis (hamiltonian α t f) =
      diagonalHamiltonian α t (useDiagonalBasis f) := by
  have hp (r : ℝ) (v : Site) : useDiagonalBasis (pairedHop α r (diagonalBasis v) f) =
      pairedHop α r v (useDiagonalBasis f) := by
    simp only [pairedHop, magneticHop_adjoint, ← diagonalBasis_neg, smul_apply, add_apply,
      map_smul, map_add, diagonalBasis_hop]
  simp only [hamiltonian, diagonalHamiltonian, add_apply, map_add]
  rw [← hp t.east (1,1), ← hp t.north (0,1), ← hp t.southeast (1,0), ← hp t.northeast (1,2)]
  rfl

theorem diagonalBasis_origin : useDiagonalBasis origin = origin := by
  classical
  ext p
  rw [useDiagonalBasis_apply]
  by_cases hp : p = (0,0)
  · subst p
    rfl
  · have hh : diagonalBasis p ≠ (0,0) := fun he => hp (diagonalBasis.injective he)
    simp [origin, hp, hh]

/-- The site probability is unchanged by the determinant-one reindexing. -/
theorem siteEnergyMeasure_diagonalBasis (α : ℝ) (t : Hoppings) :
    siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (diagonalHamiltonian α t) (diagonalHamiltonian_selfAdjoint α t) := by
  apply planeSiteMeasure_eq_of_moments
  intro n
  have hi (n : ℕ) : useDiagonalBasis (((hamiltonian α t)^n) origin) =
      ((diagonalHamiltonian α t)^n) origin := by
    induction n with
    | zero => simpa using diagonalBasis_origin
    | succ n ih =>
      rw [pow_succ' (hamiltonian α t), pow_succ' (diagonalHamiltonian α t)]
      change useDiagonalBasis (hamiltonian α t (((hamiltonian α t)^n) origin)) =
        diagonalHamiltonian α t (((diagonalHamiltonian α t)^n) origin)
      rw [diagonalBasis_intertwines, ih]
  have h := congrArg (fun f : Plane => (f (0,0)).re) (hi n)
  rw [originTrace_apply, originTrace_apply]
  simpa only [useDiagonalBasis_apply, show diagonalBasis (0,0) = (0,0) by rfl] using h

end ExtendedHarper
