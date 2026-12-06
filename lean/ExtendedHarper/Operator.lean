import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Bounded four-hop magnetic Hamiltonian in symmetric gauge. The raw action
uses a lattice permutation and a unit-modulus weight; no periodicity of the
field, nonzero-bond hypothesis, or axiom is needed. -/

noncomputable section

namespace ExtendedHarper

abbrev Site := ℤ × ℤ
abbrev Plane := lp (fun _ : Site => ℂ) 2
abbrev PlaneOperator := Plane →L[ℂ] Plane

def determinant (p v : Site) : ℤ := p.1 * v.2 - p.2 * v.1

def straightPhase (α : ℝ) (v p : Site) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * (α : ℂ) * (determinant p v : ℂ) * Complex.I)

theorem norm_straightPhase (α : ℝ) (v p : Site) : ‖straightPhase α v p‖ = 1 := by
  rw [straightPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

def translation (v : Site) : Site ≃ Site where
  toFun p := p + v
  invFun p := p - v
  left_inv p := add_sub_cancel_right p v
  right_inv p := sub_add_cancel p v

private theorem twoReal : (2 : ENNReal).toReal = 2 := by norm_num

def twistedShiftLinear (e : Site ≃ Site) (w : Site → ℂ) (hw : ∀ p, ‖w p‖ = 1) :
    Plane →ₗ[ℂ] Plane where
  toFun f := ⟨fun p => w p * f (e p), by
    apply (memℓp_gen_iff (by rw [twoReal]; norm_num)).2
    simpa only [norm_mul, hw, one_mul, Function.comp_def] using
      e.summable_iff.mpr ((memℓp_gen_iff (by rw [twoReal]; norm_num)).1 (lp.memℓp f))⟩
  map_add' f g := by
    ext p
    change w p * (f (e p) + g (e p)) = w p * f (e p) + w p * g (e p)
    exact mul_add _ _ _
  map_smul' z f := by
    ext p
    change w p * (z * f (e p)) = z * (w p * f (e p))
    ring

@[simp] theorem twistedShiftLinear_apply (e : Site ≃ Site) (w : Site → ℂ)
    (hw : ∀ p, ‖w p‖ = 1) (f : Plane) (p : Site) :
    twistedShiftLinear e w hw f p = w p * f (e p) := rfl

theorem twistedShiftLinear_norm (e : Site ≃ Site) (w : Site → ℂ)
    (hw : ∀ p, ‖w p‖ = 1) (f : Plane) : ‖twistedShiftLinear e w hw f‖ = ‖f‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by rw [twoReal]; norm_num
  have h : ‖twistedShiftLinear e w hw f‖ ^ (2 : ENNReal).toReal =
      ‖f‖ ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    simp only [twistedShiftLinear_apply, norm_mul, hw, one_mul]
    exact e.tsum_eq (fun p => ‖f p‖ ^ (2 : ENNReal).toReal)
  rw [twoReal, Real.rpow_two, Real.rpow_two] at h
  simpa only [abs_norm] using (sq_eq_sq_iff_abs_eq_abs _ _).mp h

def magneticHop (α : ℝ) (v : Site) : PlaneOperator :=
  (twistedShiftLinear (translation v) (straightPhase α v) (norm_straightPhase α v)).mkContinuous
    1 (by intro f; rw [twistedShiftLinear_norm, one_mul])

@[simp] theorem magneticHop_apply (α : ℝ) (v : Site) (f : Plane) (p : Site) :
    magneticHop α v f p = straightPhase α v p * f (p + v) := rfl

structure Hoppings where
  east : ℝ
  north : ℝ
  southeast : ℝ
  northeast : ℝ

def pairedHop (α t : ℝ) (v : Site) : PlaneOperator :=
  (t : ℂ) • (magneticHop α v + star (magneticHop α v))

theorem pairedHop_selfAdjoint (α t : ℝ) (v : Site) :
    IsSelfAdjoint (pairedHop α t v) := by
  unfold pairedHop
  have ht : IsSelfAdjoint (t : ℂ) := by
    simp [isSelfAdjoint_iff]
  exact ht.smul (IsSelfAdjoint.add_star_self (magneticHop α v))

def hamiltonian (α : ℝ) (t : Hoppings) : PlaneOperator :=
  pairedHop α t.east (1, 0) + pairedHop α t.north (0, 1) +
    pairedHop α t.southeast (1, -1) + pairedHop α t.northeast (1, 1)

theorem hamiltonian_selfAdjoint (α : ℝ) (t : Hoppings) :
    IsSelfAdjoint (hamiltonian α t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [hamiltonian, map_add]
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp (pairedHop_selfAdjoint α t.east (1, 0)),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (pairedHop_selfAdjoint α t.north (0, 1)),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (pairedHop_selfAdjoint α t.southeast (1, -1)),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (pairedHop_selfAdjoint α t.northeast (1, 1))]

def origin : Plane := lp.single 2 (0, 0) 1


/-- The Weyl product in symmetric gauge; it includes the diagonal hops. -/
theorem magneticHop_mul (α : ℝ) (v u : Site) :
    magneticHop α v * magneticHop α u =
      straightPhase α u v • magneticHop α (v + u) := by
  ext f p
  change straightPhase α v p * (straightPhase α u (p+v) * f ((p+v)+u)) =
    straightPhase α u v * (straightPhase α (v+u) p * f (p+(v+u)))
  have hd : determinant p v + determinant (p+v) u =
      determinant v u + determinant p (v+u) := by
    simp only [determinant, Prod.fst_add, Prod.snd_add]
    ring
  rw [add_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [straightPhase, straightPhase, straightPhase, straightPhase,
    ← Complex.exp_add, ← Complex.exp_add]
  apply congrArg Complex.exp
  have hdc : (determinant p v : ℂ) + (determinant (p+v) u : ℂ) =
      (determinant v u : ℂ) + (determinant p (v+u) : ℂ) := by exact_mod_cast hd
  linear_combination ((Real.pi : ℂ) * (α : ℂ) * Complex.I) * hdc

@[simp] theorem magneticHop_zero (α : ℝ) : magneticHop α (0 : Site) = 1 := by
  ext f p
  change straightPhase α 0 p * f (p + 0) = f p
  simp [straightPhase, determinant]

theorem magneticHop_mul_neg (α : ℝ) (v : Site) :
    magneticHop α v * magneticHop α (-v) = 1 := by
  rw [magneticHop_mul, add_neg_cancel, magneticHop_zero]
  have h : straightPhase α (-v) v = 1 := by
    have hd : determinant v (-v) = 0 := by
      simp only [determinant, Prod.fst_neg, Prod.snd_neg]
      ring
    simp [straightPhase, hd]
  rw [h, one_smul]

theorem magneticHop_adjoint (α : ℝ) (v : Site) :
    star (magneticHop α v) = magneticHop α (-v) := by
  have hleft : star (magneticHop α v) * magneticHop α v = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1
      (by intro f; exact twistedShiftLinear_norm (translation v) _ (norm_straightPhase α v) f)
  calc
    star (magneticHop α v) =
        star (magneticHop α v) * (magneticHop α v * magneticHop α (-v)) := by
          rw [magneticHop_mul_neg, mul_one]
    _ = magneticHop α (-v) := by rw [← mul_assoc, hleft, one_mul]

/-- Pointwise action on the plane, in the paper's straight-bond convention. -/
theorem hamiltonian_apply (α : ℝ) (t : Hoppings) (f : Plane) (p : Site) :
    hamiltonian α t f p =
      (t.east : ℂ) *
        (straightPhase α (1,0) p * f (p+(1,0)) +
          straightPhase α (-(1,0)) p * f (p-(1,0))) +
      (t.north : ℂ) *
        (straightPhase α (0,1) p * f (p+(0,1)) +
          straightPhase α (-(0,1)) p * f (p-(0,1))) +
      (t.southeast : ℂ) *
        (straightPhase α (1,-1) p * f (p+(1,-1)) +
          straightPhase α (-(1,-1)) p * f (p-(1,-1))) +
      (t.northeast : ℂ) *
        (straightPhase α (1,1) p * f (p+(1,1)) +
          straightPhase α (-(1,1)) p * f (p-(1,1))) := by
  simp only [hamiltonian, pairedHop, magneticHop_adjoint, add_apply,
    smul_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, magneticHop_apply, sub_eq_add_neg]

#print axioms magneticHop_adjoint
#print axioms hamiltonian_apply

end ExtendedHarper
