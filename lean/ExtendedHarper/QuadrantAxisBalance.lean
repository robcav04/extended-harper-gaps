import ExtendedHarper.ReverseFieldResponse
import Mathlib.NumberTheory.Real.Irrational

/-! Opposite transverse incoming forces are equal at every nonorigin axis
site of a driven response. The diagonal bonds are included. -/

noncomputable section
namespace ExtendedHarper
set_option maxHeartbeats 1100000

def axisMagneticPhase (α : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (((Real.pi*α*(k : ℝ) : ℝ) : ℂ)*Complex.I)

def aboveAxisForce (t : Hoppings) (f : Plane) (k : ℤ) : ℂ :=
  t.north*f (k,1)+t.southeast*f (k-1,1)+t.northeast*f (k+1,1)

def belowAxisForce (t : Hoppings) (f : Plane) (k : ℤ) : ℂ :=
  t.north*f (k,-1)+t.southeast*f (k+1,-1)+t.northeast*f (k-1,-1)

def leftAxisForce (t : Hoppings) (f : Plane) (k : ℤ) : ℂ :=
  t.east*f (-1,k)+t.southeast*f (-1,k+1)+t.northeast*f (-1,k-1)

def rightAxisForce (t : Hoppings) (f : Plane) (k : ℤ) : ℂ :=
  t.east*f (1,k)+t.southeast*f (1,k-1)+t.northeast*f (1,k+1)

private theorem axisMagneticPhase_ne_reverse {α : ℝ} (hα : Irrational α) {k : ℤ} (hk : k ≠ 0) :
    axisMagneticPhase α k ≠ axisMagneticPhase (-α) k := by
  intro he
  have h := congrArg Complex.im he
  unfold axisMagneticPhase at h
  rw [Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,
    show Real.pi*(-α)*(k : ℝ) = -(Real.pi*α*(k : ℝ)) by ring,Real.sin_neg] at h
  have hs : Real.sin (Real.pi*α*(k : ℝ)) = 0 := by linarith
  obtain ⟨a,ha⟩ := Real.sin_eq_zero_iff.mp hs
  apply hα
  refine ⟨(a : ℚ)/(k : ℚ),?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  have hK : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  apply (div_eq_iff hK).mpr
  apply (mul_right_cancel₀ Real.pi_ne_zero)
  linarith only [ha,show α*(k : ℝ)*Real.pi = Real.pi*α*(k : ℝ) by ring]

theorem hamiltonian_horizontal_axis (α : ℝ) (t : Hoppings) (f : Plane) (k : ℤ) :
    hamiltonian α t f (k,0) =
      t.east*(f (k+1,0)+f (k-1,0)) +
      axisMagneticPhase α k*aboveAxisForce t f k + axisMagneticPhase (-α) k*belowAxisForce t f k := by
  rw [hamiltonian_apply]
  unfold aboveAxisForce belowAxisForce straightPhase determinant axisMagneticPhase
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg]
  norm_num
  simp only [sub_eq_add_neg]
  ring

theorem hamiltonian_vertical_axis (α : ℝ) (t : Hoppings) (f : Plane) (k : ℤ) :
    hamiltonian α t f (0,k) =
      t.north*(f (0,k+1)+f (0,k-1)) +
      axisMagneticPhase α k*leftAxisForce t f k + axisMagneticPhase (-α) k*rightAxisForce t f k := by
  rw [hamiltonian_apply]
  unfold leftAxisForce rightAxisForce straightPhase determinant axisMagneticPhase
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg]
  norm_num
  simp only [sub_eq_add_neg]
  ring

theorem horizontal_axis_balance {α : ℝ} (hα : Irrational α) (t : Hoppings) {E : ℂ}
    (hE : E ∉ spectrum ℂ (hamiltonian α t)) {k : ℤ} (hk : k ≠ 0) :
    let f := resolvent (hamiltonian α t) E origin
    aboveAxisForce t f k = belowAxisForce t f k := by
  intro f
  have h := congrArg (fun v : Plane => v (k,0)) (reverseField_resolvent_response α t hE)
  change hamiltonian (-α) t f (k,0) = hamiltonian α t f (k,0) at h
  rw [hamiltonian_horizontal_axis,hamiltonian_horizontal_axis,neg_neg] at h
  have hz : (axisMagneticPhase α k-axisMagneticPhase (-α) k)*(aboveAxisForce t f k-belowAxisForce t f k) = 0 := by
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (axisMagneticPhase_ne_reverse hα hk)))

theorem vertical_axis_balance {α : ℝ} (hα : Irrational α) (t : Hoppings) {E : ℂ}
    (hE : E ∉ spectrum ℂ (hamiltonian α t)) {k : ℤ} (hk : k ≠ 0) :
    let f := resolvent (hamiltonian α t) E origin
    leftAxisForce t f k = rightAxisForce t f k := by
  intro f
  have h := congrArg (fun v : Plane => v (0,k)) (reverseField_resolvent_response α t hE)
  change hamiltonian (-α) t f (0,k) = hamiltonian α t f (0,k) at h
  rw [hamiltonian_vertical_axis,hamiltonian_vertical_axis,neg_neg] at h
  have hz : (axisMagneticPhase α k-axisMagneticPhase (-α) k)*(leftAxisForce t f k-rightAxisForce t f k) = 0 := by
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (axisMagneticPhase_ne_reverse hα hk)))

#print axioms horizontal_axis_balance
#print axioms vertical_axis_balance
end ExtendedHarper
