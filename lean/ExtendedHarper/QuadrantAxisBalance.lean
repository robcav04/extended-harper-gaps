import Mathlib.NumberTheory.Real.Irrational
import ExtendedHarper.ReverseFieldResponse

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

end ExtendedHarper
