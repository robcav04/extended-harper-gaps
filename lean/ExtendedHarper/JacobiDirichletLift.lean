import ExtendedHarper.JacobiStepLift
import ExtendedHarper.JacobiSturmCount

/-! The lifted Dirichlet trajectory in DFZ (3.9). The integer offsets
at the joins are precisely the finite sign-flip counts. -/

noncomputable section
open Matrix Set Filter Topology Finset
namespace ExtendedHarper
set_option maxHeartbeats 1650000

def dirichletPair (a b : ℤ → ℝ) (E : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  ![jacobiDirichletResponse (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E n,
    if n = 0 then 0 else
      jacobiDirichletResponse (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E (n-1)]

theorem dirichletPair_transfer (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    (jacobiDFZTransfer E (b n) (a ((n : ℤ)-1)) (a n)).mulVec (dirichletPair a b E n) =
      a n • dirichletPair a b E (n+1) := by
  let v := jacobiDirichletResponse (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E
  cases n with
  | zero =>
    have h : a (-1)*0+b 0*v 0+a 0*v 1 = E*v 0 := by
      dsimp only [v]
      rw [jacobiDirichletResponse,jacobiDirichletResponse]
      change a (-1)*0+b 0*1+a 0*((E-b 0)/a 0)=E*1
      field_simp [ha 0]
      ring
    simpa [dirichletPair,v] using jacobiDFZTransfer_recurrence E (b 0) (a (-1)) (a 0) (v 0) 0 (v 1) h
  | succ n =>
    have h : a ((n : ℤ)+1-1)*v n+b ((n : ℤ)+1)*v (n+1)+a ((n : ℤ)+1)*v (n+2) = E*v (n+1) := by
      have hh : v (n+2) = ((E-b ((n : ℤ)+1))*v (n+1)-a n*v n)/a ((n : ℤ)+1) := by
        unfold v
        rw [jacobiDirichletResponse]
        push_cast
        rfl
      rw [hh,add_sub_cancel_right, ← mul_div_assoc,mul_div_cancel_left₀ _ (ha _)]
      ring
    simpa [dirichletPair,v,Nat.succ_eq_add_one] using
      jacobiDFZTransfer_recurrence E (b ((n : ℤ)+1)) (a ((n : ℤ)+1-1)) (a ((n : ℤ)+1))
        (v (n+1)) (v n) (v (n+2)) h

def dirichletLiftOffset (a b : ℤ → ℝ) (E : ℝ) (n : ℕ) : ℤ :=
  ∑ j ∈ range n, ⌊principalProjectiveAngle (dirichletPair a b E j)+1/2⌋

def dirichletLiftStep (a b : ℤ → ℝ) (E : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (dirichletLiftOffset a b E n : ℝ) +
    jacobiStepLift E (b n) (a ((n : ℤ)-1)) (a n) (dirichletPair a b E n) u

def dirichletGlobalLift (a b : ℤ → ℝ) (E : ℝ) (u : ℝ) : ℝ :=
  dirichletLiftStep a b E ⌊u⌋₊ (u-(⌊u⌋₊ : ℝ))

end ExtendedHarper
