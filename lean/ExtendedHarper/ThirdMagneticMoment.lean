import ExtendedHarper.MagneticTrace

/-! Manuscript §2.1: only closed three-hop walks contribute, each using one
east–west, one north–south, and one diagonal bond. The two senses of each
triangle contribute conjugate phases. -/

noncomputable section
open scoped BigOperators InnerProductSpace
namespace ExtendedHarper

private def thirdHop : Fin 8 → Site :=
  ![(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1),(1,1),(-1,-1)]

private def thirdWeight (t : Hoppings) : Fin 8 → ℂ :=
  ![↑t.east,↑t.east,↑t.north,↑t.north,↑t.southeast,↑t.southeast,↑t.northeast,↑t.northeast]

private def thirdClosed (q : Fin 8 × Fin 8 × Fin 8) : Prop :=
  thirdHop q.1 + thirdHop q.2.1 + thirdHop q.2.2 = 0

private instance : DecidablePred thirdClosed := fun q => inferInstanceAs
  (Decidable (thirdHop q.1 + thirdHop q.2.1 + thirdHop q.2.2 = 0))

private theorem hamiltonian_eq_thirdHop_sum (α : ℝ) (t : Hoppings) :
    hamiltonian α t = ∑ i, thirdWeight t i • magneticHop α (thirdHop i) := by
  simp only [hamiltonian, pairedHop, magneticHop_adjoint, smul_add, thirdWeight, thirdHop,
    Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_unique,
    Finset.sum_singleton, Fin.default_eq_zero]
  simp only [Prod.neg_mk,neg_zero]
  abel

private theorem thirdHopTrace (α : ℝ) (u v w : Site) :
    originTrace (magneticHop α u * magneticHop α v * magneticHop α w) =
      if u+v+w = 0 then straightPhase α v u else 0 := by
  rw [magneticHop_mul,smul_mul_assoc,magneticHop_mul,map_smul,map_smul,originTrace_hop]
  by_cases h : u+v+w = 0
  · have hw : w = -(u+v) := eq_neg_of_add_eq_zero_right h
    have hd : determinant (u+v) w = 0 := by
      rw [hw]
      simp only [determinant, Prod.fst_neg, Prod.snd_neg]
      ring
    simp [h,straightPhase,hd]
  · simp [h]

private def thirdTriangleTable : Finset (Fin 8 × Fin 8 × Fin 8) :=
  {(0,5,3),(1,4,2),(2,1,4),(3,0,5),(4,2,1),(5,3,0),
   (0,3,5),(1,2,4),(2,4,1),(3,5,0),(4,1,2),(5,0,3),
   (0,2,7),(1,3,6),(2,7,0),(3,6,1),(6,1,3),(7,0,2),
   (0,7,2),(1,6,3),(2,0,7),(3,1,6),(6,3,1),(7,2,0)}

private theorem thirdTriangleTable_exact :
    (Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8)).filter thirdClosed =
      thirdTriangleTable := by
  decide +kernel


private theorem originTrace_thirdHop_sum (α : ℝ) (t : Hoppings) :
    originTrace ((hamiltonian α t)^3) =
      ∑ q ∈ thirdTriangleTable,
        thirdWeight t q.1 * thirdWeight t q.2.1 * thirdWeight t q.2.2 *
          straightPhase α (thirdHop q.2.1) (thirdHop q.1) := by
  classical
  rw [← thirdTriangleTable_exact, Finset.sum_filter]
  let F (i : Fin 8) := thirdWeight t i • magneticHop α (thirdHop i)
  have h₁ : (∑ i, F i) * (∑ j, F j) = ∑ i, ∑ j, F i * F j := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  have h₂ : (hamiltonian α t)^3 = ∑ i, ∑ j, ∑ k, F i * F j * F k := by
    rw [hamiltonian_eq_thirdHop_sum]
    change (∑ i, F i)^3 = _
    rw [pow_succ, pow_two, h₁]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [h₂]
  simp only [map_sum,F,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,
    thirdHopTrace, Fintype.sum_prod_type, thirdClosed]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp_all <;> ring

private theorem thirdTriangleTable_total (α : ℝ) (t : Hoppings) :
    (∑ q ∈ thirdTriangleTable,
        thirdWeight t q.1 * thirdWeight t q.2.1 * thirdWeight t q.2.2 *
          straightPhase α (thirdHop q.2.1) (thirdHop q.1)) =
      6 * (t.east : ℂ) * t.north * (t.southeast + t.northeast) *
        (Complex.exp ((Real.pi : ℂ) * α * Complex.I) +
         Complex.exp (-(((Real.pi : ℂ) * α) * Complex.I))) := by
  norm_num [thirdTriangleTable,Finset.sum_insert,thirdHop,thirdWeight,straightPhase,determinant]
  ring

/-- Manuscript (2.1) following the Hamiltonian definition: every closed
three-hop return contributes one axial pair and one diagonal strength, and
each oriented phase occurs six times for each diagonal. -/
theorem originTrace_hamiltonian_cube (α : ℝ) (t : Hoppings) :
    originTrace ((hamiltonian α t)^3) =
      (12 * t.east * t.north * (t.southeast + t.northeast) * Real.cos (Real.pi * α) : ℝ) := by
  rw [originTrace_thirdHop_sum,thirdTriangleTable_total]
  have h (x : ℂ) : Complex.exp (x*Complex.I) + Complex.exp (-(x*Complex.I)) = 2*Complex.cos x := by
    rw [← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    ring
  rw [h]
  push_cast
  ring

/-- Lean writes the source in the first slot of its inner product, in
accordance with its convention of linearity in the second slot. -/
theorem hamiltonian_third_site_moment (α : ℝ) (t : Hoppings) :
    inner ℂ origin (((hamiltonian α t)^3) origin) =
      (12 * t.east * t.north * (t.southeast + t.northeast) * Real.cos (Real.pi * α) : ℝ) := by
  rw [← originTrace_hamiltonian_cube]
  simp [origin,lp.inner_single_left]

#print axioms originTrace_hamiltonian_cube
#print axioms hamiltonian_third_site_moment
end ExtendedHarper
