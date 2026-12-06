import ExtendedHarper.JacobiLabelModulus
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-! Finite Dirichlet restrictions of the row to [0,N), for the
oscillation and finite-volume density-of-states comparison in DFZ. -/

noncomputable section
open scoped BigOperators InnerProductSpace
namespace ExtendedHarper

abbrev FiniteRowSpace (N : ℕ) := EuclideanSpace ℂ (Fin N)

private def insertFiniteRowSite (N : ℕ) (p : Fin N) : ℂ →ₗᵢ[ℂ] Row where
  __ := (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 (p.val : ℤ)).toLinearMap
  norm_map' x := by
    change ‖(lp.single 2 (p.val : ℤ) x : Row)‖ = ‖x‖
    exact lp.norm_single (E := fun _ : ℤ => ℂ) (p := 2) (by norm_num) (p.val : ℤ) x

private theorem insertFiniteRowSite_orthogonal (N : ℕ) :
    OrthogonalFamily ℂ (fun _ : Fin N => ℂ) (insertFiniteRowSite N) := by
  intro i j hij x y
  change inner ℂ (lp.single 2 (i.val : ℤ) x : Row) (lp.single 2 (j.val : ℤ) y) = 0
  have hh : (i.val : ℤ) ≠ j.val := by
    intro h
    exact hij (Fin.ext (by exact_mod_cast h))
  rw [lp.inner_single_left,lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 (j.val : ℤ) y hh]
  simp

def finiteRowInclusion (N : ℕ) : FiniteRowSpace N →ₗᵢ[ℂ] Row :=
  (insertFiniteRowSite_orthogonal N).linearIsometry.comp
    (lpPiLpₗᵢ (p := 2) (fun _ : Fin N => ℂ) ℂ).symm.toLinearIsometry

theorem finiteRowInclusion_apply_sum (N : ℕ) (x : FiniteRowSpace N) :
    finiteRowInclusion N x = ∑ p : Fin N, (lp.single 2 (p.val : ℤ) (x p) : Row) := by
  change (insertFiniteRowSite_orthogonal N).linearIsometry
    ((lpPiLpₗᵢ (p := 2) (fun _ : Fin N => ℂ) ℂ).symm x) = _
  rw [OrthogonalFamily.linearIsometry_apply,tsum_fintype]
  rfl

def finiteRowCompression (N : ℕ) (J : RowOperator) :
    FiniteRowSpace N →L[ℂ] FiniteRowSpace N :=
  let I := (finiteRowInclusion N).toContinuousLinearMap
  I.adjoint ∘L J ∘L I

theorem finiteRowCompression_selfAdjoint (N : ℕ) {J : RowOperator} (hJ : IsSelfAdjoint J) :
    IsSelfAdjoint (finiteRowCompression N J) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp [finiteRowCompression,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hJ,ContinuousLinearMap.comp_assoc]

#print axioms finiteRowCompression_selfAdjoint

theorem finiteRowInclusion_at (N : ℕ) (x : FiniteRowSpace N) (p : Fin N) :
    finiteRowInclusion N x (p.val : ℤ) = x p := by
  classical
  rw [finiteRowInclusion_apply_sum,lp.coeFn_sum,Finset.sum_apply,Finset.sum_eq_single p]
  · exact lp.single_apply_self 2 _ _
  · intro j _ hj
    apply lp.single_apply_ne
    intro he
    exact hj (Fin.ext (by exact_mod_cast he.symm))
  · simp

theorem finiteRowInclusion_outside (N : ℕ) (x : FiniteRowSpace N) {p : ℤ}
    (hp : p < 0 ∨ (N : ℤ) ≤ p) : finiteRowInclusion N x p = 0 := by
  rw [finiteRowInclusion_apply_sum,lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  apply lp.single_apply_ne
  have hj := j.isLt
  omega

theorem finiteRowInclusion_single (N : ℕ) (p : Fin N) :
    finiteRowInclusion N (PiLp.single 2 p 1) = lp.single 2 (p.val : ℤ) 1 := by
  rw [finiteRowInclusion_apply_sum,Finset.sum_eq_single p]
  · simp
  · intro j _ hj
    simp [PiLp.single_apply,hj]
  · simp

theorem finiteRowInclusion_adjoint_apply (N : ℕ) (v : Row) (p : Fin N) :
    (finiteRowInclusion N).toContinuousLinearMap.adjoint v p = v (p.val : ℤ) := by
  have h := ContinuousLinearMap.adjoint_inner_right (finiteRowInclusion N).toContinuousLinearMap
    (PiLp.single 2 p 1) v
  rw [EuclideanSpace.inner_single_left] at h
  change star (1 : ℂ) * ((finiteRowInclusion N).toContinuousLinearMap.adjoint v p) =
    inner ℂ (finiteRowInclusion N (PiLp.single 2 p 1)) v at h
  rw [finiteRowInclusion_single,lp.inner_single_left] at h
  simpa using h

theorem finiteRowCompression_apply (N : ℕ) (J : RowOperator) (x : FiniteRowSpace N) (p : Fin N) :
    finiteRowCompression N J x p = J (finiteRowInclusion N x) (p.val : ℤ) :=
  finiteRowInclusion_adjoint_apply N (J (finiteRowInclusion N x)) p

#print axioms finiteRowCompression_apply

theorem finiteRowCompression_norm_le (N : ℕ) (J : RowOperator) :
    ‖finiteRowCompression N J‖ ≤ ‖J‖ := by
  let I := (finiteRowInclusion N).toContinuousLinearMap
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro f
    simp [I]
  have hIa : ‖I.adjoint‖ ≤ 1 := by simpa using hI
  change ‖I.adjoint.comp (J.comp I)‖ ≤ ‖J‖
  calc
    _ ≤ ‖I.adjoint‖*‖J.comp I‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖I.adjoint‖*(‖J‖*‖I‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1*(‖J‖*1) := by gcongr
    _ = _ := by ring

#print axioms finiteRowCompression_norm_le
end ExtendedHarper
