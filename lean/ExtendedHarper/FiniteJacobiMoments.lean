import ExtendedHarper.JacobiSturmCount
import ExtendedHarper.JacobiGapColumns
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Interior finite-row moments agree with the whole-line Green row.
The actual tridiagonal Sturm matrix is the matrix of the same finite
Dirichlet compression, not a different boundary convention. -/

noncomputable section
open Matrix Finset Filter Topology
open scoped BigOperators InnerProductSpace
namespace ExtendedHarper
set_option maxHeartbeats 1900000

def eastwardFiniteBond (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℕ) : ℝ :=
  ‖eastwardBond α t φ (j : ℤ)‖

def eastwardFiniteSite (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℕ) : ℝ :=
  eastwardSiteEnergy α t φ (j : ℤ)

theorem eastwardFiniteCompression_matrix (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    (N : ℕ) :
    let c := (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
    LinearMap.toMatrix c c (finiteRowCompression N (eastwardModulusRow α t φ)).toLinearMap =
      (realJacobiFiniteMatrix (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) N).map
        Complex.ofRealHom := by
  dsimp only
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (EuclideanSpace.basisFun (Fin N) ℂ).repr
    (finiteRowCompression N (eastwardModulusRow α t φ) ((EuclideanSpace.basisFun (Fin N) ℂ) j)) i = _
  rw [OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]
  rw [map_one,one_mul]
  change finiteRowCompression N (eastwardModulusRow α t φ) (PiLp.single 2 j 1) i = _
  rw [finiteRowCompression_apply,finiteRowInclusion_single,eastwardModulusRow_apply]
  simp only [Matrix.map_apply,realJacobiFiniteMatrix,Reflection.tilingMatrix,Matrix.of_apply,zero_add,
    eastwardFiniteBond,eastwardFiniteSite]
  have hs (p : ℤ) : (lp.single 2 (j.val : ℤ) (1 : ℂ) : Row) p =
      if p = (j.val : ℤ) then 1 else 0 := by
    by_cases he : p = (j.val : ℤ)
    · subst p
      rw [ite_eq_left rfl,lp.single_apply_self]
    · rw [ite_eq_right he,lp.single_apply_ne 2 _ _ he]
  simp only [hs]
  by_cases h : i.val = j.val
  · have he : i = j := Fin.ext h
    subst j
    simp [show (i.val : ℤ)-1 ≠ i.val by omega,show (i.val : ℤ)+1 ≠ i.val by omega]
  · have hi : (i.val : ℤ) ≠ (j.val : ℤ) := by exact_mod_cast h
    rw [ite_eq_right h,ite_eq_right hi]
    by_cases hu : j.val = i.val+1
    · have hplus : (i.val : ℤ)+1 = j.val := by omega
      have hminus : (i.val : ℤ)-1 ≠ j.val := by omega
      rw [ite_eq_left hu,ite_eq_left hplus,ite_eq_right hminus]
      simp
    · have hplus : (i.val : ℤ)+1 ≠ j.val := by omega
      rw [ite_eq_right hu,ite_eq_right hplus]
      by_cases hl : i.val = j.val+1
      · have hminus : (i.val : ℤ)-1 = (j.val : ℤ) := by omega
        rw [ite_eq_left hl,ite_eq_left hminus,hminus]
        simp
      · have hminus : (i.val : ℤ)-1 ≠ j.val := by omega
        rw [ite_eq_right hl,ite_eq_right hminus]
        simp

private theorem finiteRow_project_eq (N : ℕ) (v : Row)
    (hv : ∀ p : ℤ, p < 0 ∨ (N : ℤ) ≤ p → v p = 0) :
    finiteRowInclusion N ((finiteRowInclusion N).toContinuousLinearMap.adjoint v) = v := by
  ext p
  by_cases hp : p < 0 ∨ (N : ℤ) ≤ p
  · rw [finiteRowInclusion_outside _ _ hp,hv p hp]
  · have h₀ : 0 ≤ p := by omega
    have h₁ : p.toNat < N := by omega
    let q : Fin N := ⟨p.toNat,h₁⟩
    have he : (q.val : ℤ) = p := Int.toNat_of_nonneg h₀
    rw [← he,finiteRowInclusion_at,finiteRowInclusion_adjoint_apply]

theorem row_power_support {J : RowOperator} {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    (c : ℤ) (k : ℕ) {p : ℤ} (hp : p < c-(k : ℤ) ∨ c+(k : ℤ) < p) :
    (J^k) (rowSource c) p = 0 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero,one_apply_eq_self,rowSource,lp.single_apply_ne 2 _ _ (by omega : p ≠ c)]
  | succ k ih =>
    rw [pow_succ']
    change J ((J^k) (rowSource c)) p = _
    rw [hrow,ih (p := p-1) (by omega),ih (p := p) (by omega),ih (p := p+1) (by omega)]
    simp

theorem finiteRow_power_extension_of_interior (N : ℕ) {J : RowOperator} {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    (p : Fin N) (k : ℕ) (h₀ : k ≤ p.val) (h₁ : p.val+k < N) :
    finiteRowInclusion N (((finiteRowCompression N J)^k) (PiLp.single 2 p 1)) =
      (J^k) (rowSource (p.val : ℤ)) := by
  induction k with
  | zero => simp only [pow_zero,one_apply_eq_self,finiteRowInclusion_single,rowSource]
  | succ k ih =>
    rw [pow_succ',pow_succ']
    change finiteRowInclusion N (finiteRowCompression N J (((finiteRowCompression N J)^k)
      (PiLp.single 2 p 1))) = J ((J^k) (rowSource (p.val : ℤ)))
    change finiteRowInclusion N ((finiteRowInclusion N).toContinuousLinearMap.adjoint
      (J (finiteRowInclusion N (((finiteRowCompression N J)^k) (PiLp.single 2 p 1))))) = _
    rw [ih (by omega) (by omega)]
    apply finiteRow_project_eq
    intro q hq
    have hh := row_power_support hrow (p.val : ℤ) (k+1) (p := q) (by omega)
    rwa [pow_succ'] at hh

theorem finiteRow_power_diagonal_of_interior (N : ℕ) {J : RowOperator} {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    (p : Fin N) (k : ℕ) (h₀ : k ≤ p.val) (h₁ : p.val+k < N) :
    ((finiteRowCompression N J)^k) (PiLp.single 2 p 1) p =
      (J^k) (rowSource (p.val : ℤ)) (p.val : ℤ) := by
  have h := congrArg (fun v : Row => v (p.val : ℤ))
    (finiteRow_power_extension_of_interior N hrow p k h₀ h₁)
  rwa [finiteRowInclusion_at] at h

#print axioms eastwardFiniteCompression_matrix
#print axioms finiteRow_power_diagonal_of_interior
end ExtendedHarper
