import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Trace

/-! Finite spectral moments computed by taking the trace in two bases:
the eigenbasis and the standard Euclidean basis. -/

noncomputable section

namespace ExtendedHarper

open scoped BigOperators InnerProductSpace

private theorem trace_eq_basis_diagonal {X : Type*} [AddCommGroup X] [Module ℂ X]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ X) (A : X →ₗ[ℂ] X) :
    LinearMap.trace ℂ X A = ∑ i, b.repr (A (b i)) i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- Sum of eigenvalue powers equals the standard-basis diagonal sum of the same power.
The rank equality indexes eigenvalues independently of the coordinate labels. -/
theorem sum_eigenvalues_pow_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hA : A.IsSymmetric)
    (h : Module.finrank ℂ (EuclideanSpace ℂ ι) = n) (k : ℕ) :
    (∑ i : Fin n, (hA.eigenvalues h i : ℂ)^k) =
      ∑ p : ι, ((A^k) (PiLp.single 2 p 1)) p := by
  classical
  let b := hA.eigenvectorBasis h
  let c := EuclideanSpace.basisFun ι ℂ
  have heig (i : Fin n) : A (b i) = (hA.eigenvalues h i : ℂ) • b i :=
    hA.apply_eigenvectorBasis h i
  have hp (i : Fin n) : (A^k) (b i) = ((hA.eigenvalues h i : ℂ)^k) • b i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' A]
      change A ((A^k) (b i)) = _
      rw [ih, map_smul, heig, smul_smul]
      exact congrArg (fun z : ℂ => z • b i) (pow_succ _ _).symm
  have h₁ : LinearMap.trace ℂ (EuclideanSpace ℂ ι) (A^k).toLinearMap =
      ∑ i : Fin n, (hA.eigenvalues h i : ℂ)^k := by
    rw [trace_eq_basis_diagonal b.toBasis]
    apply Finset.sum_congr rfl
    intro i _
    change b.toBasis.repr ((A^k) (b i)) i = _
    simp [hp i]
  have h₂ : LinearMap.trace ℂ (EuclideanSpace ℂ ι) (A^k).toLinearMap =
      ∑ p : ι, ((A^k) (PiLp.single 2 p 1)) p := by
    rw [trace_eq_basis_diagonal c.toBasis]
    apply Finset.sum_congr rfl
    intro p _
    change c.toBasis.repr ((A^k) (c p)) p = _
    rw [show c.toBasis.repr ((A^k) (c p)) p = c.repr ((A^k) (c p)) p from rfl,
      OrthonormalBasis.repr_apply_apply]
    rw [show c p = EuclideanSpace.single p 1 from EuclideanSpace.basisFun_apply _ _ _]
    change inner ℂ (EuclideanSpace.single p 1) ((A^k) (PiLp.single 2 p 1)) = _
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [← h₁, h₂]

end ExtendedHarper
