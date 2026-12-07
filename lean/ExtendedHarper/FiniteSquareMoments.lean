import ExtendedHarper.FiniteSquareOperator
import ExtendedHarper.FiniteMinMax
import ExtendedHarper.FiniteSpectralTrace

/-! Identify the finite-volume power trace with the moment of the empirical
eigenvalue distribution, so the estimate is for the same finite operator to
which the ordered eigenvalue bound applies. -/

noncomputable section

namespace ExtendedHarper

open Filter Topology
open scoped BigOperators

theorem finrank_squareSpace (L : ℕ) : Module.finrank ℂ (SquareSpace L) = L^2 := by
  rw [finrank_euclideanSpace]
  simp

def squareEigenvalue (L : ℕ) {H : PlaneOperator} (hs : IsSelfAdjoint H) : Fin (L^2) → ℝ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (finiteSquareOperator_selfAdjoint L hs)).eigenvalues (finrank_squareSpace L)

theorem sum_squareEigenvalue_pow (L : ℕ) {H : PlaneOperator} (hs : IsSelfAdjoint H) (k : ℕ) :
    (∑ i : Fin (L^2), ((squareEigenvalue L hs i : ℝ) : ℂ)^k) =
      ∑ p ∈ squareSites L, ((squareCompression L H)^k) (siteVector p) p := by
  classical
  have h := sum_eigenvalues_pow_eq_diagonal (finiteSquareOperator L H)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (finiteSquareOperator_selfAdjoint L hs)) (finrank_squareSpace L) k
  change (∑ i : Fin (L^2), (squareEigenvalue L hs i : ℂ)^k) = _ at h
  rw [h]
  simp_rw [finiteSquareOperator_pow_diagonal]
  exact Finset.sum_coe_sort (squareSites L)
    (fun p : Site => ((squareCompression L H)^k) (siteVector p) p)

/-- Empirical eigenvalue moments converge to the true magnetic trace of powers. -/
theorem tendsto_squareEigenvalue_pow_average (α : ℝ) (t : Hoppings) (k : ℕ) :
    let H := hamiltonian α t
    let hs := hamiltonian_selfAdjoint α t
    Tendsto (fun L : ℕ => (∑ i : Fin (L^2), ((squareEigenvalue L hs i : ℝ) : ℂ)^k) / (L^2 : ℂ))
      atTop (𝓝 (originTrace (H^k))) := by
  simpa only [sum_squareEigenvalue_pow] using tendsto_square_power_diagonal_average α t k

end ExtendedHarper
