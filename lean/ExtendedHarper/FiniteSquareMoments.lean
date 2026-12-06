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

theorem squareEigenvalue_antitone (L : ℕ) {H : PlaneOperator} (hs : IsSelfAdjoint H) :
    Antitone (squareEigenvalue L hs) :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ _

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

#print axioms tendsto_squareEigenvalue_pow_average


/-- The manuscript's norm comparison on one and the same finite square. -/
theorem squareEigenvalue_abs_sub_le (L : ℕ) {H K : PlaneOperator}
    (hsH : IsSelfAdjoint H) (hsK : IsSelfAdjoint K) (i : Fin (L^2)) :
    |squareEigenvalue L hsH i - squareEigenvalue L hsK i| ≤ ‖H-K‖ := by
  exact (ordered_eigenvalue_abs_sub_le (finrank_squareSpace L)
      (finiteSquareOperator L H) (finiteSquareOperator L K)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (finiteSquareOperator_selfAdjoint L hsH))
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (finiteSquareOperator_selfAdjoint L hsK)) i).trans
    (norm_finiteSquareOperator_sub_le L H K)

/-- Closed finite-volume count, with eigenvalues counted with multiplicity. -/
def finiteSquareCount (L : ℕ) {H : PlaneOperator} (hs : IsSelfAdjoint H) (E : ℝ) : ℝ :=
  (Finset.univ.filter fun i => squareEigenvalue L hs i ≤ E).card / (L^2 : ℝ)

theorem finiteSquareCount_le_shift (L : ℕ) {H K : PlaneOperator}
    (hsH : IsSelfAdjoint H) (hsK : IsSelfAdjoint K) (E : ℝ) :
    finiteSquareCount L hsH E ≤ finiteSquareCount L hsK (E + ‖H-K‖) := by
  unfold finiteSquareCount
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  have hH := (Finset.mem_filter.mp hi).2
  have hK := (abs_le.mp (squareEigenvalue_abs_sub_le L hsH hsK i)).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩

#print axioms finiteSquareCount_le_shift

end ExtendedHarper
