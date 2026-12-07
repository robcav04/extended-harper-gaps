import ExtendedHarper.JacobiSturmCount

/-! Finite-volume splitting at zero bonds, with exact multiplicities and no
assumption on the energy or on the nonzero bonds. -/

noncomputable section
namespace ExtendedHarper
open Matrix Set

/-- Translate the indexing origin of a Jacobi coefficient array. -/
def jacobiCutShift (N : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  fun j => a (N+j)

/-- Reindexing the finite row by the direct sum of its two consecutive ranges
makes a zero joining bond an exact block diagonal. -/
theorem realJacobiFiniteMatrix_reindex_cut (a b : ℕ → ℝ) {N M : ℕ}
    (hcut : a (N-1) = 0) :
    Matrix.reindex (finSumFinEquiv (m := N) (n := M)).symm finSumFinEquiv.symm
        (realJacobiFiniteMatrix a b (N+M)) =
      Matrix.fromBlocks (realJacobiFiniteMatrix a b N) 0 0
        (realJacobiFiniteMatrix (jacobiCutShift N a) (jacobiCutShift N b) M) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rcases i with i | i <;> rcases j with j | j
  · simp [finSumFinEquiv_apply_left, realJacobiFiniteMatrix, Reflection.tilingMatrix]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, realJacobiFiniteMatrix, Reflection.tilingMatrix, Matrix.of_apply,
      Fin.val_castAdd, Fin.val_natAdd, zero_add]
    have hi := i.isLt
    have hne : i.val ≠ N+j.val := by omega
    have hne' : i.val ≠ N+j.val+1 := by omega
    by_cases h : N+j.val = i.val+1
    · have hj : i.val = N-1 := by omega
      rw [ite_eq_right hne, ite_eq_left h, hj, hcut]
    · simp [hne,hne',h]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, realJacobiFiniteMatrix, Reflection.tilingMatrix, Matrix.of_apply,
      Fin.val_castAdd, Fin.val_natAdd, zero_add]
    have hj := j.isLt
    have hne : N+i.val ≠ j.val := by omega
    have hne' : j.val ≠ N+i.val+1 := by omega
    by_cases h : N+i.val = j.val+1
    · have hj' : j.val = N-1 := by omega
      rw [ite_eq_right hne, ite_eq_right hne', ite_eq_left h, hj', hcut]
    · simp [hne,hne',h]
  · simp [finSumFinEquiv_apply_right, realJacobiFiniteMatrix, Reflection.tilingMatrix,
      jacobiCutShift, Nat.add_assoc]

theorem realJacobiFiniteMatrix_charpoly_cut (a b : ℕ → ℝ) {N M : ℕ}
    (hcut : a (N-1) = 0) :
    (realJacobiFiniteMatrix a b (N+M)).charpoly =
      (realJacobiFiniteMatrix a b N).charpoly *
        (realJacobiFiniteMatrix (jacobiCutShift N a) (jacobiCutShift N b) M).charpoly := by
  rw [← Matrix.charpoly_reindex (finSumFinEquiv (m := N) (n := M)).symm,
    realJacobiFiniteMatrix_reindex_cut a b hcut, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Equality of multisets, rather than just equality of the supports of the
spectra: degeneracies in either block and between the blocks are retained. -/
theorem realJacobiFiniteMatrix_roots_cut (a b : ℕ → ℝ) {N M : ℕ}
    (hcut : a (N-1) = 0) :
    (realJacobiFiniteMatrix a b (N+M)).charpoly.roots =
      (realJacobiFiniteMatrix a b N).charpoly.roots +
        (realJacobiFiniteMatrix (jacobiCutShift N a) (jacobiCutShift N b) M).charpoly.roots := by
  rw [realJacobiFiniteMatrix_charpoly_cut a b hcut,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero)]

private theorem jacobi_roots_filter_card (a b : ℕ → ℝ) (N : ℕ) (E : ℝ) :
    ((realJacobiFiniteMatrix a b N).charpoly.roots.filter (fun x => E < x)).card =
      {i : Fin N | E < jacobiFiniteEigenvalues a b N i}.ncard := by
  classical
  rw [(realJacobiFiniteMatrix_isHermitian a b N).roots_charpoly_eq_eigenvalues,
    Multiset.filter_map, Multiset.card_map]
  change (Finset.univ.filter (fun i : Fin N => E < jacobiFiniteEigenvalues a b N i)).card =
    {i : Fin N | E < jacobiFiniteEigenvalues a b N i}.ncard
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- The number of eigenvalues strictly above any energy is additive at a cut.
The count includes repetitions, even when an eigenvalue is shared by the two
blocks; eigenvalues equal to the threshold are consistently excluded. -/
theorem jacobiFinite_eigenvalue_count_cut (a b : ℕ → ℝ) {N M : ℕ} (E : ℝ)
    (hcut : a (N-1) = 0) :
    {i : Fin (N+M) | E < jacobiFiniteEigenvalues a b (N+M) i}.ncard =
      {i : Fin N | E < jacobiFiniteEigenvalues a b N i}.ncard +
      {i : Fin M | E < jacobiFiniteEigenvalues (jacobiCutShift N a) (jacobiCutShift N b) M i}.ncard := by
  simp only [← jacobi_roots_filter_card]
  rw [realJacobiFiniteMatrix_roots_cut a b hcut, Multiset.filter_add, Multiset.card_add]

end ExtendedHarper
