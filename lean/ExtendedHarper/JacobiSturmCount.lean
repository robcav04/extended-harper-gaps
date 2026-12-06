import ExtendedHarper.JacobiSturmLDL
import Mathlib.Analysis.Matrix.Spectrum

/-! Finite Sturm count at a nonzero-minor energy. We compare the LDL
and the spectral diagonalizations by the same quadratic signature. -/

noncomputable section
open Matrix Set Finset
namespace ExtendedHarper
set_option maxHeartbeats 1700000

private theorem gram_equiv_weightedSquares {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (hL : IsUnit L.det) (d : ι → ℝ) :
    QuadraticMap.Equivalent (L*diagonal d*Lᵀ).toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ d) := by
  have hLT : IsUnit Lᵀ.det := by rwa [Matrix.det_transpose]
  let e := Lᵀ.toLinearEquiv' (Matrix.invertibleOfIsUnitDet _ hLT)
  refine ⟨⟨e,fun x => ?_⟩⟩
  have he : e x = Lᵀ.mulVec x := by
    change (e : Module.End ℝ (ι → ℝ)) x = _
    rw [Matrix.toLinearEquiv'_apply,Matrix.toLin'_apply']
    rfl
  change QuadraticMap.weightedSumSquares ℝ d (e x) = (L*diagonal d*Lᵀ).toQuadraticForm' x
  simp only [Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply']
  have hv := Matrix.vecMul_transpose Lᵀ x
  rw [Matrix.transpose_transpose] at hv
  rw [he,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    hv,QuadraticMap.weightedSumSquares_apply]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  simp only [Pi.mul_apply,smul_eq_mul]
  ring

theorem realJacobiFiniteMatrix_isHermitian (a b : ℕ → ℝ) (N : ℕ) :
    (realJacobiFiniteMatrix a b N).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp only [realJacobiFiniteMatrix,Reflection.tilingMatrix,Matrix.conjTranspose_apply,
    star_trivial,Matrix.of_apply,zero_add]
  by_cases h : i.val = j.val
  · rw [ite_eq_left h,ite_eq_left h.symm,h]
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    by_cases h₁ : i.val = j.val+1
    · have h₂ : j.val ≠ i.val+1 := by omega
      rw [ite_eq_left h₁,ite_eq_right h₂,ite_eq_left h₁]
    · by_cases h₂ : j.val = i.val+1
      · rw [ite_eq_right h₁,ite_eq_left h₂,ite_eq_left h₂]
      · rw [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₂,ite_eq_right h₁]

def jacobiFiniteEigenvalues (a b : ℕ → ℝ) (N : ℕ) : Fin N → ℝ :=
  (realJacobiFiniteMatrix_isHermitian a b N).eigenvalues

private theorem finiteJacobi_eigenvalue_signature (a b : ℕ → ℝ) (E : ℝ) (N : ℕ) :
    sigNeg (diagonal (fun _ : Fin N => E)-realJacobiFiniteMatrix a b N).toQuadraticForm' =
      {i : Fin N | E < jacobiFiniteEigenvalues a b N i}.ncard := by
  let A := realJacobiFiniteMatrix a b N
  let hA := realJacobiFiniteMatrix_isHermitian a b N
  let U : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary
  have hU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp (Unitary.isUnit_coe (U := hA.eigenvectorUnitary))
  have ht : star U = Uᵀ := by ext i j; rfl
  have hstar : U*Uᵀ = 1 := by
    rw [← ht]
    exact Unitary.mul_star_self_of_mem (SetLike.coe_mem hA.eigenvectorUnitary)
  let d := jacobiFiniteEigenvalues a b N
  have hdiag : A = U*diagonal d*Uᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    change A = U*diagonal d*star U at h
    exact ht ▸ h
  have he : diagonal (fun _ : Fin N => E)-A = U*diagonal (fun i => E-d i)*Uᵀ := by
    have hd : diagonal (fun i : Fin N => E-d i) = diagonal (fun _ : Fin N => E)-diagonal d := by
      ext i j
      by_cases hh : i = j <;> simp [hh]
    rw [hd,mul_sub,sub_mul,← hdiag]
    have hscalar : diagonal (fun _ : Fin N => E) = E • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j
      by_cases hh : i = j <;> simp [hh]
    rw [hscalar,mul_smul_comm,mul_one,smul_mul_assoc,hstar]
  rw [he,QuadraticForm.sigNeg_of_equiv_weightedSumSquares (gram_equiv_weightedSquares U hU _)]
  congr 1
  ext i
  change E-d i < 0 ↔ E < d i
  exact sub_neg

/-- Sturm oscillation at an energy where all leading minors are nonzero:
the number of eigenvalues above the energy equals the sign-flip count
of the central Dirichlet recurrence (u(-1),u(0))=(0,1). -/
theorem jacobiFinite_sturm_count (a b : ℕ → ℝ) (E : ℝ) (N : ℕ)
    (ha : ∀ j, 0 < a j) (h : ∀ n, jacobiLeadingMinor a b E n ≠ 0) :
    {i : Fin N | E < jacobiFiniteEigenvalues a b N i}.ncard =
      {i : Fin N |
        (jacobiDirichletResponse a b E (i.val+1) < 0 ∧ 0 < jacobiDirichletResponse a b E i.val) ∨
        (0 < jacobiDirichletResponse a b E (i.val+1) ∧ jacobiDirichletResponse a b E i.val < 0)}.ncard := by
  rw [← finiteJacobi_eigenvalue_signature,jacobiFinite_LDL a b E h]
  let L := jacobiBidiagonal (fun n => -a n/jacobiPivot a b E n) N
  have hd : IsUnit L.det := by unfold L; rw [jacobiBidiagonal_det]; exact isUnit_one
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares (gram_equiv_weightedSquares L hd _)]
  congr 1
  ext i
  exact jacobiPivot_negative_iff a b E ha i.val

#print axioms jacobiFinite_sturm_count
end ExtendedHarper
