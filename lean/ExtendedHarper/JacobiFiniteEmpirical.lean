import ExtendedHarper.FiniteJacobiMoments
import ExtendedHarper.FiniteMinMax
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! The finite Dirichlet empirical eigenvalues: the real Sturm matrix
and the actual complex row compression have the same multiplicities. -/

noncomputable section
open Matrix Finset Set Filter Topology
open scoped BigOperators
namespace ExtendedHarper
set_option maxHeartbeats 1800000

theorem finrank_finiteRowSpace (N : ℕ) : Module.finrank ℂ (FiniteRowSpace N) = N := by
  rw [finrank_euclideanSpace]
  simp

def compressedRowEigenvalues (N : ℕ) (J : RowOperator) (hJ : IsSelfAdjoint J) : Fin N → ℝ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (finiteRowCompression_selfAdjoint N hJ)).eigenvalues (finrank_finiteRowSpace N)

theorem finiteRowCompression_sub_le (N : ℕ) (J K : RowOperator) :
    ‖finiteRowCompression N J-finiteRowCompression N K‖ ≤ ‖J-K‖ := by
  have he : finiteRowCompression N J-finiteRowCompression N K = finiteRowCompression N (J-K) := by
    unfold finiteRowCompression
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  rw [he]
  exact finiteRowCompression_norm_le N (J-K)

theorem compressedRowEigenvalues_sub_le (N : ℕ) {J K : RowOperator}
    (hJ : IsSelfAdjoint J) (hK : IsSelfAdjoint K) (i : Fin N) :
    |compressedRowEigenvalues N J hJ i-compressedRowEigenvalues N K hK i| ≤ ‖J-K‖ :=
  (ordered_eigenvalue_abs_sub_le (finrank_finiteRowSpace N)
    (finiteRowCompression N J) (finiteRowCompression N K)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (finiteRowCompression_selfAdjoint N hJ))
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (finiteRowCompression_selfAdjoint N hK)) i).trans
      (finiteRowCompression_sub_le N J K)

theorem compressedRowEigenvalues_abs_le (N : ℕ) {J : RowOperator}
    (hJ : IsSelfAdjoint J) (i : Fin N) : |compressedRowEigenvalues N J hJ i| ≤ ‖J‖ := by
  let A := finiteRowCompression N J
  let hA := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (finiteRowCompression_selfAdjoint N hJ)
  let v := hA.eigenvectorBasis (finrank_finiteRowSpace N) i
  have hv : ‖v‖ = 1 := (hA.eigenvectorBasis (finrank_finiteRowSpace N)).orthonormal.1 i
  have he : A v = ((compressedRowEigenvalues N J hJ i : ℝ) : ℂ) • v :=
    hA.apply_eigenvectorBasis (finrank_finiteRowSpace N) i
  have hh := A.le_opNorm v
  rw [he,norm_smul,hv,mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh.trans (finiteRowCompression_norm_le N J)

def eastwardCompressedEigenvalues (α : ℝ) (t : Hoppings) (N : ℕ) (φ : AddCircle PhasePeriod) :
    Fin N → ℝ :=
  compressedRowEigenvalues N (eastwardModulusRow α t φ) (eastwardModulusRow_selfAdjoint α t φ)

theorem continuous_eastwardCompressedEigenvalues (α : ℝ) (t : Hoppings) (N : ℕ) (i : Fin N) :
    Continuous (fun φ => eastwardCompressedEigenvalues α t N φ i) := by
  apply continuous_iff_continuousAt.mpr
  intro φ
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Tendsto (fun ψ => eastwardModulusRow α t ψ) (𝓝 φ) (𝓝 (eastwardModulusRow α t φ)) :=
    (eastwardModulusRow_continuous α t).continuousAt
  refine squeeze_zero (fun _ => dist_nonneg) (fun ψ => ?_)
    (tendsto_iff_dist_tendsto_zero.mp hc)
  rw [Real.dist_eq,dist_eq_norm]
  exact compressedRowEigenvalues_sub_le N (eastwardModulusRow_selfAdjoint α t ψ)
    (eastwardModulusRow_selfAdjoint α t φ) i

theorem eastwardCompressedEigenvalues_multiset (α : ℝ) (t : Hoppings) (N : ℕ) (φ : AddCircle PhasePeriod) :
    Multiset.map (eastwardCompressedEigenvalues α t N φ) (Finset.univ : Finset (Fin N)).val =
      Multiset.map (jacobiFiniteEigenvalues (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) N)
        (Finset.univ : Finset (Fin N)).val := by
  let J := eastwardModulusRow α t φ
  let A := finiteRowCompression N J
  let hA := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (finiteRowCompression_selfAdjoint N (eastwardModulusRow_selfAdjoint α t φ))
  let a := eastwardFiniteBond α t φ
  let b := eastwardFiniteSite α t φ
  let M := realJacobiFiniteMatrix a b N
  let hM := realJacobiFiniteMatrix_isHermitian a b N
  have hchar : A.toLinearMap.charpoly = M.charpoly.map Complex.ofRealHom := by
    rw [← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun (Fin N) ℂ).toBasis]
    exact (congrArg Matrix.charpoly (eastwardFiniteCompression_matrix α t φ N)).trans
      (Matrix.charpoly_map M Complex.ofRealHom)
  have hroots := congrArg Polynomial.roots hchar
  rw [hA.roots_charpoly_eq_eigenvalues (finrank_finiteRowSpace N),
    hM.splits_charpoly.roots_map_of_injective Complex.ofReal_injective,
    hM.roots_charpoly_eq_eigenvalues] at hroots
  have hr := congrArg (Multiset.map Complex.re) hroots
  simpa [Multiset.map_map,Function.comp_def,eastwardCompressedEigenvalues,compressedRowEigenvalues,
    jacobiFiniteEigenvalues,hA,hM,J,a,b] using hr

#print axioms eastwardCompressedEigenvalues_multiset
end ExtendedHarper
