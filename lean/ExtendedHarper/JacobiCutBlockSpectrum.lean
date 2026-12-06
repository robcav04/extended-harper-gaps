import ExtendedHarper.JacobiSturmCount

/-! A finite block cut off at both ends has its actual finite spectrum in the
spectrum of the full Jacobi row. -/

noncomputable section
namespace ExtendedHarper
open Matrix
open scoped BigOperators InnerProductSpace

/-- The matrix of the compression is exactly the real Dirichlet Jacobi matrix,
viewed over the complex scalars. -/
theorem realJacobiFiniteCompression_matrix {J : RowOperator} {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n : ℤ,
      J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    (N : ℕ) :
    let c := (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
    LinearMap.toMatrix c c (finiteRowCompression N J).toLinearMap =
      (realJacobiFiniteMatrix (fun n : ℕ => a n) (fun n : ℕ => b n) N).map
        Complex.ofRealHom := by
  dsimp only
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (EuclideanSpace.basisFun (Fin N) ℂ).repr
    (finiteRowCompression N (J) ((EuclideanSpace.basisFun (Fin N) ℂ) j)) i = _
  rw [OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]
  rw [map_one,one_mul]
  change finiteRowCompression N (J) (PiLp.single 2 j 1) i = _
  rw [finiteRowCompression_apply,finiteRowInclusion_single,hrow]
  simp only [Matrix.map_apply,realJacobiFiniteMatrix,Reflection.tilingMatrix,Matrix.of_apply,zero_add]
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

/-- Zero extension of any finite vector intertwines a cut block with the full
row; the two equations just outside the block use the zero bonds. -/
theorem finiteRowInclusion_cut_intertwines {J : RowOperator} {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n : ℤ,
      J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    {N : ℕ} (hleft : a (-1) = 0) (hright : a ((N : ℤ)-1) = 0)
    (x : FiniteRowSpace N) :
    finiteRowInclusion N (finiteRowCompression N J x) = J (finiteRowInclusion N x) := by
  ext j
  by_cases hj : j < 0 ∨ (N : ℤ) ≤ j
  · rw [finiteRowInclusion_outside _ _ hj,hrow,finiteRowInclusion_outside _ _ hj]
    have h₁ : (a (j-1) : ℂ) * (finiteRowInclusion N x) (j-1) = 0 := by
      by_cases ht : j-1 < 0 ∨ (N : ℤ) ≤ j-1
      · rw [finiteRowInclusion_outside _ _ ht, mul_zero]
      · have he : j = (N : ℤ) := by omega
        rw [he,hright,Complex.ofReal_zero,zero_mul]
    have h₂ : (a j : ℂ) * (finiteRowInclusion N x) (j+1) = 0 := by
      by_cases ht : j+1 < 0 ∨ (N : ℤ) ≤ j+1
      · rw [finiteRowInclusion_outside _ _ ht, mul_zero]
      · have he : j = -1 := by omega
        rw [he,hleft,Complex.ofReal_zero,zero_mul]
    simp [h₁,h₂]
  · have hj₀ : 0 ≤ j := by omega
    have hj₁ : j.toNat < N := by omega
    let i : Fin N := ⟨j.toNat,hj₁⟩
    have he : (i.val : ℤ) = j := Int.toNat_of_nonneg hj₀
    rw [← he,finiteRowInclusion_at,finiteRowCompression_apply]

/-- Each finite cut-block eigenvalue admits a nonzero full-row eigenvector,
constructed by extending its finite eigenvector by zero. -/
theorem jacobiFinite_cut_eigenvector {J : RowOperator} {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n : ℤ,
      J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    {N : ℕ} (hleft : a (-1) = 0) (hright : a ((N : ℤ)-1) = 0) (i : Fin N) :
    ∃ w : Row, w ≠ 0 ∧
      J w = (jacobiFiniteEigenvalues (fun n : ℕ => a n) (fun n : ℕ => b n) N i : ℂ) • w := by
  let f (n : ℕ) := a n
  let g (n : ℕ) := b n
  let M := realJacobiFiniteMatrix f g N
  let hM := realJacobiFiniteMatrix_isHermitian f g N
  let ev : ℝ := jacobiFiniteEigenvalues f g N i
  let u := hM.eigenvectorBasis i
  let x : FiniteRowSpace N := WithLp.toLp 2 (fun j => (u j : ℂ))
  have hx (j : Fin N) : x j = (u j : ℂ) := rfl
  have hx_ne : x ≠ 0 := by
    intro he
    apply hM.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    have hz := congrArg (fun y : FiniteRowSpace N => y j) he
    rw [hx,PiLp.zero_apply] at hz
    exact Complex.ofReal_eq_zero.mp hz
  have hMx : M.map Complex.ofRealHom *ᵥ (fun j => x j) =
      (ev : ℂ) • (fun j => x j) := by
    have hv := hM.mulVec_eigenvectorBasis i
    funext j
    have ht := congrArg (fun y : Fin N → ℝ => (y j : ℂ)) hv
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at ht ⊢
    push_cast at ht
    change (∑ k, (M j k : ℂ) * (u k : ℂ)) = (ev : ℂ) * (u j : ℂ)
    exact ht
  have hcompr : finiteRowCompression N J x = (ev : ℂ) • x := by
    let c := (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
    have hr (y : FiniteRowSpace N) (j : Fin N) : c.repr y j = y j := by
      change (EuclideanSpace.basisFun (Fin N) ℂ).repr y j = y j
      rw [OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left]
      simp
    apply c.repr.injective
    ext j
    have he := LinearMap.toMatrix_mulVec_repr c c (finiteRowCompression N J).toLinearMap x
    rw [realJacobiFiniteCompression_matrix hrow N] at he
    have hh := congrArg (fun y : Fin N → ℂ => y j) he
    simp only [hr] at hh ⊢
    have he' : (fun k : Fin N => c.repr x k) = (fun k => x k) := funext (hr x)
    change (M.map Complex.ofRealHom *ᵥ (fun k => c.repr x k)) j =
      finiteRowCompression N J x j at hh
    rw [he',hMx] at hh
    exact hh.symm
  refine ⟨finiteRowInclusion N x, fun hw => hx_ne ((finiteRowInclusion N).injective (hw.trans (map_zero _).symm)), ?_⟩
  rw [← finiteRowInclusion_cut_intertwines hrow hleft hright, hcompr, map_smul]

/-- The exact finite cut-block eigenvalues are in the spectrum of the whole
row, with no sign assumption on the real bonds. -/
theorem jacobiFinite_cut_eigenvalue_mem_spectrum {J : RowOperator} {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n : ℤ,
      J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    {N : ℕ} (hleft : a (-1) = 0) (hright : a ((N : ℤ)-1) = 0) (i : Fin N) :
    (jacobiFiniteEigenvalues (fun n : ℕ => a n) (fun n : ℕ => b n) N i : ℂ) ∈ spectrum ℂ J := by
  obtain ⟨w,hw,hJw⟩ := jacobiFinite_cut_eigenvector hrow hleft hright i
  intro hn
  let E : ℂ := (jacobiFiniteEigenvalues (fun n : ℕ => a n) (fun n : ℕ => b n) N i : ℂ)
  have hunit : IsUnit (algebraMap ℂ RowOperator E - J) := hn
  let U : RowOperatorˣ := hunit.unit
  have hu : (U : RowOperator) w = 0 := by
    change (hunit.unit : RowOperator) w = 0
    rw [IsUnit.unit_spec, Algebra.algebraMap_eq_smul_one]
    change E • w - J w = 0
    rw [hJw,sub_self]
  apply hw
  calc
    w = ((U⁻¹ : RowOperatorˣ) : RowOperator) ((U : RowOperator) w) := by
      change w = (((U⁻¹ : RowOperatorˣ) : RowOperator)*(U : RowOperator)) w
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self]
    _ = 0 := by rw [hu,map_zero]

theorem jacobiFinite_cut_eigenvalue_ne_of_notMem_spectrum {J : RowOperator} {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n : ℤ,
      J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    {N : ℕ} (hleft : a (-1) = 0) (hright : a ((N : ℤ)-1) = 0)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ J) (i : Fin N) :
    E ≠ jacobiFiniteEigenvalues (fun n : ℕ => a n) (fun n : ℕ => b n) N i := by
  intro hi
  exact hE (hi ▸ jacobiFinite_cut_eigenvalue_mem_spectrum hrow hleft hright i)

#print axioms jacobiFinite_cut_eigenvalue_ne_of_notMem_spectrum
end ExtendedHarper
