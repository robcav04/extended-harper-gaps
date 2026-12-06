import ExtendedHarper.RationalBlochMoments
import ExtendedHarper.FiniteMinMax
import Mathlib.Analysis.Matrix.Spectrum

/-! Empirical eigenvalue data of the Hermitian Bloch block, including
continuity of the ordered values and the determinant product. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix
open Unitary Filter

abbrev BlochTorus := AddCircle PhasePeriod × AddCircle PhasePeriod

theorem boundaryTorusBlock_isHermitian (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (k : BlochTorus) :
    (boundaryTorusBlock p q hq t k.1 k.2).IsHermitian := by
  rcases k with ⟨ψ,φ⟩
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective ψ
  rw [boundaryTorusBlock_real,boundaryCircleBlock_real]
  exact rationalBoundaryBlock_isHermitian p q hq s r t

def blochEigenvalue (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (j : Fin q) (k : BlochTorus) : ℝ :=
  (boundaryTorusBlock_isHermitian p q hq t k).eigenvalues j

theorem continuous_blochEigenvalue (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (j : Fin q) :
    Continuous (blochEigenvalue p q hq t j) := by
  let M (k : BlochTorus) := boundaryTorusBlock p q hq t k.1 k.2
  let A (k : BlochTorus) := (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)) (M k)
  let hs (k : BlochTorus) := Matrix.isSymmetric_toEuclideanLin_iff.mpr (boundaryTorusBlock_isHermitian p q hq t k)
  let j' : Fin (Fintype.card (Fin q)) := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))).symm j
  have hc₀ : Continuous (fun M : Matrix (Fin q) (Fin q) ℂ =>
      (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)) M) :=
    (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hc : Continuous A := hc₀.comp (continuous_boundaryTorusBlock p q hq t)
  have hle (k l : BlochTorus) :
      dist (blochEigenvalue p q hq t j k) (blochEigenvalue p q hq t j l) ≤ dist (A k) (A l) := by
    rw [Real.dist_eq,dist_eq_norm]
    exact ordered_eigenvalue_abs_sub_le finrank_euclideanSpace (A k) (A l) (hs k) (hs l) j'
  apply continuous_iff_continuousAt.mpr
  intro k
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have hAk := hc.continuousAt (x := k)
  rw [ContinuousAt,Metric.tendsto_nhds] at hAk
  filter_upwards [hAk ε hε] with l hl
  exact (hle l k).trans_lt hl

theorem blochEigenvalue_det_product (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings)
    (k : BlochTorus) (z : ℂ) :
    ((z : ℂ) • 1 - boundaryTorusBlock p q hq t k.1 k.2).det =
      ∏ j : Fin q, (z-(blochEigenvalue p q hq t j k : ℂ)) := by
  let M := boundaryTorusBlock p q hq t k.1 k.2
  have he : (z : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) = Matrix.scalar (Fin q) z := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply,h]
  change ((z : ℂ) • 1-M).det = _
  rw [he,← Matrix.eval_charpoly,(boundaryTorusBlock_isHermitian p q hq t k).charpoly_eq]
  simp [blochEigenvalue,Polynomial.eval_prod]

theorem trace_pow_eq_sum_eigenvalue_pow {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)
    (hs : A.IsHermitian) (n : ℕ) :
    Matrix.trace (A^n) = ∑ j : Fin q, (hs.eigenvalues j : ℂ)^n := by
  let F := conjStarAlgAut ℂ _ hs.eigenvectorUnitary
  let D := Matrix.diagonal (fun j => (hs.eigenvalues j : ℂ))
  have hD : A = F D := hs.spectral_theorem
  have hp : A^n = F (D^n) := by rw [map_pow,← hD]
  rw [hp]
  unfold F
  rw [conjStarAlgAut_apply,Matrix.trace_mul_comm,← Matrix.mul_assoc]
  simp [D,Matrix.diagonal_pow,Matrix.trace_diagonal]

#print axioms continuous_blochEigenvalue
#print axioms blochEigenvalue_det_product
#print axioms trace_pow_eq_sum_eigenvalue_pow

end ExtendedHarper
