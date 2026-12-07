import ExtendedHarper.ScalarThouless

/-! Vertical comparison for the finite scalar Jacobi determinant.
Every Dirichlet eigenvalue is real, including at cut bonds. -/

noncomputable section
namespace ExtendedHarper
open scoped BigOperators

theorem dirichletDet_product (b : ℕ → ℂ) (V : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    let hA := finiteComplexJacobi_isHermitian b V n
    dirichletDet b V z n = ∏ i : Fin n, (z - (hA.eigenvalues i : ℂ)) := by
  intro hA
  rw [dirichletDet_eq_eval_charpoly, hA.charpoly_eq, Polynomial.eval_prod]
  simp

theorem dirichletDet_vertical_norm (b : ℕ → ℂ) (V : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    ‖dirichletDet b V (z.re : ℂ) n‖ ≤ ‖dirichletDet b V z n‖ := by
  rw [dirichletDet_product, dirichletDet_product, norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  let hA := finiteComplexJacobi_isHermitian b V n
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.sub_re, Complex.ofReal_re] using
    Complex.abs_re_le_norm (z - (hA.eigenvalues i : ℂ))

end ExtendedHarper
