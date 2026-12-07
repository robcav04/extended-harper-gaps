import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The two simultaneous diagonal crossing equations, in the variable
order (energy, momentum offset). -/

noncomputable section
namespace ExtendedHarper
open Filter Topology
open scoped ContDiff

def crossingJacobian (v : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (-X - v • Y).prod (-X + v • Y)

private def crossingJacobianInv (v : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((-(1/2) : ℝ) • (X+Y)).prod (((1/(2*v)) : ℝ) • (Y-X))

theorem crossingJacobian_invertible {v : ℝ} (hv : v ≠ 0) :
    (crossingJacobian v).IsInvertible := by
  have hf (p : ℝ × ℝ) : (ContinuousLinearMap.fst ℝ ℝ ℝ) p = p.1 := rfl
  have hg (p : ℝ × ℝ) : (ContinuousLinearMap.snd ℝ ℝ ℝ) p = p.2 := rfl
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := crossingJacobianInv v)
  all_goals
    apply ContinuousLinearMap.ext
    intro p
    rcases p with ⟨a,b⟩
    ext <;> simp only [crossingJacobian, crossingJacobianInv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.prod_apply,
      neg_apply, sub_apply, add_apply, smul_apply, hf, hg,
      smul_eq_mul] <;> field_simp <;> ring

theorem crossing_analytic_implicit (f : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (E₀ v : ℝ) (hv : v ≠ 0) (han : AnalyticAt ℝ f (0,(E₀,0)))
    (h0 : f (0,(E₀,0)) = 0)
    (hderiv : HasFDerivAt (fun q => f (0,q)) (crossingJacobian v) (E₀,0)) :
    ∃ e t : ℝ → ℝ, e 0 = E₀ ∧ t 0 = 0 ∧ AnalyticAt ℝ e 0 ∧ AnalyticAt ℝ t 0 ∧
      ∀ᶠ s in 𝓝 0, f (s,(e s,t s)) = 0 := by
  let r : (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hfd : HasFDerivAt f (fderiv ℝ f (0,(E₀,0))) (0,(E₀,0)) :=
    han.differentiableAt.hasFDerivAt
  have hpart : HasFDerivAt (fun q => f (0,q)) ((fderiv ℝ f (0,(E₀,0))).comp r) (E₀,0) :=
    hfd.comp (E₀,0) r.hasFDerivAt
  have hi : (fderiv ℝ f (0,(E₀,0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    change ((fderiv ℝ f (0,(E₀,0))).comp r).IsInvertible
    rw [hpart.unique hderiv]
    exact crossingJacobian_invertible hv
  have hcd : ContDiffAt ℝ ω f (0,(E₀,0)) := han.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let g := hcd.implicitFunction hn hi
  have hg := hcd.implicitFunction_apply_self hn hi
  have ha : AnalyticAt ℝ g 0 := (hcd.contDiffAt_implicitFunction hn hi).analyticAt
  refine ⟨fun s => (g s).1,fun s => (g s).2,congrArg Prod.fst hg,congrArg Prod.snd hg,
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (g 0)).comp ha,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (g 0)).comp ha,?_⟩
  simpa only [h0] using hcd.eventually_apply_implicitFunction hn hi

end ExtendedHarper
