import Mathlib.Analysis.Normed.Algebra.Spectrum
import ExtendedHarper.JacobiOperator
import ExtendedHarper.ResponseComplexBranch

/-! Pointwise diagonal evaluation of the Jacobi-row resolvent and its
explicit square-root profile are holomorphic in the resolvent tube. -/

noncomputable section
namespace ExtendedHarper
open Set

theorem rowGreen_profile_analytic (J : RowOperator)
    (e μ ε v θ δ : ℝ) (hv : 0 < v) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hR : ∀ X : ℂ, |X.re| ≤ 1-δ → |X.im| ≤ 1/4 →
      (e : ℂ)+(μ : ℂ)*X ∉ spectrum ℂ J) :
    AnalyticOnNhd ℂ
      (fun X : ℂ => resolvent J ((e : ℂ)+(μ : ℂ)*X) rowOrigin 0 -
        (-(X+(ε : ℂ)*(Real.cos θ : ℂ)) / ((v : ℂ)*responseBranch X)))
      {X : ℂ | |X.re| < 1-δ ∧ |X.im| < 1/4} := by
  apply DifferentiableOn.analyticOnNhd
  · intro X hX
    have hX' : |X.re| < 1-δ ∧ |X.im| < 1/4 := hX
    have hres := hR X hX'.1.le hX'.2.le
    let z := (e : ℂ)+(μ : ℂ)*X
    have hd := (spectrum.hasDerivAt_resolvent_const_left
      (spectrum.notMem_iff.mp hres)).differentiableAt
    let eval := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 (0 : ℤ)
    have hrow : DifferentiableAt ℂ (fun zz : ℂ => resolvent J zz rowOrigin 0) z := by
      exact eval.differentiableAt.comp z (hd.clm_apply (differentiableAt_const rowOrigin))
    have harg : DifferentiableAt ℂ (fun q : ℂ => (e : ℂ)+(μ : ℂ)*q) X := by fun_prop
    have hX₁ : |X.re| < 1 := hX'.1.trans (sub_lt_self _ hδ.1)
    have hbranch := (responseBranch_analytic X hX₁).differentiableAt
    have hBox := responseBranch_rectangle X (sub_nonneg.mpr hδ.2.le)
      (sub_lt_self _ hδ.1) (by norm_num : (0 : ℝ) ≤ 1/4) hX'.1.le hX'.2.le
    have hY : responseBranch X ≠ 0 := by
      intro h
      have hr := hBox.2.1.trans_le hBox.2.2.1
      rw [h,Complex.zero_re] at hr
      exact (lt_irrefl 0) hr
    have hnum : DifferentiableAt ℂ (fun X : ℂ => -(X+(ε : ℂ)*(Real.cos θ : ℂ))) X := by
      fun_prop
    exact ((hrow.comp X harg).sub
      (hnum.div (hbranch.const_mul (v : ℂ)) (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr hv.ne') hY))).differentiableWithinAt
  · exact (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)

end ExtendedHarper
