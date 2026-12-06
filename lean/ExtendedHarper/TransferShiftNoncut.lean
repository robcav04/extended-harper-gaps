import ExtendedHarper.UndividedTransfer

/-! For the analytic Harper transfer, the determinant zeros project to
finitely many radii in the exponential coordinate. A punctured
sufficiently thin strip is therefore non-singular, as required for
the shift step in Jitomirskaya–Marx Theorem 2.19. -/

noncomputable section
namespace ExtendedHarper
open Polynomial Set Filter Topology
open scoped Matrix

private def forwardBondPoly (C D x s : ℝ) : ℂ[X] :=
  Polynomial.C (C : ℂ) + Polynomial.C ((s*x : ℝ) : ℂ)*X + Polynomial.C ((s^2*D : ℝ) : ℂ)*X^2

private def reverseBondPoly (C D x s : ℝ) : ℂ[X] :=
  Polynomial.C ((s^2*D : ℝ) : ℂ) + Polynomial.C ((s*x : ℝ) : ℂ)*X + Polynomial.C (C : ℂ)*X^2

private theorem forwardBondPoly_ne {C D x s : ℝ} (hC : 0 < C) :
    forwardBondPoly C D x s ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : ℂ[X] => p.eval 0) h
  simp [forwardBondPoly] at h0
  exact hC.ne' h0

private theorem reverseBondPoly_ne {C D x s : ℝ} (hC : 0 < C) :
    reverseBondPoly C D x s ≠ 0 := by
  intro h
  have h2 := congrArg (fun p : ℂ[X] => p.coeff 2) h
  have hcoeff : (reverseBondPoly C D x s).coeff 2 = (C : ℂ) := by
    unfold reverseBondPoly
    simp only [coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C]
    norm_num
  rw [hcoeff,coeff_zero] at h2
  exact hC.ne' (by exact_mod_cast h2)

private theorem bondPoly_eval_mul (C D x s α : ℝ) (t : ℂ) :
    let u := Complex.exp ((t+(Real.pi*α : ℝ))*Complex.I)
    (forwardBondPoly C D x s).eval u * (reverseBondPoly C D x s).eval u =
      u^2 * squaredAnalyticBond C D x s α t := by
  let v := (t+(Real.pi*α : ℝ))*Complex.I
  let u := Complex.exp v
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hn : Complex.exp (-(t+(Real.pi*α : ℝ))*Complex.I) = u⁻¹ := by
    rw [neg_mul,Complex.exp_neg]
  change (forwardBondPoly C D x s).eval u * (reverseBondPoly C D x s).eval u =
    u^2 * squaredAnalyticBond C D x s α t
  unfold forwardBondPoly reverseBondPoly squaredAnalyticBond complexBond complexBondReverse
  rw [hn]
  change _ = u^2*((((s*x : ℝ) : ℂ)+(C : ℂ)*u⁻¹+((s^2*D : ℝ) : ℂ)*u)*
    (((s*x : ℝ) : ℂ)+(C : ℂ)*u+((s^2*D : ℝ) : ℂ)*u⁻¹))
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow]
  field_simp [hu]
  ring

theorem transfer_det_ne_zero_punctured_strip_uniform {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ (α : ℝ) (z : ℂ) (t ε : ℝ), 0 < |ε| → |ε| < δ →
      (undividedJacobiTransfer C D x y s α z ((t : ℂ)+(ε : ℂ)*Complex.I)).det ≠ 0 := by
  let P := forwardBondPoly C D x s * reverseBondPoly C D x s
  have hP : P ≠ 0 := mul_ne_zero (forwardBondPoly_ne hC) (reverseBondPoly_ne hC)
  let S : Set ℝ := (fun u : ℂ => ‖u‖) '' {u : ℂ | P.IsRoot u}
  have hS : S.Finite := (Polynomial.finite_setOfPred_isRoot hP).image _
  have hclosed : IsClosed (S \ {1}) := (hS.subset Set.sdiff_subset).isClosed
  have hnear : {ε : ℝ | Real.exp (-ε) ∉ S \ {1}} ∈ 𝓝 (0 : ℝ) := by
    have hcont : Continuous (fun ε : ℝ => Real.exp (-ε)) := Real.continuous_exp.comp continuous_neg
    have hmem : (S \ {1})ᶜ ∈ 𝓝 (Real.exp (-(0 : ℝ))) :=
      hclosed.isOpen_compl.mem_nhds (by simp)
    exact (hcont.continuousAt (x := 0)).preimage_mem_nhds hmem
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ,hδ,?_⟩
  intro α z t ε he hε hdet
  have he' : ε ≠ 0 := abs_pos.mp he
  have hnot := hball (show ε ∈ Metric.ball (0 : ℝ) δ by
    simpa [Metric.mem_ball,Real.dist_eq] using hε)
  apply hnot
  let w := (t : ℂ)+(ε : ℂ)*Complex.I
  let u := Complex.exp ((w+(Real.pi*α : ℝ))*Complex.I)
  have hu : ‖u‖ = Real.exp (-ε) := by
    unfold u w
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  refine ⟨⟨u,?_,hu⟩,?_⟩
  · change P.eval u = 0
    rw [show P = forwardBondPoly C D x s * reverseBondPoly C D x s from rfl,eval_mul]
    rw [bondPoly_eval_mul C D x s α w]
    rw [undividedJacobiTransfer_det] at hdet
    change u^2 * squaredAnalyticBond C D x s α w = 0
    rw [hdet,mul_zero]
  · intro hh
    have heq : Real.exp (-ε) = 1 := hh
    rw [← Real.exp_zero,Real.exp_eq_exp] at heq
    exact he' (by linarith)

theorem transfer_det_ne_zero_punctured_strip {C : ℝ} (hC : 0 < C) (D x y s α : ℝ) :
    ∃ δ > 0, ∀ (z : ℂ) (t ε : ℝ), 0 < |ε| → |ε| < δ →
      (undividedJacobiTransfer C D x y s α z ((t : ℂ)+(ε : ℂ)*Complex.I)).det ≠ 0 := by
  obtain ⟨δ,hδ,h⟩ := transfer_det_ne_zero_punctured_strip_uniform hC D x y s
  exact ⟨δ,hδ,h α⟩

theorem undividedJacobiTransfer_add_period (C D x y s α : ℝ) (z t : ℂ) :
    undividedJacobiTransfer C D x y s α z (t+((2*Real.pi : ℝ) : ℂ)) =
      undividedJacobiTransfer C D x y s α z t := by
  have hplus :
      Complex.exp ((t+((2*Real.pi : ℝ) : ℂ)+(Real.pi*α : ℝ))*Complex.I) =
      Complex.exp ((t+(Real.pi*α : ℝ))*Complex.I) := by
    rw [show (t+((2*Real.pi : ℝ) : ℂ)+(Real.pi*α : ℝ))*Complex.I =
        (t+(Real.pi*α : ℝ))*Complex.I+2*(Real.pi : ℂ)*Complex.I by push_cast; ring,
      Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  have hminus :
      Complex.exp (-(t+((2*Real.pi : ℝ) : ℂ)+(Real.pi*α : ℝ))*Complex.I) =
      Complex.exp (-(t+(Real.pi*α : ℝ))*Complex.I) := by
    simp only [neg_mul,Complex.exp_neg,hplus]
  have hcos : Complex.cos (t+((2*Real.pi : ℝ) : ℂ)) = Complex.cos t := by
    push_cast
    exact Complex.cos_add_two_pi t
  simp only [undividedJacobiTransfer,squaredAnalyticBond,complexBond,complexBondReverse,
    hplus,hminus,hcos]

#print axioms undividedJacobiTransfer_add_period
#print axioms transfer_det_ne_zero_punctured_strip
end ExtendedHarper
