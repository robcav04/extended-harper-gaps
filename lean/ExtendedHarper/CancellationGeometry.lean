import ExtendedHarper.ReflectionPairs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Distinct paired marks give the actual parabolas of §6.2, and
distinct parabola graphs meet only finitely often. -/

noncomputable section
open Set Filter Topology
namespace ExtendedHarper
set_option maxHeartbeats 1600000

private theorem irrational_int_coeff {α : ℝ} (hα : Irrational α) {p q : ℤ}
    (h : (p : ℝ)*α = q) : p = 0 := by
  by_contra hne
  apply hα
  refine ⟨(q : ℚ)/(p : ℚ),?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  exact (div_eq_iff (Int.cast_ne_zero.mpr hne)).mpr (by linarith only [h, mul_comm α (p : ℝ)])

def pairedCos (α : ℝ) (R : ℤ) (h j : ℕ) : ℝ :=
  Real.cos (Reflection.midpointAngle (Real.pi*α) R h j)

theorem pairedCos_sq_lt_one {α : ℝ} (hα : Irrational α) (R : ℤ) {h j : ℕ} (hj : j < h/2) :
    pairedCos α R h j ^ 2 < 1 := by
  let θ := Reflection.midpointAngle (Real.pi*α) R h j
  have hs : Real.sin θ ≠ 0 := by
    intro hsin
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hsin
    let p : ℤ := 2*(j : ℤ)+1-(h : ℤ)
    have hp : p < 0 := by dsimp [p]; omega
    have he : (p : ℝ)*α = (k-R : ℤ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      dsimp [θ,Reflection.midpointAngle] at hk
      push_cast [p]
      linarith only [hk,show (2*(j : ℝ)+1-(h : ℝ))*α*Real.pi =
        (2*(j : ℝ)+1-(h : ℝ))*(Real.pi*α) by ring]
    exact hp.ne (irrational_int_coeff hα he)
  have hi := Real.sin_sq_add_cos_sq θ
  have hh := sq_pos_of_ne_zero hs
  change Real.cos θ ^ 2 < 1
  linarith only [hi,hh]

theorem pairedCos_sq_inj {α : ℝ} (hα : Irrational α) (R : ℤ) {h j k : ℕ}
    (hj : j < h/2) (hk : k < h/2)
    (he : pairedCos α R h j ^ 2 = pairedCos α R h k ^ 2) : j = k := by
  let θ₁ := Reflection.midpointAngle (Real.pi*α) R h j
  let θ₂ := Reflection.midpointAngle (Real.pi*α) R h k
  have hcos : Real.cos (2*θ₁) = Real.cos (2*θ₂) := by
    rw [Real.cos_two_mul,Real.cos_two_mul]
    change Real.cos θ₁ ^ 2 = Real.cos θ₂ ^ 2 at he
    linarith only [he]
  obtain ⟨m,hm|hm⟩ := Real.cos_eq_cos_iff.mp hcos
  · have heq : ((2*((k : ℤ)-j) : ℤ) : ℝ)*α = (m : ℝ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      dsimp [θ₁,θ₂,Reflection.midpointAngle] at hm
      push_cast
      linear_combination (1/2 : ℝ)*hm
    have hz := irrational_int_coeff hα (q := m) heq
    omega
  · have heq : ((2*((j : ℤ)+k+1-h) : ℤ) : ℝ)*α = (m-2*R : ℤ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      dsimp [θ₁,θ₂,Reflection.midpointAngle] at hm
      push_cast
      linear_combination (1/2 : ℝ)*hm
    have hz := irrational_int_coeff hα heq
    omega

def cancellationParabola (C x t y : ℝ) : ℝ :=
  (x^2+2*t*x*y+y^2)/(4*C*(1-t^2))

theorem pairedMark_eq_parabola (C x y D θ : ℝ)
    (hn : 4*C*(1-Real.cos θ^2) ≠ 0) :
    Reflection.restoredMark x y (C*D) θ =
      (4*C*(1-Real.cos θ^2))*(cancellationParabola C x (Real.cos θ) y-D) := by
  unfold Reflection.restoredMark cancellationParabola
  have hsin := Real.sin_sq_add_cos_sq θ
  rw [show Real.sin θ^2 = 1-Real.cos θ^2 by linarith only [hsin]]
  conv_rhs => rw [mul_sub, ← mul_div_assoc,mul_div_cancel_left₀ _ hn]
  ring

private def parabolaPolynomial (C x t : ℝ) : Polynomial ℝ :=
  Polynomial.C (1/(4*C*(1-t^2)))*Polynomial.X^2 +
  Polynomial.C (2*t*x/(4*C*(1-t^2)))*Polynomial.X +
  Polynomial.C (x^2/(4*C*(1-t^2)))

private theorem parabolaPolynomial_eval (C x t y : ℝ) :
    (parabolaPolynomial C x t).eval y = cancellationParabola C x t y := by
  simp only [parabolaPolynomial,cancellationParabola,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  ring

theorem cancellationParabola_intersections_finite (C x t u : ℝ)
    (hC : C ≠ 0) (h : t^2 ≠ u^2) :
    {y | cancellationParabola C x t y = cancellationParabola C x u y}.Finite := by
  let p := parabolaPolynomial C x t - parabolaPolynomial C x u
  have hc (v : ℝ) : (parabolaPolynomial C x v).coeff 2 = 1/(4*C*(1-v^2)) := by
    simp only [parabolaPolynomial,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]
    norm_num
  have hp : p ≠ 0 := by
    intro hh
    have hq := congrArg (fun v : Polynomial ℝ => v.coeff 2) hh
    simp only [p,Polynomial.coeff_sub,Polynomial.coeff_zero,hc,sub_eq_zero] at hq
    have hz : 4*C*(1-t^2) = 4*C*(1-u^2) :=
      inv_injective (by simpa only [one_div] using hq)
    have h' := mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hC) hz
    exact h (by linarith only [h'])
  convert Polynomial.finite_setOfPred_isRoot hp using 1
  ext y
  simp [p,Polynomial.IsRoot.def,parabolaPolynomial_eval,sub_eq_zero]

#print axioms pairedCos_sq_inj
#print axioms cancellationParabola_intersections_finite

open Finset

private theorem choose_avoiding_finite {V B : Set ℝ} (hV : IsOpen V) (hne : V.Nonempty)
    (hB : B.Finite) : ∃ u ∈ V, u ∉ B := by
  obtain ⟨u,hu,huV⟩ := (dense_univ.sdiff_finite hB).exists_mem_open hV hne
  exact ⟨u,huV,hu.2⟩

/-- A simple transverse crossing with a continuous nonvanishing residual
factor takes opposite signs on the two sides within any open neighborhood. -/
private theorem transverse_sign_product {V : Set ℝ} (hV : IsOpen V) {z : ℝ} (hz : z ∈ V)
    {Q : ℝ → ℝ} (hQ : Continuous Q) (hq : Q z ≠ 0) :
    ∃ u ∈ V, ∃ v ∈ V, ((u-z)*Q u)*((v-z)*Q v) < 0 := by
  let W := V ∩ {x | 0 < Q x*Q z}
  have hW : IsOpen W := hV.inter (isOpen_lt continuous_const (hQ.mul continuous_const))
  have hzW : z ∈ W := ⟨hz, mul_self_pos.mpr hq⟩
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hzW)
  let u := z-r/2
  let v := z+r/2
  have hu : u ∈ W := by
    apply hrW
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [u]
    constructor <;> linarith
  have hv : v ∈ W := by
    apply hrW
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [v]
    constructor <;> linarith
  have hs := mul_pos (show 0 < Q u * Q z from hu.2) (show 0 < Q v * Q z from hv.2)
  change 0 < (Q u*Q z)*(Q v*Q z) at hs
  rw [show (Q u*Q z)*(Q v*Q z) = (Q u*Q v)*(Q z)^2 by ring] at hs
  have hpp := pos_of_mul_pos_left hs (sq_nonneg (Q z))
  refine ⟨u,hu.1,v,hv.1,?_⟩
  rw [show ((u-z)*Q u)*((v-z)*Q v) = ((u-z)*(v-z))*(Q u*Q v) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by dsimp [u]; linarith)
    (by dsimp [v]; linarith)) hpp

def signedCurveProduct (c y₀ : ℝ) (m k : ℕ) (P : ℕ → ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  c*(z.1-y₀)^m*∏ j ∈ range k, (P j z.1-z.2)

/-- Isolate a single cancellation in the actual family of graphs or the
middle vertical line. The two witness points can lie in any open neighborhood. -/
theorem signedCurveProduct_both_signs {c y₀ : ℝ} {m k : ℕ} {P : ℕ → ℝ → ℝ}
    (hc : c ≠ 0) (hm : m ≤ 1) (hP : ∀ j < k, Continuous (P j))
    (hfin : ∀ i < k, ∀ j < k, i ≠ j → {y | P i y = P j y}.Finite)
    {z : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hz : z ∈ U)
    (hzero : signedCurveProduct c y₀ m k P z = 0) :
    (∃ u ∈ U, 0 < signedCurveProduct c y₀ m k P u) ∧
      (∃ v ∈ U, signedCurveProduct c y₀ m k P v < 0) := by
  suffices h : ∃ u ∈ U, ∃ v ∈ U, signedCurveProduct c y₀ m k P u *
      signedCurveProduct c y₀ m k P v < 0 by
    obtain ⟨u,hu,v,hv,hs⟩ := h
    rcases mul_neg_iff.mp hs with hs|hs
    · exact ⟨⟨u,hu,hs.1⟩,⟨v,hv,hs.2⟩⟩
    · exact ⟨⟨v,hv,hs.2⟩,⟨u,hu,hs.1⟩⟩
  rw [signedCurveProduct,mul_eq_zero,mul_eq_zero] at hzero
  rcases hzero with ((h|h)|h)
  · exact (hc h).elim
  · have hm₁ : m = 1 := by
      by_contra hn
      have hm₀ : m = 0 := by omega
      simp [hm₀] at h
    have hy₀ : z.1 = y₀ := by simpa [hm₁,sub_eq_zero] using h
    let V := {d : ℝ | (y₀,d) ∈ U}
    have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
    have hzV : z.2 ∈ V := by simpa [V,← hy₀] using hz
    let B : Set ℝ := ↑((range k).image (fun j => P j y₀))
    have hB : B.Finite := Finset.finite_toSet _
    obtain ⟨d,hd,hdB⟩ := choose_avoiding_finite hV ⟨_,hzV⟩ hB
    let W := {y : ℝ | (y,d) ∈ U}
    have hW : IsOpen W := hU.preimage (continuous_id.prodMk continuous_const)
    let Q := fun y => c*∏ j ∈ range k, (P j y-d)
    have hQ : Continuous Q :=
      continuous_const.mul (continuous_finsetProd _ (fun j hj => (hP j (mem_range.mp hj)).sub continuous_const))
    have hq : Q y₀ ≠ 0 := mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun j hj he =>
      hdB (Finset.mem_image.mpr ⟨j,hj,sub_eq_zero.mp he⟩))
    obtain ⟨u,hu,v,hv,hv'⟩ := transverse_sign_product hW (show y₀ ∈ W from hd) hQ hq
    refine ⟨(u,d),hu,(v,d),hv,?_⟩
    simpa only [signedCurveProduct,hm₁,pow_one,Q,mul_left_comm (u-y₀),mul_left_comm (v-y₀),← mul_assoc]
      using hv'
  · have hh := Finset.prod_ne_zero_iff.not.mp (not_ne_iff.mpr h)
    push Not at hh
    obtain ⟨i,hi,hi₀⟩ := hh
    have hiK := mem_range.mp hi
    let V := {y : ℝ | (y,P i y) ∈ U}
    have hV : IsOpen V := hU.preimage (continuous_id.prodMk (hP i hiK))
    have hzV : z.1 ∈ V := by
      change (z.1,P i z.1) ∈ U
      rw [sub_eq_zero.mp hi₀]
      exact hz
    let B := {y₀} ∪ ⋃ j ∈ (range k).erase i, {y | P i y = P j y}
    have hB : B.Finite := (finite_singleton y₀).union
      ((Finset.finite_toSet ((range k).erase i)).biUnion fun j hj =>
        hfin i hiK j (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm)
    obtain ⟨y,hy,hyB⟩ := choose_avoiding_finite hV ⟨_,hzV⟩ hB
    let W := {d : ℝ | (y,d) ∈ U}
    have hW : IsOpen W := hU.preimage (continuous_const.prodMk continuous_id)
    let Q := fun d => -(c*(y-y₀)^m*∏ j ∈ (range k).erase i, (P j y-d))
    have hQ : Continuous Q := (continuous_const.mul
      (continuous_finsetProd _ (fun j _ => continuous_const.sub continuous_id))).neg
    have hq : Q (P i y) ≠ 0 := by
      apply neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ ?_)) ?_)
      · exact fun h' => hyB (Or.inl (sub_eq_zero.mp h'))
      · apply Finset.prod_ne_zero_iff.mpr
        intro j hj h'
        exact hyB (Or.inr (mem_iUnion₂.mpr ⟨j,hj,(sub_eq_zero.mp h').symm⟩))
    obtain ⟨u,hu,v,hv,huv⟩ := transverse_sign_product hW (show P i y ∈ W from hy) hQ hq
    have he (d : ℝ) : signedCurveProduct c y₀ m k P (y,d) = (d-P i y)*Q d := by
      rw [signedCurveProduct,← mul_prod_erase _ _ hi]
      dsimp [Q]
      ring
    exact ⟨(y,u),hu,(y,v),hv,(by rwa [he,he])⟩

#print axioms signedCurveProduct_both_signs
end ExtendedHarper
