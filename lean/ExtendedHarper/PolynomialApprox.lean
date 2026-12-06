import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

/-! The approximation in manuscript (2.2): approximate the derivative by a
polynomial, integrate it once, and match the value at the left endpoint.
The fundamental theorem of calculus gives uniform control of the values. -/

noncomputable section

open Polynomial Set Filter Topology MeasureTheory

namespace ExtendedHarper

def realPolynomialPrimitive (q : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (q.natDegree+1), C (q.coeff i / (i+1)) * X^(i+1)

@[simp] theorem realPolynomialPrimitive_derivative (q : ℝ[X]) :
    (realPolynomialPrimitive q).derivative = q := by
  unfold realPolynomialPrimitive
  rw [map_sum]
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    div_mul_cancel₀ _ (by positivity : (i : ℝ)+1 ≠ 0)]

def anchoredPrimitive (q : ℝ[X]) (a b : ℝ) : ℝ[X] :=
  realPolynomialPrimitive q + C (b - (realPolynomialPrimitive q).eval a)

@[simp] theorem anchoredPrimitive_eval (q : ℝ[X]) (a b : ℝ) :
    (anchoredPrimitive q a b).eval a = b := by
  simp [anchoredPrimitive]

@[simp] theorem anchoredPrimitive_derivative (q : ℝ[X]) (a b : ℝ) :
    (anchoredPrimitive q a b).derivative = q := by
  simp [anchoredPrimitive]

theorem approximate_on_compact (K : Set ℝ) (hK : IsCompact K)
    (f : ℝ → ℝ) (hf : ContinuousOn f K) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ[X], ∀ x ∈ K, ‖q.eval x-f x‖ < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : C(K,ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hm : g ∈ closure (Set.range (Polynomial.toContinuousMapOnAlgHom K)) := by
    rw [← polynomialFunctions_coe]
    change g ∈ (polynomialFunctions K).topologicalClosure
    rw [polynomialFunctions.topologicalClosure]
    trivial
  obtain ⟨_, ⟨q,rfl⟩, hq⟩ := Metric.mem_closure_iff.mp hm ε hε
  refine ⟨q, fun x hx => ?_⟩
  have h := ContinuousMap.norm_coe_le_norm
    ((Polynomial.toContinuousMapOnAlgHom K q) - g) ⟨x,hx⟩
  have hh : ‖Polynomial.toContinuousMapOnAlgHom K q - g‖ < ε := by
    rwa [dist_comm, dist_eq_norm] at hq
  exact h.trans_lt hh

private theorem anchored_error {a b : ℝ} {f f' : ℝ → ℝ}
    (hder : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f' (Icc a b)) (q : ℝ[X])
    {ε : ℝ} (hε : 0 ≤ ε) (hq : ∀ x ∈ Icc a b, ‖q.eval x-f' x‖ ≤ ε)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖(anchoredPrimitive q a (f a)).eval x-f x‖ ≤ (b-a)*ε := by
  let Q := anchoredPrimitive q a (f a)
  have hsub : uIcc a x ⊆ Icc a b := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have hap (t : ℝ) (ht : t ∈ uIcc a x) :
      HasDerivAt (fun y => Q.eval y - f y) (q.eval t - f' t) t := by
    have hh := (Q.hasDerivAt t).sub (hder t (hsub ht))
    change HasDerivAt (fun y : ℝ => Q.eval y-f y) (Q.derivative.eval t - f' t) t at hh
    rw [show Q.derivative = q from anchoredPrimitive_derivative ..] at hh
    exact hh
  have hc : ContinuousOn (fun t => q.eval t - f' t) (uIcc a x) :=
    (q.continuous.continuousOn.sub (hcont.mono hsub))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hap hc.intervalIntegrable
  simp only [Q, anchoredPrimitive_eval, sub_self, sub_zero] at hFTC
  rw [← hFTC]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => hq y (hsub (uIoc_subset_uIcc hy)))
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hn
  rw [mul_comm ε] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) hε)

theorem simultaneous_polynomial_approximation {a b : ℝ}
    (f f' : ℝ → ℝ) (hder : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f' (Icc a b)) :
    ∃ q : ℕ → ℝ[X], TendstoUniformlyOn (fun n => (q n).eval) f atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n => (q n).derivative.eval) f' atTop (Icc a b) := by
  let δ (n : ℕ) : ℝ := 1 / (n+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  choose r hr using fun n : ℕ => approximate_on_compact (Icc a b) isCompact_Icc f' hcont (δ n) (hδ n)
  let q := fun n : ℕ => anchoredPrimitive (r n) a (f a)
  have hz : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨q, Metric.tendstoUniformlyOn_iff.mpr ?_, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · intro ε hε
    have ht := (tendsto_const_nhds (x := b-a)).mul hz
    rw [mul_zero] at ht
    filter_upwards [ht.eventually_lt tendsto_const_nhds hε] with n hn x hx
    rw [dist_comm, dist_eq_norm]
    exact (anchored_error hder hcont (r n) (hδ n).le
      (fun x hx => (hr n x hx).le) hx).trans_lt hn
  · intro ε hε
    filter_upwards [hz.eventually_lt tendsto_const_nhds hε] with n hn x hx
    rw [dist_comm, dist_eq_norm, show (q n).derivative = r n from anchoredPrimitive_derivative ..]
    exact (hr n x hx).trans hn

#print axioms simultaneous_polynomial_approximation

end ExtendedHarper
