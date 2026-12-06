import ExtendedHarper.MagneticTrace
import ExtendedHarper.PolynomialApprox
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The polynomial stage of the trace derivative (2.2), §2.1 lines 119–123.
Differentiate each factor of a power, then rotate each term in the trace. -/

noncomputable section

open scoped RightActions

namespace ExtendedHarper

section Generic

variable {A V : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem trace_pow_insert (τ : A →L[ℝ] V)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) (x v : A) (n i : ℕ) (hi : i < n) :
    τ (x^(n-1-i)*v*x^i) = τ (x^(n-1)*v) := by
  calc
    _ = τ (x^i*(x^(n-1-i)*v)) := hτ _ _
    _ = τ (x^(i+(n-1-i))*v) := by rw [← mul_assoc, ← pow_add]
    _ = _ := by rw [show i+(n-1-i) = n-1 by omega]

theorem hasDerivAt_trace_pow (τ : A →L[ℝ] V)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) {H : ℝ → A} {D : A} {s : ℝ}
    (hH : HasDerivAt H D s) (n : ℕ) :
    HasDerivAt (fun t => τ (H t ^ n)) (n • τ (H s ^ (n-1) * D)) s := by
  have hf := τ.hasFDerivAt.comp s (hH.hasFDerivAt.fun_pow' n)
  apply hf.hasDerivAt.congr_deriv
  simp only [ContinuousLinearMap.comp_apply, sum_apply,
    Nat.pred_eq_sub_one, map_sum]
  have hword (i : ℕ) :
      (H s ^ (n-1-i) •> (ContinuousLinearMap.toSpanSingleton ℝ D)
          <• (H s ^ i)) 1 = H s ^ (n-1-i) * D * H s ^ i := by
    simp
  simp_rw [hword]
  calc
    _ = ∑ i ∈ Finset.range n, τ (H s ^ (n-1) * D) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      exact trace_pow_insert τ hτ _ _ n i (Finset.mem_range.mp hi)
    _ = _ := by simp

/-- For a finite sum of powers, the inserted derivatives give the
ordinary polynomial derivative evaluated at the same operator. -/
theorem hasDerivAt_trace_polynomial_sum (τ : A →L[ℝ] V)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) {H : ℝ → A} {D : A} {s : ℝ}
    (hH : HasDerivAt H D s) (a : ℕ → ℝ) (m : ℕ) :
    HasDerivAt (fun t => τ (∑ n ∈ Finset.range m, a n • (H t)^n))
      (τ ((∑ n ∈ Finset.range m, (a n * n) • (H s)^(n-1)) * D)) s := by
  have hp (n : ℕ) : HasDerivAt (fun t => a n • τ ((H t)^n))
      (a n • (n • τ (H s ^ (n-1) * D))) s :=
    HasDerivAt.const_smul (a n) (hasDerivAt_trace_pow τ hτ hH n)
  have hh := HasDerivAt.fun_sum (u := Finset.range m) (fun n _ => hp n)
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  convert hh using 1
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

open Polynomial

theorem hasDerivAt_trace_polynomial (τ : A →L[ℝ] V)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) {H : ℝ → A} {D : A} {s : ℝ}
    (hH : HasDerivAt H D s) (q : ℝ[X]) :
    HasDerivAt (fun t => τ (aeval (H t) q)) (τ (aeval (H s) q.derivative * D)) s := by
  have he : aeval (H s) q.derivative =
      ∑ n ∈ Finset.range (q.natDegree + 1), (q.coeff n * n) • (H s)^(n-1) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
    simp only [Polynomial.derivative_C_mul_X_pow,
      map_sum, map_mul, aeval_C, aeval_X_pow, Algebra.smul_def]
  simp_rw [he, Polynomial.aeval_eq_sum_range]
  exact hasDerivAt_trace_polynomial_sum τ hτ hH q.coeff (q.natDegree+1)

end Generic

#print axioms hasDerivAt_trace_polynomial


section FunctionalCalculus

open Set Filter Topology Polynomial
variable {A V : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {p : A → Prop}
  [IsometricContinuousFunctionalCalculus ℝ A p]

private theorem trace_uniform_of_cfc_uniform (τ : A →L[ℝ] V)
    {I K : Set ℝ} {H D : ℝ → A} {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (hK : ∀ t ∈ I, spectrum ℝ (H t) ⊆ K)
    (hD : ∀ t ∈ I, ‖D t‖ ≤ B) (hB : 0 ≤ B)
    (hg : ∀ n, ContinuousOn (g n) K) (hf : ContinuousOn f K)
    (hconv : TendstoUniformlyOn g f atTop K) :
    TendstoUniformlyOn (fun n t => τ (cfc (g n) (H t)*D t))
      (fun t => τ (cfc f (H t)*D t)) atTop I := by
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  let M := (‖τ‖+1)*(B+1)
  have hM : 0 < M := by dsimp [M]; positivity
  have he : 0 < ε/(2*M) := by positivity
  filter_upwards [hconv (ε/(2*M)) he] with n hn t ht
  have hc : ‖cfc f (H t)- cfc (g n) (H t)‖ ≤ ε/(2*M) := by
    rw [← cfc_sub f (g n) (H t) (hf := hf.mono (hK t ht)) (hg := (hg n).mono (hK t ht))]
    apply norm_cfc_le he.le
    intro x hx
    exact (show ‖f x - g n x‖ < ε/(2*M) by
      simpa only [dist_eq_norm] using hn x (hK t ht hx)).le
  rw [dist_eq_norm, ← map_sub, ← sub_mul]
  calc
    _ ≤ ‖τ‖ * ‖(cfc f (H t)-cfc (g n) (H t))*D t‖ := τ.le_opNorm _
    _ ≤ ‖τ‖ * (‖cfc f (H t)-cfc (g n) (H t)‖ * ‖D t‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖τ‖ * ((ε/(2*M))*B) := by gcongr; exact hD t ht
    _ = (‖τ‖*B)*(ε/(2*M)) := by ring
    _ ≤ M * (ε/(2*M)) := by
      apply mul_le_mul_of_nonneg_right _ he.le
      change ‖τ‖*B ≤ (‖τ‖+1)*(B+1)
      nlinarith [norm_nonneg τ]
    _ < ε := by
      have hh : M * (ε / (2*M)) = ε / 2 := by field_simp
      rw [hh]
      linarith

/-- Limit step in (2.2): uniform approximation of the test and its first
derivative on the common spectral interval transports the polynomial trace
formula along a differentiable path with bounded derivative. -/
theorem hasDerivAt_trace_cfc_of_polynomial_approx (τ : A →L[ℝ] V)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) {I K : Set ℝ} (hI : IsOpen I)
    {H D : ℝ → A} {f f' : ℝ → ℝ} {B : ℝ} {s : ℝ} (hs : s ∈ I)
    (hH : ∀ t ∈ I, p (H t)) (hder : ∀ t ∈ I, HasDerivAt H (D t) t)
    (hK : ∀ t ∈ I, spectrum ℝ (H t) ⊆ K) (hD : ∀ t ∈ I, ‖D t‖ ≤ B) (hB : 0 ≤ B)
    (hf : ContinuousOn f K) (hf' : ContinuousOn f' K)
    (q : ℕ → ℝ[X]) (hq : TendstoUniformlyOn (fun n => (q n).eval) f atTop K)
    (hq' : TendstoUniformlyOn (fun n => (q n).derivative.eval) f' atTop K) :
    HasDerivAt (fun t => τ (cfc f (H t))) (τ (cfc f' (H s)*D s)) s := by
  have h₁ := trace_uniform_of_cfc_uniform τ hK (D := fun _ => (1 : A))
    (B := ‖(1 : A)‖) (fun _ _ => le_rfl) (norm_nonneg _)
    (fun n => (q n).continuous.continuousOn) hf hq
  have h₂ := trace_uniform_of_cfc_uniform τ hK hD hB
    (fun n => (q n).derivative.continuous.continuousOn) hf' hq'
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun n t => τ (cfc (q n).eval (H t)))
    hI h₂ ?_ ?_ hs
  · exact Filter.Eventually.of_forall (fun n t ht => by
      rw [cfc_polynomial _ _ (hH t ht)]
      have hf := hasDerivAt_trace_polynomial τ hτ (hder t ht) (q n)
      have he : ∀ x ∈ I, τ (aeval (H x) (q n)) = τ (cfc ((q n).eval) (H x)) := by
        intro x hx
        rw [cfc_polynomial _ _ (hH x hx)]
      exact hf.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds ht) (fun x hx => (he x hx).symm)))
  · intro x hx
    simpa only [mul_one] using h₁.tendsto_at hx

#print axioms hasDerivAt_trace_cfc_of_polynomial_approx


/-- The trace derivative (2.2), with the paper's common compact energy
interval. Proved by the product rule, cyclicity and integration of
polynomial approximants to the derivative. -/
theorem hasDerivAt_trace_cfc (τ : A →L[ℝ] V)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) {I : Set ℝ} (hI : IsOpen I)
    {H D : ℝ → A} {f f' : ℝ → ℝ} {B a b s : ℝ} (hs : s ∈ I)
    (hH : ∀ t ∈ I, p (H t)) (hder : ∀ t ∈ I, HasDerivAt H (D t) t)
    (hK : ∀ t ∈ I, spectrum ℝ (H t) ⊆ Icc a b)
    (hD : ∀ t ∈ I, ‖D t‖ ≤ B) (hB : 0 ≤ B)
    (hf : ∀ e ∈ Icc a b, HasDerivAt f (f' e) e) (hf' : ContinuousOn f' (Icc a b)) :
    HasDerivAt (fun t => τ (cfc f (H t))) (τ (cfc f' (H s)*D s)) s := by
  obtain ⟨q,hq,hq'⟩ := simultaneous_polynomial_approximation f f' hf hf'
  exact hasDerivAt_trace_cfc_of_polynomial_approx τ hτ hI hs hH hder hK hD hB
    (HasDerivAt.continuousOn hf) hf' q hq hq'

#print axioms hasDerivAt_trace_cfc

open MeasureTheory

/-- Pass the integrated polynomial identity to the limit on a compact parameter
segment. The derivative at the base point then follows from FTC, not from the
abstract uniform limit theorem for derivatives. -/
private theorem integrated_identity_hasDerivAt [CompleteSpace V]
    {I : Set ℝ} (hI : IsOpen I) {s : ℝ} (hs : s ∈ I)
    {F G : ℕ → ℝ → V} {f g : ℝ → V}
    (hF : TendstoUniformlyOn F f atTop I) (hG : TendstoUniformlyOn G g atTop I)
    (hGc : ∀ n, ContinuousOn (G n) I)
    (hder : ∀ n x, x ∈ I → HasDerivAt (F n) (G n x) x) :
    HasDerivAt f (g s) s := by
  have hgc : ContinuousOn g I :=
    hG.continuousOn (Eventually.of_forall hGc).frequently
  obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.mp hI s hs
  have hevent : ∀ᶠ t in 𝓝 s, t ∈ Metric.ball s δ := Metric.ball_mem_nhds s hδ
  have heq : (fun t => f s + (∫ x in s..t, g x)) =ᶠ[𝓝 s] f := by
    filter_upwards [hevent] with t ht
    have hseg : uIcc s t ⊆ I := by
      have hb : Metric.ball s δ = Ioo (s-δ) (s+δ) := Real.ball_eq_Ioo _ _
      have hs' : s ∈ Ioo (s-δ) (s+δ) := hb ▸ Metric.mem_ball_self hδ
      exact (ordConnected_Ioo.uIcc_subset hs' (hb ▸ ht)).trans (hb ▸ hδI)
    have hgi : IntervalIntegrable g volume s t := (hgc.mono hseg).intervalIntegrable
    have hGi (n : ℕ) : IntervalIntegrable (G n) volume s t := ((hGc n).mono hseg).intervalIntegrable
    have hFTC (n : ℕ) : (∫ x in s..t, G n x) = F n t - F n s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hder n x (hseg hx)) (hGi n)
    have hlim : Tendsto (fun n => ∫ x in s..t, G n x) atTop (𝓝 (∫ x in s..t, g x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hden : 0 < |t-s| + 1 := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hG)
        (ε / (|t-s|+1)) (div_pos hε hden))
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, ← intervalIntegral.integral_sub (hGi n) hgi]
      apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const ?_)
      · calc
          _ < (ε / (|t-s|+1)) * (|t-s|+1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden)
          _ = ε := div_mul_cancel₀ _ hden.ne'
      · intro x hx
        have hx' := hN n hn x (hseg (uIoc_subset_uIcc hx))
        rw [dist_comm, dist_eq_norm] at hx'
        exact hx'.le
    have hpoint := (hF.tendsto_at (hδI ht)).sub (hF.tendsto_at hs)
    have himp := tendsto_nhds_unique hlim (hpoint.congr (fun n => (hFTC n).symm))
    rw [himp, add_sub_cancel]
  have hd : HasDerivAt (fun t => ∫ x in s..t, g x) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (by simp)
      (hgc.stronglyMeasurableAtFilter hI s hs) (hgc.continuousAt (hI.mem_nhds hs))
  exact (hd.const_add (f s)).congr_of_eventuallyEq heq.symm

/-- The C¹ trace formula, proving the limit by integrating along the parameter path. -/
theorem hasDerivAt_trace_cfc_integrated [CompleteSpace V] (τ : A →L[ℝ] V)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) {I : Set ℝ} (hI : IsOpen I)
    {H D : ℝ → A} {f f' : ℝ → ℝ} {B a b s : ℝ} (hs : s ∈ I)
    (hH : ∀ t ∈ I, p (H t)) (hder : ∀ t ∈ I, HasDerivAt H (D t) t)
    (hDc : ContinuousOn D I)
    (hK : ∀ t ∈ I, spectrum ℝ (H t) ⊆ Icc a b)
    (hD : ∀ t ∈ I, ‖D t‖ ≤ B) (hB : 0 ≤ B)
    (hf : ∀ e ∈ Icc a b, HasDerivAt f (f' e) e) (hf' : ContinuousOn f' (Icc a b)) :
    HasDerivAt (fun t => τ (cfc f (H t))) (τ (cfc f' (H s)*D s)) s := by
  obtain ⟨q,hq,hq'⟩ := simultaneous_polynomial_approximation f f' hf hf'
  have h₁ := trace_uniform_of_cfc_uniform τ hK (D := fun _ => (1 : A))
    (B := ‖(1 : A)‖) (fun _ _ => le_rfl) (norm_nonneg _)
    (fun n => (q n).continuous.continuousOn) (HasDerivAt.continuousOn hf) hq
  have h₂ := trace_uniform_of_cfc_uniform τ hK hD hB
    (fun n => (q n).derivative.continuous.continuousOn) hf' hq'
  have hHc := HasDerivAt.continuousOn hder
  apply integrated_identity_hasDerivAt hI hs (by simpa only [mul_one] using h₁) h₂
  · intro n
    have hp : ContinuousOn (fun t => aeval (H t) (q n).derivative) I := by
      simp only [Polynomial.aeval_eq_sum_range]
      fun_prop
    apply (τ.continuous.comp_continuousOn (hp.mul hDc)).congr
    intro t ht
    change τ (cfc ((q n).derivative.eval) (H t) * D t) =
      τ (aeval (H t) (q n).derivative * D t)
    rw [cfc_polynomial _ _ (hH t ht)]
  · intro n t ht
    rw [cfc_polynomial _ _ (hH t ht)]
    exact (hasDerivAt_trace_polynomial τ hτ (hder t ht) (q n)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) fun x hx => by
        change τ (cfc (q n).eval (H x)) = τ (aeval (H x) (q n))
        rw [cfc_polynomial _ _ (hH x hx)])

end FunctionalCalculus


section Magnetic

open Set

local instance derivativeMagneticClosed (α : ℝ) :
    IsClosed (magneticAlgebra α : Set PlaneOperator) :=
  (magneticPolynomials α).isClosed_topologicalClosure

local instance derivativeMagneticRealAlgebra (α : ℝ) :
    NormedAlgebra ℝ (magneticAlgebra α) :=
  NormedAlgebra.restrictScalars ℝ ℂ (magneticAlgebra α)

local instance derivativeMagneticIsometricCFC (α : ℝ) :
    IsometricContinuousFunctionalCalculus ℝ (magneticAlgebra α) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := magneticAlgebra α)

/-- The complex-valued origin trace, restricted to the closed magnetic
algebra and viewed as a real continuous linear map. -/
def magneticTraceReal (α : ℝ) : (magneticAlgebra α) →L[ℝ] ℂ :=
  (originTrace.comp (magneticAlgebra α).toSubalgebra.toSubmodule.subtypeL).restrictScalars ℝ

@[simp] theorem magneticTraceReal_apply (α : ℝ) (A : magneticAlgebra α) :
    magneticTraceReal α A = originTrace (A : PlaneOperator) := rfl

theorem magneticTraceReal_cyclic (α : ℝ) (A B : magneticAlgebra α) :
    magneticTraceReal α (A*B) = magneticTraceReal α (B*A) :=
  originTrace_cyclic α A.property B.property

/-- (2.2) for the actual magnetic trace, at fixed field. -/
theorem hasDerivAt_magnetic_trace_cfc (α : ℝ) {I : Set ℝ} (hI : IsOpen I)
    {H D : ℝ → magneticAlgebra α} {f f' : ℝ → ℝ} {B a b s : ℝ} (hs : s ∈ I)
    (hH : ∀ t ∈ I, IsSelfAdjoint (H t))
    (hder : ∀ t ∈ I, HasDerivAt H (D t) t)
    (hK : ∀ t ∈ I, spectrum ℝ (H t) ⊆ Icc a b)
    (hD : ∀ t ∈ I, ‖D t‖ ≤ B) (hB : 0 ≤ B)
    (hf : ∀ e ∈ Icc a b, HasDerivAt f (f' e) e) (hf' : ContinuousOn f' (Icc a b)) :
    HasDerivAt (fun t => magneticTraceReal α (cfc f (H t)))
      (magneticTraceReal α (cfc f' (H s)*D s)) s :=
  hasDerivAt_trace_cfc (magneticTraceReal α) (magneticTraceReal_cyclic α)
    hI hs hH hder hK hD hB hf hf'

#print axioms hasDerivAt_magnetic_trace_cfc

/-- The magnetic trace formula by the integrated polynomial proof. -/
theorem hasDerivAt_magnetic_trace_cfc_integrated (α : ℝ) {I : Set ℝ} (hI : IsOpen I)
    {H D : ℝ → magneticAlgebra α} {f f' : ℝ → ℝ} {B a b s : ℝ} (hs : s ∈ I)
    (hH : ∀ t ∈ I, IsSelfAdjoint (H t))
    (hder : ∀ t ∈ I, HasDerivAt H (D t) t)
    (hDc : ContinuousOn D I)
    (hK : ∀ t ∈ I, spectrum ℝ (H t) ⊆ Icc a b)
    (hD : ∀ t ∈ I, ‖D t‖ ≤ B) (hB : 0 ≤ B)
    (hf : ∀ e ∈ Icc a b, HasDerivAt f (f' e) e) (hf' : ContinuousOn f' (Icc a b)) :
    HasDerivAt (fun t => magneticTraceReal α (cfc f (H t)))
      (magneticTraceReal α (cfc f' (H s)*D s)) s :=
  hasDerivAt_trace_cfc_integrated (magneticTraceReal α) (magneticTraceReal_cyclic α)
    hI hs hH hder hDc hK hD hB hf hf'

#print axioms hasDerivAt_magnetic_trace_cfc_integrated

end Magnetic

end ExtendedHarper
