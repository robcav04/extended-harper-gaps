import Mathlib.Analysis.Complex.Harmonic.Analytic
import ExtendedHarper.AnalyticPeriodicConvexGrowth
import ExtendedHarper.JMRegularProjectorBound
import ExtendedHarper.JMTraceTruncation

/-! Damped Fourier tests appropriate to perturbations controlled on a
complex strip. Damping costs exactly the perturbation strip width
in the projector Fourier reconstruction. -/

noncomputable section

namespace ExtendedHarper
open Set Filter Topology MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator

local instance : Fact (0 < PhasePeriod) := phasePeriod_pos
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- The scalar damping for the (k)-th complex perturbation mode. -/
def jmProjectorFourierDamping (b₀ : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-b₀ * (k.natAbs : ℝ))

/-- The normalized test still takes values in the traceless matrices. -/
def jmProjectorDampedFourierTest (b₀ : ℝ) (i : Fin 3) (k : ℤ) (u : ℂ) : JacobiCocycle :=
  fun φ => (jmProjectorFourierDamping b₀ k : ℂ) • jmProjectorFourierTest i k u φ

theorem jm_projector_damped_pair_eq_mul (P : PhaseCircle → TransferMatrix)
    (b₀ : ℝ) (i : Fin 3) (k : ℤ) (u : ℂ) :
    (∫ φ, ((P φ * jmProjectorDampedFourierTest b₀ i k u φ).trace).re ∂μ₀) =
      jmProjectorFourierDamping b₀ k *
        ∫ φ, ((P φ * jmProjectorFourierTest i k u φ).trace).re ∂μ₀ := by
  simp only [jmProjectorDampedFourierTest, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, integral_const_mul]

private theorem jm_pressure_test_shift {P : ℝ → PhaseCircle → TransferMatrix}
    {F : ℂ → TransferMatrix} {b : ℝ}
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ b})
    (hper : Function.Periodic F (PhasePeriod : ℂ))
    (hrep : ∀ y, |y| ≤ b → ∀ x : ℝ, P y x = F ((x : ℂ)+(y : ℂ)*Complex.I))
    (hb : 0 ≤ b) (i : Fin 3) (k : ℤ) {y : ℝ} (hy : |y| ≤ b) :
    fourierCoeff (fun φ => (P y φ * jmProjectorTestMatrix i).trace) k =
      (Real.exp (-(k : ℝ)*y) : ℂ) *
      fourierCoeff (fun φ => (P 0 φ * jmProjectorTestMatrix i).trace) k := by
  let l : TransferMatrix →ₗ[ℂ] ℂ :=
    ⟨⟨fun Q => (Q * jmProjectorTestMatrix i).trace, by
      intro X Y; rw [add_mul, Matrix.trace_add]⟩, by
      intro c X
      change ((c • X) * jmProjectorTestMatrix i).trace = c • (X * jmProjectorTestMatrix i).trace
      rw [smul_mul_assoc, Matrix.trace_smul]⟩
  let L : TransferMatrix →L[ℂ] ℂ := ⟨l, l.continuous_of_finiteDimensional⟩
  rw [Complex.ofReal_exp]
  push_cast
  apply jm_fourierCoeff_horizontal_shift (F := fun z => L (F z)) y
  · exact L.differentiable.comp_differentiableOn (hF.mono (fun _ hz => (show _ ≤ |y| from hz).trans hy))
  · exact fun z => congrArg L (hper z)
  · intro x
    change L (P 0 x) = L (F x)
    rw [hrep 0 (by simpa using hb) x]
    simp
  · exact fun x => congrArg L (hrep y hy x)

/-- A damped outer-line test controls the undamped test at an interior
line, with a positive comparison scalar at most one. -/
theorem jm_damped_test_inner_control {P : ℝ → PhaseCircle → TransferMatrix}
    {F : ℂ → TransferMatrix} {b b₀ : ℝ} (hb₀ : 0 ≤ b₀) (hbb : b₀ ≤ b)
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ b})
    (hper : Function.Periodic F (PhasePeriod : ℂ))
    (hrep : ∀ y, |y| ≤ b → ∀ x : ℝ, P y x = F ((x : ℂ)+(y : ℂ)*Complex.I))
    (hP : ∀ y, |y| ≤ b → Continuous (P y))
    (i : Fin 3) (k : ℤ) (u : ℂ) {y : ℝ} (hy : |y| ≤ b-b₀) :
    ∃ y' ∈ ({-b,b} : Finset ℝ), ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      (∫ φ, ((P y φ * jmProjectorFourierTest i k u φ).trace).re ∂μ₀) =
        s * ∫ φ, ((P y' φ * jmProjectorDampedFourierTest b₀ i k u φ).trace).re ∂μ₀ := by
  have hb := hb₀.trans hbb
  have hyb : |y| ≤ b := hy.trans (by linarith)
  let y' := if 0 ≤ k then -b else b
  have hy' : |y'| ≤ b := by unfold y'; split <;> simp only [abs_neg, abs_of_nonneg hb, le_refl]
  have hymem : y' ∈ ({-b,b} : Finset ℝ) := by unfold y'; split <;> simp
  have hsign : -(k : ℝ)*y' = b * (k.natAbs : ℝ) := by
    unfold y'
    split
    · have hk : (k : ℝ) = (k.natAbs : ℝ) := by
        exact congrArg (fun j : ℤ => (j : ℝ)) (Int.natAbs_of_nonneg ‹0 ≤ k›).symm
      rw [hk]; ring
    · have hk : (k : ℝ) = -(k.natAbs : ℝ) := by
        exact_mod_cast Int.eq_neg_natAbs_of_nonpos (le_of_not_ge ‹¬ 0 ≤ k›)
      rw [hk]; ring
  have hbound : -(k : ℝ)*y ≤ (b-b₀) * (k.natAbs : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hy (abs_nonneg (k : ℝ))
    have habs := le_abs_self (-(k : ℝ)*y)
    rw [abs_mul, abs_neg] at habs
    have he : |(k : ℝ)| = (k.natAbs : ℝ) := by
      obtain ⟨n,rfl | rfl⟩ := k.eq_nat_or_neg <;> simp
    rw [he] at hh habs
    linarith
  let e := -(k : ℝ)*y - (b-b₀)*(k.natAbs : ℝ)
  let s := Real.exp e
  refine ⟨y',hymem,s,Real.exp_pos _,Real.exp_le_one_iff.mpr (sub_nonpos.mpr hbound),?_⟩
  rw [jm_projector_damped_pair_eq_mul, jm_projectorFourier_test_identity _ _ _ _ (hP y hyb),
    jm_projectorFourier_test_identity _ _ _ _ (hP y' hy'),
    jm_pressure_test_shift hF hper hrep hb i k hyb,
    jm_pressure_test_shift hF hper hrep hb i k hy', hsign]
  let c := fourierCoeff (fun φ => (P 0 φ * jmProjectorTestMatrix i).trace) k
  have ht (a : ℝ) : (u*((a : ℂ)*c)).re = a*(u*c).re := by
    rw [← mul_assoc, mul_comm u, mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  change (u*((Real.exp (-(k : ℝ)*y) : ℂ)*c)).re =
    s * (jmProjectorFourierDamping b₀ k * (u*((Real.exp (b*(k.natAbs : ℝ)) : ℂ)*c)).re)
  rw [ht,ht]
  dsimp [s,e,jmProjectorFourierDamping]
  rw [← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Convert damped parameter-disk witnesses at the outer lines into
undamped witnesses at any height in the reduced strip, keeping the
same radius and real-part bound. -/
theorem jm_damped_test_inner_disk {P : ℝ → PhaseCircle → TransferMatrix}
    {F : ℂ → TransferMatrix} {b b₀ R M : ℝ} (hb₀ : 0 ≤ b₀) (hbb : b₀ ≤ b)
    (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ b})
    (hper : Function.Periodic F (PhasePeriod : ℂ))
    (hrep : ∀ y, |y| ≤ b → ∀ x : ℝ, P y x = F ((x : ℂ)+(y : ℂ)*Complex.I))
    (hP : ∀ y, |y| ≤ b → Continuous (P y))
    (i : Fin 3) (k : ℤ) (u : ℂ) {y : ℝ} (hy : |y| ≤ b-b₀)
    (hdisks : ∀ y' ∈ ({-b,b} : Finset ℝ), ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (Metric.ball 0 (2*R)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, |(H z).re| ≤ M) ∧
      (deriv H 0).re = ∫ φ, ((P y' φ * jmProjectorDampedFourierTest b₀ i k u φ).trace).re ∂μ₀) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 (2*R)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, |(H z).re| ≤ M) ∧
      (deriv H 0).re = ∫ φ, ((P y φ * jmProjectorFourierTest i k u φ).trace).re ∂μ₀ := by
  obtain ⟨y',hy',s,hs,hs₁,he⟩ := jm_damped_test_inner_control hb₀ hbb hF hper hrep hP i k u hy
  obtain ⟨H,hH,hM,hD⟩ := hdisks y' hy'
  refine ⟨fun z => (s : ℂ)*H z, (differentiableOn_const _).mul hH, ?_, ?_⟩
  · intro z hz
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      abs_mul, abs_of_pos hs]
    calc
      _ ≤ |(H z).re| := mul_le_of_le_one_left (abs_nonneg _) hs₁
      _ ≤ _ := hM z hz
  · have h0 : (0 : ℂ) ∈ Metric.ball 0 (2*R) := Metric.mem_ball_self (by positivity)
    have hd := (hH.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).hasDerivAt.const_mul (s : ℂ)
    rw [hd.deriv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hD, he]

private theorem jm_damped_proj_slice_repr {l r : ℝ} (A : ℂ → TransferMatrix)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (ξ : ℝ) (q : ℕ) {y : ℝ} (hy : y ∈ Ioo l r) (x : ℝ) :
    jmAnalyticPeriodProjectorSlice A hper ξ q y (x : PhaseCircle) =
      jmAnalyticPeriodProjector A ξ q ((x : ℂ)+(y : ℂ)*Complex.I) := by
  rw [jmAnalyticPeriodProjectorSlice, dite_eq_left hy, jmPeriodExpandingProjector,
    analyticShiftProduct_repr hper ξ hy q x]
  rfl

/-- Uniform bounds from damped parameter tests. Only the available strip
margin decreases, from the outer height to the outer height minus the
perturbation-strip width. The projector bound is uniform in the period. -/
theorem jm_analytic_period_projector_uniform_from_damped_disks {l r b b₀ d R M : ℝ}
    (hd : 0 ≤ d) (hb₀ : 0 ≤ b₀) (hb : d < b-b₀)
    (hla : l < -b) (har : b < r) (hR : 0 < R)
    (A : ℂ → TransferMatrix)
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hper : Function.Periodic A (PhasePeriod : ℂ))
    (hdet : ∀ z ∈ analyticDetStrip l r, (A z).det = 1)
    (ξ : ℝ) (q : ℕ)
    (hsep : ∀ z : ℂ, |z.im| ≤ b → 2 < ‖(analyticShiftProduct A ξ q z).trace‖)
    (hdisks : ∀ y ∈ ({-b,b} : Finset ℝ), ∀ i k (u : ℂ), ‖u‖ = 1 → ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (Metric.ball 0 (2*R)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, |(H z).re| ≤ M) ∧
      (deriv H 0).re = ∫ φ, ((jmAnalyticPeriodProjectorSlice (l := l) (r := r) A
        (fun z _ => hper z) ξ q y φ * jmProjectorDampedFourierTest b₀ i k u φ).trace).re ∂μ₀) :
    ∀ z : ℂ, |z.im| ≤ d →
      let C := Real.exp (2*M)/R
      let s := Real.exp (-((b-b₀)-d))
      ‖jmAnalyticPeriodProjector A ξ q z‖ ≤
        (1 + (C + 2*C*s/(1-s))) * ∑ i : Fin 2, ∑ j : Fin 2, ‖Matrix.single i j (1 : ℂ)‖ := by
  let F := jmAnalyticPeriodProjector A ξ q
  let hp (z : ℂ) (_ : z ∈ analyticDetStrip l r) := hper z
  let P := jmAnalyticPeriodProjectorSlice A hp ξ q
  have hmem (y : ℝ) (hy : |y| ≤ b) : y ∈ Ioo l r :=
    ⟨hla.trans_le (abs_le.mp hy).1, (abs_le.mp hy).2.trans_lt har⟩
  have hFp : Function.Periodic F (PhasePeriod : ℂ) := by
    have hNp (n : ℕ) (z : ℂ) :
        analyticShiftProduct A ξ n (z+(PhasePeriod : ℂ)) = analyticShiftProduct A ξ n z := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [analyticShiftProduct, analyticShiftProduct, ih, add_right_comm, hper]
    intro z
    unfold F jmAnalyticPeriodProjector
    rw [hNp]
  have hNd := analyticShiftProduct_analytic hA ξ q
  have hF' (z : ℂ) (hz : |z.im| ≤ b) : DifferentiableAt ℂ F z :=
    jm_expanding_projector_differentiableAt ((hNd z (hmem z.im hz)).differentiableAt) (hsep z hz)
  have hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ b} :=
    fun z hz => (hF' z hz).differentiableWithinAt
  have hrep (y : ℝ) (hy : |y| ≤ b) (x : ℝ) : P y x = F ((x : ℂ)+(y : ℂ)*Complex.I) :=
    jm_damped_proj_slice_repr A hp ξ q (hmem y hy) x
  have hP (y : ℝ) (hy : |y| ≤ b) : Continuous (P y) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun x : ℝ => P y x)
    simp_rw [hrep y hy]
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hF' _ (by simpa [Complex.mul_im] using hy)).continuousAt.comp
      (Complex.continuous_ofReal.add continuous_const).continuousAt
  apply jm_analytic_period_projector_uniform_from_disks hd hb (by linarith) (by linarith)
    hR A hA hper hdet ξ q (fun z hz => hsep z (hz.trans (by linarith)))
  intro y hy i k u hu
  have hy' : |y| ≤ b-b₀ := by
    have hb' : 0 ≤ b-b₀ := hd.trans hb.le
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h <;> rw [h] <;> simp only [abs_neg, abs_of_nonneg hb', le_refl]
  exact jm_damped_test_inner_disk hb₀ (by linarith) hR hF hFp hrep hP i k u hy'
    (fun y' hy' => hdisks y' hy' i k u hu)

/-- Rational growth along a complex-parameter damped Fourier test. -/
def jmPeriodicDampedFourierTestGrowth {l r : ℝ} (A : ℂ → TransferMatrix)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (ξ y b₀ : ℝ) (i : Fin 3) (k : ℤ) (u t : ℂ) : ℝ :=
  if hy : y ∈ Ioo l r then
    cocycleLyapunov (fun φ => analyticShiftCircleTransfer A y hy hper φ *
      NormedSpace.exp (t • jmProjectorDampedFourierTest b₀ i k u φ)) (ξ : PhaseCircle)
  else 0

/-- The damped projector bound for harmonic periodic growth
test families. The radius and bound are common to all damped tests;
the derivative hypotheses refer to the exact phase projector pairing. -/
theorem jm_analytic_period_projector_uniform_from_damped_harmonic_tests
    {l r b b₀ d R M : ℝ}
    (hd : 0 ≤ d) (hb₀ : 0 ≤ b₀) (hb : d < b-b₀)
    (hla : l < -b) (har : b < r) (hR : 0 < R)
    (A : ℂ → TransferMatrix)
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hper : Function.Periodic A (PhasePeriod : ℂ))
    (hdet : ∀ z ∈ analyticDetStrip l r, (A z).det = 1)
    (ξ : ℝ) (q : ℕ)
    (hsep : ∀ z : ℂ, |z.im| ≤ b → 2 < ‖(analyticShiftProduct A ξ q z).trace‖)
    (htest : ∀ y ∈ ({-b,b} : Finset ℝ), ∀ i k (u : ℂ), ‖u‖ = 1 →
      let U := jmPeriodicDampedFourierTestGrowth (l := l) (r := r) A (fun z _ => hper z) ξ y b₀ i k u
      InnerProductSpace.HarmonicOnNhd U (Metric.ball 0 (2*R)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, |U z| ≤ M) ∧
      HasDerivAt (fun t : ℝ => U (t : ℂ))
        (∫ φ, ((jmAnalyticPeriodProjectorSlice (l := l) (r := r) A
          (fun z _ => hper z) ξ q y φ * jmProjectorDampedFourierTest b₀ i k u φ).trace).re ∂μ₀) 0) :
    ∀ z : ℂ, |z.im| ≤ d →
      let C := Real.exp (2*M)/R
      let s := Real.exp (-((b-b₀)-d))
      ‖jmAnalyticPeriodProjector A ξ q z‖ ≤
        (1 + (C + 2*C*s/(1-s))) * ∑ i : Fin 2, ∑ j : Fin 2, ‖Matrix.single i j (1 : ℂ)‖ := by
  apply jm_analytic_period_projector_uniform_from_damped_disks
    hd hb₀ hb hla har hR A hA hper hdet ξ q hsep
  intro y hy i k u hu
  obtain ⟨hU,hM,hD⟩ := htest y hy i k u hu
  exact jm_projector_test_holomorphic_witness_of_harmonic hR hU hM hD

end ExtendedHarper
