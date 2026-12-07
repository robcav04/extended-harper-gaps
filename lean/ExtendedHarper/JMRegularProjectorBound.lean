import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import ExtendedHarper.AnalyticPeriodicConvexGrowth
import ExtendedHarper.JMRegularProjectors
import ExtendedHarper.JMTraceTruncation

/-! Fourier testing of periodic projectors in Avila §3.3.
Uniform bounds on harmonic parameter disks control the shifted Fourier
coefficients, hence the projector on any thinner strip. -/

noncomputable section

namespace ExtendedHarper
open Set Filter Topology MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator

local instance : Fact (0 < PhasePeriod) := phasePeriod_pos
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- Cauchy's estimate bounds the derivative of a holomorphic function using
only a bound on its real part. Exponentiating after subtracting its value
at the center avoids requiring an imaginary-part bound. -/
theorem jm_parameter_disk_real_deriv_bound {H : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 (2*R)))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |(H z).re| ≤ M) :
    ‖deriv H 0‖ ≤ Real.exp (2*M)/R := by
  let G := fun z => Complex.exp (H z - H 0)
  have hG : DifferentiableOn ℂ G (Metric.ball 0 (2*R)) :=
    Complex.differentiable_exp.differentiableOn.comp (hH.sub (differentiableOn_const _)) (mapsTo_univ _ _)
  have h0 : (0 : ℂ) ∈ Metric.ball 0 (2*R) := Metric.mem_ball_self (by positivity)
  have hd := (hH.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).hasDerivAt
  have hDG : deriv G 0 = deriv H 0 := by
    have hh := (hd.sub_const (H 0)).cexp
    simpa only [G, sub_self, Complex.exp_zero, one_mul] using hh.deriv
  rw [← hDG]
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 (2*R) :=
    Metric.closedBall_subset_ball (by linarith)
  have hf := (hG.mono hsub).deriv_eq_smul_circleIntegral hR
  have h1 : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖(1 / (w - 0)^2) • G w‖ ≤ Real.exp (2*M) / R^2 := by
    intro w hw
    have hw' := mem_sphere_iff_norm.mp hw
    have hG' : ‖G w‖ ≤ Real.exp (2*M) := by
      change ‖Complex.exp (H w - H 0)‖ ≤ _
      rw [Complex.norm_exp, Complex.sub_re]
      have hmz := abs_le.mp (hM w (Metric.sphere_subset_closedBall hw))
      have hm₀ := abs_le.mp (hM 0 (Metric.mem_closedBall_self hR.le))
      exact Real.exp_le_exp.mpr (by linarith [hmz.2,hm₀.1])
    rw [norm_smul, norm_div, norm_one, norm_pow, hw', one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hG' (sq_nonneg _)
  have h2 := circleIntegral.norm_integral_le_of_norm_le_const hR.le h1
  rw [hf, norm_smul] at h2
  have hc : ‖(2*Real.pi*Complex.I : ℂ)‖ = 2*Real.pi := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [hc] at h2
  apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < 2*Real.pi by positivity)).mp
  have he : R * (Real.exp (2*M) / R^2) = Real.exp (2*M) / R := by
    field_simp
  rw [mul_assoc (2*Real.pi) R, he] at h2
  simpa only [mul_comm (2*Real.pi)] using h2

/-- A unit complex test phase can recover the modulus of its coefficient
from the real part of the corresponding rotated number. -/
theorem jm_exists_unitPhase_re_mul_eq_norm (z : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  let u := ((‖z‖ : ℝ) : ℂ) / z
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨u, ?_, ?_⟩
  · simp [u, Complex.norm_real, hn]
  · dsimp [u]
    rw [div_mul_cancel₀ _ hz, Complex.ofReal_re]

/-- The three trace-free test matrices recover both off-diagonal projector
entries and the difference of the diagonal entries. -/
def jmProjectorTestMatrix : Fin 3 → TransferMatrix :=
  ![Matrix.single 1 0 1, Matrix.single 0 1 1, Matrix.diagonal ![(1 : ℂ), -1]]

theorem jmProjectorTestMatrix_trace_zero (i : Fin 3) :
    (jmProjectorTestMatrix i).trace = 0 := by
  fin_cases i <;> simp [jmProjectorTestMatrix, Matrix.trace, Fin.sum_univ_two,
    Matrix.diag_apply, Matrix.single]

theorem jmProjector_test_values (P : TransferMatrix) :
    (P * jmProjectorTestMatrix 0).trace = P 0 1 ∧
      (P * jmProjectorTestMatrix 1).trace = P 1 0 ∧
      (P * jmProjectorTestMatrix 2).trace = P 0 0 - P 1 1 := by
  simp [jmProjectorTestMatrix, Matrix.trace, Fin.sum_univ_two,
    Matrix.diag_apply, Matrix.mul_diagonal, sub_eq_add_neg]

/-- The phase perturbation used in the Fourier test is pointwise traceless. -/
def jmProjectorFourierTest (i : Fin 3) (k : ℤ) (u : ℂ) : JacobiCocycle :=
  fun φ => (u * fourier (-k) φ) • jmProjectorTestMatrix i

theorem jmProjectorFourierTest_trace_zero (i : Fin 3) (k : ℤ) (u : ℂ) (φ : PhaseCircle) :
    (jmProjectorFourierTest i k u φ).trace = 0 := by
  simp [jmProjectorFourierTest, Matrix.trace_smul, jmProjectorTestMatrix_trace_zero]

/-- The rational derivative pairing with the Fourier test is exactly the
real part of the corresponding Fourier coefficient, after any unit phase
rotation of the test. -/
theorem jm_projectorFourier_test_identity (P : PhaseCircle → TransferMatrix) (i : Fin 3)
    (k : ℤ) (u : ℂ)
    (hP : Continuous P) :
    (∫ φ, ((P φ * jmProjectorFourierTest i k u φ).trace).re ∂μ₀) =
      (u * fourierCoeff (fun φ => (P φ * jmProjectorTestMatrix i).trace) k).re := by
  simp only [jmProjectorFourierTest, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
    fourierCoeff, ← integral_const_mul, mul_assoc]
  have hc : Continuous (fun φ => u * (fourier (-k) φ * (P φ * jmProjectorTestMatrix i).trace)) :=
    continuous_const.mul ((fourier (-k)).continuous.mul ((hP.mul continuous_const).matrix_trace))
  exact Complex.reCLM.integral_comp_comm
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Uniform harmonic parameter-disk control of all unit-phase Fourier tests
implies a bound on every tested coefficient on that phase slice. -/
theorem jm_projector_fourierCoeff_bound_on_slice
    (P : PhaseCircle → TransferMatrix) (hP : Continuous P) (i : Fin 3) (k : ℤ)
    {R M : ℝ} (hR : 0 < R)
    (hdisks : ∀ u : ℂ, ‖u‖ = 1 → ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (Metric.ball 0 (2*R)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, |(H z).re| ≤ M) ∧
      (deriv H 0).re = ∫ φ, ((P φ * jmProjectorFourierTest i k u φ).trace).re ∂μ₀) :
    ‖fourierCoeff (fun φ => (P φ * jmProjectorTestMatrix i).trace) k‖ ≤
      Real.exp (2*M)/R := by
  let z := fourierCoeff (fun φ => (P φ * jmProjectorTestMatrix i).trace) k
  obtain ⟨u,hu,he⟩ := jm_exists_unitPhase_re_mul_eq_norm z
  obtain ⟨H,hH,hM,hder⟩ := hdisks u hu
  rw [jm_projectorFourier_test_identity P i k u hP] at hder
  change (deriv H 0).re = (u*z).re at hder
  rw [he] at hder
  rw [← hder]
  exact (Complex.re_le_norm _).trans (jm_parameter_disk_real_deriv_bound hR hH hM)

private theorem jm_tested_fourier_shift {P : ℝ → PhaseCircle → TransferMatrix}
    {F : ℂ → TransferMatrix} {b : ℝ}
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ b})
    (hper : Function.Periodic F (PhasePeriod : ℂ))
    (hrep : ∀ y, |y| ≤ b → ∀ x : ℝ, P y x = F ((x : ℂ)+(y : ℂ)*Complex.I))
    (hb : 0 ≤ b) (i : Fin 3) (k : ℤ) {y : ℝ} (hy : |y| ≤ b) :
    fourierCoeff (fun φ => (P y φ * jmProjectorTestMatrix i).trace) k =
      Complex.exp (-(k : ℂ)*y) *
      fourierCoeff (fun φ => (P 0 φ * jmProjectorTestMatrix i).trace) k := by
  let l : TransferMatrix →ₗ[ℂ] ℂ :=
    ⟨⟨fun Q => (Q * jmProjectorTestMatrix i).trace, by
      intro X Y; rw [add_mul, Matrix.trace_add]⟩, by
      intro c X
      change ((c • X) * jmProjectorTestMatrix i).trace = c • (X * jmProjectorTestMatrix i).trace
      rw [smul_mul_assoc, Matrix.trace_smul]⟩
  let L : TransferMatrix →L[ℂ] ℂ := ⟨l, l.continuous_of_finiteDimensional⟩
  apply jm_fourierCoeff_horizontal_shift (F := fun z => L (F z)) y
  · exact L.differentiable.comp_differentiableOn (hF.mono (fun _ hz => (show _ ≤ |y| from hz).trans hy))
  · exact fun z => congrArg L (hper z)
  · intro x
    change L (P 0 x) = L (F x)
    rw [hrep 0 (by simpa using hb) x]
    simp
  · exact fun x => congrArg L (hrep y hy x)

/-- Testing on the two shifted lines `y=±b` forces exponential decay
in the real-axis Fourier coefficients. -/
theorem jm_projector_fourierCoeff_decay_from_disks
    {P : ℝ → PhaseCircle → TransferMatrix} {F : ℂ → TransferMatrix} {b R M : ℝ}
    (hb : 0 ≤ b) (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ b})
    (hper : Function.Periodic F (PhasePeriod : ℂ))
    (hrep : ∀ y, |y| ≤ b → ∀ x : ℝ, P y x = F ((x : ℂ)+(y : ℂ)*Complex.I))
    (hP : ∀ y, |y| ≤ b → Continuous (P y))
    (hdisks : ∀ y ∈ ({-b,b} : Finset ℝ), ∀ i k (u : ℂ), ‖u‖ = 1 → ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (Metric.ball 0 (2*R)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, |(H z).re| ≤ M) ∧
      (deriv H 0).re = ∫ φ, ((P y φ * jmProjectorFourierTest i k u φ).trace).re ∂μ₀)
    (i : Fin 3) (k : ℤ) :
    ‖fourierCoeff (fun φ => (P 0 φ * jmProjectorTestMatrix i).trace) k‖ ≤
      (Real.exp (2*M)/R) * Real.exp (-b * (k.natAbs : ℝ)) := by
  let y := if 0 ≤ k then -b else b
  have hy : |y| ≤ b := by
    unfold y
    split
    · rw [abs_neg, abs_of_nonneg hb]
    · rw [abs_of_nonneg hb]
  have hmem : y ∈ ({-b,b} : Finset ℝ) := by dsimp [y]; split <;> simp
  have hc := jm_projector_fourierCoeff_bound_on_slice (P y) (hP y hy) i k hR
    (hdisks y hmem i k)
  rw [jm_tested_fourier_shift hF hper hrep hb i k hy, norm_mul, Complex.norm_exp] at hc
  have hre : (-(k : ℂ) * (y : ℂ)).re = b * (k.natAbs : ℝ) := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.intCast_re, Complex.ofReal_re,
      Complex.neg_im, Complex.intCast_im, neg_zero, Complex.ofReal_im, zero_mul, sub_zero]
    dsimp [y]
    split
    · have hk : (k : ℝ) = (k.natAbs : ℝ) := by
        exact congrArg (fun j : ℤ => (j : ℝ)) (Int.natAbs_of_nonneg ‹0 ≤ k›).symm
      rw [hk]; ring
    · have hk : (k : ℝ) = -(k.natAbs : ℝ) := by
        exact_mod_cast Int.eq_neg_natAbs_of_nonpos (le_of_not_ge ‹¬ 0 ≤ k›)
      rw [hk]; ring
  rw [hre, mul_comm] at hc
  have hh := (le_div_iff₀ (Real.exp_pos (b * (k.natAbs : ℝ)))).mpr hc
  simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_mul] using hh

/-- The same disk scale and real-part bound give one common pointwise bound
on the three tested combinations on a thinner strip. This bound does not
depend on the individual projector or its rational denominator. -/
theorem jm_projector_tested_uniform_from_disks
    {P : ℝ → PhaseCircle → TransferMatrix} {F : ℂ → TransferMatrix} {b d R M : ℝ}
    (hd : 0 ≤ d) (hdb : d < b) (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ b})
    (hper : Function.Periodic F (PhasePeriod : ℂ))
    (hrep : ∀ y, |y| ≤ b → ∀ x : ℝ, P y x = F ((x : ℂ)+(y : ℂ)*Complex.I))
    (hP : ∀ y, |y| ≤ b → Continuous (P y))
    (hdisks : ∀ y ∈ ({-b,b} : Finset ℝ), ∀ i k (u : ℂ), ‖u‖ = 1 → ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (Metric.ball 0 (2*R)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, |(H z).re| ≤ M) ∧
      (deriv H 0).re = ∫ φ, ((P y φ * jmProjectorFourierTest i k u φ).trace).re ∂μ₀)
    (i : Fin 3) {y : ℝ} (hy : |y| ≤ d) (φ : PhaseCircle) :
    let C := Real.exp (2*M)/R
    let r := Real.exp (-(b-d))
    ‖(P y φ * jmProjectorTestMatrix i).trace‖ ≤ C + 2*C*r/(1-r) := by
  let C := Real.exp (2*M)/R
  let r := Real.exp (-(b-d))
  have hb : 0 ≤ b := hd.trans hdb.le
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hy' := hy.trans hdb.le
  let f : C(PhaseCircle, ℂ) :=
    ⟨fun φ => (P y φ * jmProjectorTestMatrix i).trace, ((hP y hy').mul continuous_const).matrix_trace⟩
  have hcoeff (k : ℤ) : ‖fourierCoeff f k‖ ≤ C * r^k.natAbs := by
    change ‖fourierCoeff (fun φ => (P y φ * jmProjectorTestMatrix i).trace) k‖ ≤ _
    rw [jm_tested_fourier_shift hF hper hrep hb i k hy', norm_mul, Complex.norm_exp]
    have hdec := jm_projector_fourierCoeff_decay_from_disks hb hR hF hper hrep hP hdisks i k
    have hre : (-(k : ℂ)*(y : ℂ)).re ≤ d * (k.natAbs : ℝ) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.intCast_re, Complex.ofReal_re,
        Complex.neg_im, Complex.intCast_im, neg_zero, Complex.ofReal_im, zero_mul, sub_zero]
      have hh := mul_le_mul_of_nonneg_left hy (abs_nonneg (k : ℝ))
      have habs := le_abs_self (-(k : ℝ)*y)
      rw [abs_mul, abs_neg] at habs
      have he : |(k : ℝ)| = (k.natAbs : ℝ) := by
        obtain ⟨n,rfl | rfl⟩ := k.eq_nat_or_neg <;> simp
      rw [he] at habs hh
      linarith
    calc
      _ ≤ Real.exp (d*(k.natAbs : ℝ)) * (C * Real.exp (-b * (k.natAbs : ℝ))) :=
        mul_le_mul (Real.exp_le_exp.mpr hre) hdec (norm_nonneg _) (Real.exp_pos _).le
      _ = C*r^k.natAbs := by
        rw [mul_left_comm, ← Real.exp_add, ← Real.exp_nat_mul]
        congr 2
        ring
  have ht := analytic_fourierTruncation_uniform_bound hr.le hr' hC hcoeff 0 φ
  have h0 : fourierTruncation f (frequencyWindow 0) φ = fourierCoeff f 0 := by
    have he : frequencyWindow 0 = {0} := by simp [frequencyWindow]
    simp [fourierTruncation, he]
  rw [h0, zero_add, pow_one] at ht
  change ‖f φ‖ ≤ _
  have hh := (norm_sub_norm_le (f φ) (fourierCoeff f 0)).trans ht
  have h00 := hcoeff 0
  simp only [Int.natAbs_zero, pow_zero, mul_one] at h00
  linarith

/-- Bounding the tested combinations, together with the trace-one
normalization, bounds all four entries and hence the operator norm. -/
theorem jm_projector_norm_of_test_bound (P : TransferMatrix) (ht : P.trace = 1)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖(P * jmProjectorTestMatrix i).trace‖ ≤ C) :
    ‖P‖ ≤ (1+C) * ∑ i : Fin 2, ∑ j : Fin 2, ‖Matrix.single i j (1 : ℂ)‖ := by
  obtain ⟨h01,h10,hd⟩ := jmProjector_test_values P
  have htr : P 0 0 + P 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using ht
  have hs₀ : P 0 0 = (1 + (P * jmProjectorTestMatrix 2).trace) / 2 := by
    rw [hd, ← htr]
    ring
  have hs₁ : P 1 1 = (1 - (P * jmProjectorTestMatrix 2).trace) / 2 := by
    rw [hd, ← htr]
    ring
  have hentry (i j : Fin 2) : ‖P i j‖ ≤ 1+C := by
    fin_cases i <;> fin_cases j
    · change ‖P 0 0‖ ≤ _
      rw [hs₀, norm_div, Complex.norm_ofNat]
      exact (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans
        (by simp only [norm_one]; linarith [h 2])
    · exact (by simpa only [h01] using h 0 : ‖P 0 1‖ ≤ C).trans (by linarith)
    · exact (by simpa only [h10] using h 1 : ‖P 1 0‖ ≤ C).trans (by linarith)
    · change ‖P 1 1‖ ≤ _
      rw [hs₁, norm_div, Complex.norm_ofNat]
      exact (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)).trans
        (by simp only [norm_one]; linarith [h 2])
  have he : P = ∑ i : Fin 2, ∑ j : Fin 2, (P i j) • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single P]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  nth_rw 1 [he]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hentry i j) (norm_nonneg _)

/-- Projector built directly from the analytic ordered period product. -/
def jmAnalyticPeriodProjector (A : ℂ → TransferMatrix) (ξ : ℝ) (q : ℕ) (z : ℂ) :
    TransferMatrix :=
  let M := analyticShiftProduct A ξ q z
  jmExpandingProjector M (jmTraceExpandingRoot M.trace)

/-- Circle slice of the analytic expanding projector. Outside the
analytic strip it is not used. -/
def jmAnalyticPeriodProjectorSlice {l r : ℝ} (A : ℂ → TransferMatrix)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (ξ : ℝ) (q : ℕ) (y : ℝ) : PhaseCircle → TransferMatrix :=
  if h : y ∈ Ioo l r then jmPeriodExpandingProjector
    (analyticShiftCircleTransfer A y h hper) (ξ : PhaseCircle) q else 0

private theorem jmAnalyticPeriodProjectorSlice_repr {l r : ℝ} (A : ℂ → TransferMatrix)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (ξ : ℝ) (q : ℕ) {y : ℝ} (hy : y ∈ Ioo l r) (x : ℝ) :
    jmAnalyticPeriodProjectorSlice A hper ξ q y (x : PhaseCircle) =
      jmAnalyticPeriodProjector A ξ q ((x : ℂ)+(y : ℂ)*Complex.I) := by
  rw [jmAnalyticPeriodProjectorSlice, dite_eq_left hy, jmPeriodExpandingProjector,
    analyticShiftProduct_repr hper ξ hy q x]
  rfl

/-- Uniform parameter-disk control of the exact periodic projector tests
bounds the analytic period projector throughout the smaller strip.
All constants are fixed by strip widths and the common parameter disks;
there is no dependence on the denominator. -/
theorem jm_analytic_period_projector_uniform_from_disks {l r b d R M : ℝ}
    (hd : 0 ≤ d) (hb : d < b) (hla : l < -b) (har : b < r) (hR : 0 < R)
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
        (fun z _ => hper z) ξ q y φ * jmProjectorFourierTest i k u φ).trace).re ∂μ₀) :
    ∀ z : ℂ, |z.im| ≤ d →
      let C := Real.exp (2*M)/R
      let s := Real.exp (-(b-d))
      ‖jmAnalyticPeriodProjector A ξ q z‖ ≤
        (1 + (C + 2*C*s/(1-s))) * ∑ i : Fin 2, ∑ j : Fin 2, ‖Matrix.single i j (1 : ℂ)‖ := by
  let F := jmAnalyticPeriodProjector A ξ q
  let N := analyticShiftProduct A ξ q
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
    jmAnalyticPeriodProjectorSlice_repr A hp ξ q (hmem y hy) x
  have hP (y : ℝ) (hy : |y| ≤ b) : Continuous (P y) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun x : ℝ => P y x)
    simp_rw [hrep y hy]
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hF' _ (by simpa [Complex.mul_im] using hy)).continuousAt.comp
      (Complex.continuous_ofReal.add continuous_const).continuousAt
  intro z hz
  have hz' : (z.re : ℂ)+(z.im : ℂ)*Complex.I = z := by apply Complex.ext <;> simp
  have hdN : (N z).det = 1 := by
    have hd' (n : ℕ) : (analyticShiftProduct A ξ n z).det = 1 := by
      induction n with
      | zero => simp [analyticShiftProduct]
      | succ n ih =>
        rw [analyticShiftProduct, Matrix.det_mul, ih,
          hdet _ (hmem _ (by simpa using hz.trans hb.le)), one_mul]
    exact hd' q
  obtain ⟨hroot,htrace⟩ := jmTraceExpandingRoot_spec (hsep z (hz.trans hb.le))
  have htr : (F z).trace = 1 := (jmExpandingProjector_spec (N z) hdN htrace hroot).1
  apply jm_projector_norm_of_test_bound (F z) htr
  · have hh : 0 < 1 - Real.exp (-(b-d)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    positivity
  · intro i
    have h := jm_projector_tested_uniform_from_disks hd hb hR hF hFp hrep hP hdisks
      i hz (z.re : PhaseCircle)
    rwa [hrep z.im (hz.trans hb.le) z.re, hz'] at h

/-- A genuinely harmonic real-valued parameter disk supplies the holomorphic
witness for the Fourier test, with its real-axis derivative unchanged. -/
theorem jm_projector_test_holomorphic_witness_of_harmonic {U : ℂ → ℝ} {R M d : ℝ}
    (hR : 0 < R) (hU : InnerProductSpace.HarmonicOnNhd U (Metric.ball 0 (2*R)))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |U z| ≤ M)
    (hd : HasDerivAt (fun t : ℝ => U (t : ℂ)) d 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 (2*R)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, |(H z).re| ≤ M) ∧
      (deriv H 0).re = d := by
  obtain ⟨H,hH,heq⟩ := hU.exists_analyticOnNhd_ball_re_eq
  have h0 : (0 : ℂ) ∈ Metric.ball 0 (2*R) := Metric.mem_ball_self (by positivity)
  have ht : HasDerivAt H (deriv H 0) ((0 : ℝ) : ℂ) := by
    simpa using (hH 0 h0).differentiableAt.hasDerivAt
  have hr := ht.real_of_complex
  have he : (fun t : ℝ => U (t : ℂ)) =ᶠ[𝓝 0] (fun t : ℝ => (H (t : ℂ)).re) := by
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
    have h0' : ((0 : ℝ) : ℂ) ∈ Metric.ball 0 (2*R) := by simpa only [Complex.ofReal_zero] using h0
    filter_upwards [hc (Metric.isOpen_ball.mem_nhds h0')]
      with t ht
    exact (heq ht).symm
  refine ⟨H,hH.differentiableOn, ?_,(hr.congr_of_eventuallyEq he).unique hd⟩
  intro z hz
  have hEq : (H z).re = U z := heq (Metric.closedBall_subset_ball (by linarith : R < 2*R) hz)
  rw [hEq]
  exact hM z hz

end ExtendedHarper
