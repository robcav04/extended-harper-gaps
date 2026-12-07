import ExtendedHarper.JMRegularProjectorBound
import ExtendedHarper.JMStripExponentialPerturbation

/-! Shift-centered analytic Fourier tests and their precise damping at the
center. A fixed neighborhood width bounds every Fourier mode uniformly. -/
noncomputable section
namespace ExtendedHarper
open Set Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
local notation "T" => PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def jmFourierDamping (w : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-w*(k.natAbs : ℝ))

/-- Analytic lift centered at y; its modulus is controlled on the
whole translated strip |im(z)-y| ≤ w. -/
def jmShiftedFourierLift (y w : ℝ) (k : ℤ) (u : ℂ)
    (U : TransferMatrix) (z : ℂ) : TransferMatrix :=
  ((jmFourierDamping w k : ℂ)*u*
    Complex.exp (-(k : ℂ)*Complex.I*(z-(y : ℂ)*Complex.I))) • U

theorem jmShiftedFourierLift_entire (y w : ℝ) (k : ℤ) (u : ℂ) (U : TransferMatrix) :
    AnalyticOnNhd ℂ (jmShiftedFourierLift y w k u U) univ := by
  intro z _
  exact ((analyticAt_const.mul
    ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).cexp)).smul analyticAt_const :
    AnalyticAt ℂ (fun z => ((jmFourierDamping w k : ℂ)*u*
      Complex.exp (-(k : ℂ)*Complex.I*(z-(y : ℂ)*Complex.I))) • U) z)

theorem jmShiftedFourierLift_periodic (y w : ℝ) (k : ℤ) (u : ℂ) (U : TransferMatrix) :
    Function.Periodic (jmShiftedFourierLift y w k u U) (T : ℂ) := by
  intro z
  have he : Complex.exp (-(k : ℂ) * Complex.I * (T : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (-k) using 2
    simp only [Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, PhasePeriod]
    ring
  unfold jmShiftedFourierLift
  rw [add_sub_right_comm, mul_add, Complex.exp_add, he, mul_one]

theorem jmShiftedFourierLift_trace_zero (y w : ℝ) (k : ℤ) (u : ℂ) {U : TransferMatrix}
    (hU : U.trace = 0) (z : ℂ) : (jmShiftedFourierLift y w k u U z).trace = 0 := by
  simp [jmShiftedFourierLift, Matrix.trace_smul, hU]

theorem jmShiftedFourierLift_norm_le (y w : ℝ) (k : ℤ) (u : ℂ) (U : TransferMatrix)
    {z : ℂ} (hz : |z.im-y| ≤ w) :
    ‖jmShiftedFourierLift y w k u U z‖ ≤ ‖u‖ * ‖U‖ := by
  have hre : (-(k : ℂ)*Complex.I*(z-(y : ℂ)*Complex.I)).re = (k : ℝ)*(z.im-y) := by
    simp [Complex.mul_re, Complex.mul_im]
  have hk : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  unfold jmShiftedFourierLift
  simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, jmFourierDamping,
    abs_of_pos (Real.exp_pos _), Complex.norm_exp, hre]
  have hpow : Real.exp (-w*(k.natAbs : ℝ))*Real.exp ((k : ℝ)*(z.im-y)) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hz (abs_nonneg (k : ℝ))
    calc
      _ ≤ -w*(k.natAbs : ℝ) + |(k : ℝ)*(z.im-y)| :=
        add_le_add_right (le_abs_self _) _
      _ ≤ 0 := by rw [abs_mul, hk] at *; nlinarith
  have h := mul_le_mul_of_nonneg_right hpow (mul_nonneg (norm_nonneg u) (norm_nonneg U))
  calc
    _ = (Real.exp (-w*(k.natAbs : ℝ))*Real.exp ((k : ℝ)*(z.im-y)))*(‖u‖*‖U‖) := by ring
    _ ≤ _ := by simpa using h

theorem jmShiftedFourierLift_center (y w : ℝ) (k : ℤ) (u : ℂ)
    (i : Fin 3) (x : ℝ) :
    jmShiftedFourierLift y w k u (jmProjectorTestMatrix i)
      ((x : ℂ)+(y : ℂ)*Complex.I) =
      (jmFourierDamping w k : ℂ) • jmProjectorFourierTest i k u (x : PhaseCircle) := by
  have hf : fourier (-k) (x : PhaseCircle) = Complex.exp (-(k : ℂ)*Complex.I*(x : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    simp only [PhasePeriod, Complex.ofReal_mul, Complex.ofReal_ofNat, Int.cast_neg]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [jmShiftedFourierLift, add_sub_cancel_right, jmProjectorFourierTest, hf, smul_smul]
  rw [mul_assoc]

/-- A uniform bound works simultaneously for the three fixed trace tests,
all integer frequencies, and all unit rotations of their Fourier phases. -/
theorem jmShiftedFourierLift_finite_test_bound :
    ∃ B ≥ (0 : ℝ), ∀ (y w : ℝ) (k : ℤ) (u : ℂ) (i : Fin 3) {z : ℂ},
      ‖u‖ = 1 → |z.im-y| ≤ w →
      ‖jmShiftedFourierLift y w k u (jmProjectorTestMatrix i) z‖ ≤ B := by
  let B : ℝ := ∑ i : Fin 3, ‖jmProjectorTestMatrix i‖
  refine ⟨B,Finset.sum_nonneg (fun i _ => norm_nonneg _),fun y w k u i {z} hu hz => ?_⟩
  have h := jmShiftedFourierLift_norm_le y w k u (jmProjectorTestMatrix i) hz
  rw [hu, one_mul] at h
  exact h.trans (Finset.single_le_sum (f := fun i => ‖jmProjectorTestMatrix i‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ i))

/-- The translated analytic exponential test is uniformly close to the
base family on the entire local strip, with no dependence on k, i or u.
The center can in particular be -b or b, with w<b for decay. -/
theorem jmShiftedFourier_uniform_exponential (y w M ε : ℝ)
    (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {A : ℂ → TransferMatrix},
      AnalyticOnNhd ℂ A (analyticDetStrip (y-w) (y+w)) →
      (∀ z ∈ analyticDetStrip (y-w) (y+w), A (z+(T : ℂ)) = A z) →
      (∀ z ∈ analyticDetStrip (y-w) (y+w), (A z).det = 1) →
      (∀ z ∈ analyticDetStrip (y-w) (y+w), ‖A z‖ ≤ M) →
      ∀ (k : ℤ) (u t : ℂ) (i : Fin 3), ‖u‖ = 1 → ‖t‖ < δ →
      let W := jmShiftedFourierLift y w k u (jmProjectorTestMatrix i)
      let F := jmStripExpPerturbation A W t
      AnalyticOnNhd ℂ F (analyticDetStrip (y-w) (y+w)) ∧
      (∀ z ∈ analyticDetStrip (y-w) (y+w), F (z+(T : ℂ)) = F z) ∧
      (∀ z ∈ analyticDetStrip (y-w) (y+w), (F z).det = 1) ∧
      (∀ z ∈ analyticDetStrip (y-w) (y+w), ‖F z - A z‖ < ε) ∧
      (∀ z ∈ analyticDetStrip (y-w) (y+w), ‖F z‖ ≤ M+ε) := by
  obtain ⟨B,hB,hb⟩ := jmShiftedFourierLift_finite_test_bound
  obtain ⟨δ,hδ,hcontrol⟩ :=
    jmStripExpPerturbation_uniform (y-w) (y+w) M B ε hM hB hε
  refine ⟨δ,hδ,fun {A} hAa hAp hAd hAb k u t i hu ht => ?_⟩
  exact hcontrol hAa ((jmShiftedFourierLift_entire y w k u (jmProjectorTestMatrix i)).mono
    (subset_univ _)) hAp
    (fun z _ => jmShiftedFourierLift_periodic y w k u (jmProjectorTestMatrix i) z)
    hAd (fun z _ => jmShiftedFourierLift_trace_zero y w k u
      (jmProjectorTestMatrix_trace_zero i) z) hAb
    (fun z hz => hb y w k u i hu (abs_le.mpr
      ⟨by linarith [hz.1],by linarith [hz.2]⟩)) t ht

end ExtendedHarper
