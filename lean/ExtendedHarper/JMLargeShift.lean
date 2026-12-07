import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.MetricSpace.UniformConvergence
import ExtendedHarper.JacobiPeriodicGrowth

/-! The high-imaginary-phase limit in Jitomirskaya–Marx (4.6)–(4.8).
The growing negative Fourier character must be removed as well as the
real exponential factor to obtain a constant cocycle. -/

noncomputable section

namespace ExtendedHarper
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ENNReal
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

private def jmPositiveWave (z : ℂ) : ℂ := Complex.exp (2*(Real.pi : ℂ)*Complex.I*z)
private def jmNegativeWave (z : ℂ) : ℂ := Complex.exp (-(2*(Real.pi : ℂ)*Complex.I*z))

private theorem jmPositiveWave_add (z w : ℂ) :
    jmPositiveWave (z+w) = jmPositiveWave z * jmPositiveWave w := by
  unfold jmPositiveWave
  rw [mul_add, Complex.exp_add]

private theorem jmNegativeWave_add (z w : ℂ) :
    jmNegativeWave (z+w) = jmNegativeWave z * jmNegativeWave w := by
  unfold jmNegativeWave
  rw [mul_add, neg_add, Complex.exp_add]

private theorem jmWaves_cancel (z : ℂ) :
    jmPositiveWave z * jmNegativeWave z = 1 := by
  simp [jmPositiveWave, jmNegativeWave, ← Complex.exp_add]

/-- The forward Laurent bond of the normalized extended Harper model. -/
def jmBond (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (z : ℂ) : ℂ :=
  (ℓ₃ : ℂ)*jmNegativeWave (z+(β : ℂ)/2) + (ℓ₂ : ℂ) +
    (ℓ₁ : ℂ)*jmPositiveWave (z+(β : ℂ)/2)

/-- The holomorphic extension of the conjugate of the preceding bond (not the complex
conjugate of the nonreal value of the forward bond). -/
def jmPreviousBond (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (z : ℂ) : ℂ :=
  (ℓ₃ : ℂ)*jmPositiveWave (z-(β : ℂ)/2) + (ℓ₂ : ℂ) +
    (ℓ₁ : ℂ)*jmNegativeWave (z-(β : ℂ)/2)

/-- First-harmonic undivided transfer in the phase measured in turns. -/
def jmTransfer (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) : M₂ :=
  !![E-2*Complex.cos (2*(Real.pi : ℂ)*z), -jmPreviousBond ℓ₁ ℓ₂ ℓ₃ β z;
    jmBond ℓ₁ ℓ₂ ℓ₃ β z, 0]

/-- The retained coefficient for positive imaginary shifts. -/
def jmLeadingPlus (ℓ₁ ℓ₃ β : ℝ) : M₂ :=
  !![-1, -(ℓ₁ : ℂ)*jmPositiveWave ((β : ℂ)/2);
    (ℓ₃ : ℂ)*jmNegativeWave ((β : ℂ)/2), 0]

/-- The coefficient of the opposite Fourier character. -/
def jmLeadingMinus (ℓ₁ ℓ₃ β : ℝ) : M₂ :=
  !![-1, -(ℓ₃ : ℂ)*jmNegativeWave ((β : ℂ)/2);
    (ℓ₁ : ℂ)*jmPositiveWave ((β : ℂ)/2), 0]

def jmConstant (ℓ₂ : ℝ) (E : ℂ) : M₂ := !![E, -(ℓ₂ : ℂ); (ℓ₂ : ℂ), 0]

private theorem jmWaves_sum_cos (z : ℂ) :
    2*Complex.cos (2*(Real.pi : ℂ)*z) = jmPositiveWave z + jmNegativeWave z := by
  rw [Complex.cos]
  unfold jmPositiveWave jmNegativeWave
  have h₁ : 2*(Real.pi : ℂ)*z*Complex.I = 2*(Real.pi : ℂ)*Complex.I*z := by ring
  have h₂ : -(2*(Real.pi : ℂ)*z)*Complex.I = -(2*(Real.pi : ℂ)*Complex.I*z) := by ring
  rw [h₁,h₂]
  ring

private theorem jmPositiveWave_neg (z : ℂ) : jmPositiveWave (-z) = jmNegativeWave z := by
  rw [jmPositiveWave, jmNegativeWave, mul_neg]

private theorem jmNegativeWave_neg (z : ℂ) : jmNegativeWave (-z) = jmPositiveWave z := by
  rw [jmNegativeWave, jmPositiveWave, mul_neg, neg_neg]

theorem jmTransfer_modes (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    jmTransfer ℓ₁ ℓ₂ ℓ₃ β E z =
      jmNegativeWave z • jmLeadingPlus ℓ₁ ℓ₃ β + jmConstant ℓ₂ E +
        jmPositiveWave z • jmLeadingMinus ℓ₁ ℓ₃ β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jmTransfer, jmLeadingPlus, jmLeadingMinus, jmConstant,
      jmBond, jmPreviousBond, jmPositiveWave_add, jmNegativeWave_add,
      sub_eq_add_neg, jmPositiveWave_neg, jmNegativeWave_neg, jmWaves_sum_cos] <;> ring

def jmDamping (y : ℝ) : ℝ := Real.exp (-(2*Real.pi*y))

private theorem jmPositiveWave_imagShift (z : ℂ) (y : ℝ) :
    jmPositiveWave (z+(y : ℂ)*Complex.I) = (jmDamping y : ℂ)*jmPositiveWave z := by
  rw [jmPositiveWave_add, mul_comm, jmPositiveWave, jmDamping, Complex.ofReal_exp]
  congr 1
  congr 1
  push_cast
  calc
    _ = 2*(Real.pi : ℂ)*(y : ℂ)*(Complex.I*Complex.I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

private theorem jmNegativeWave_imagShift (z : ℂ) (y : ℝ) :
    jmNegativeWave (z+(y : ℂ)*Complex.I) = ((jmDamping y : ℂ)⁻¹)*jmNegativeWave z := by
  rw [jmNegativeWave_add, mul_comm, jmNegativeWave, jmDamping, Complex.ofReal_exp,
    ← Complex.exp_neg]
  congr 1
  congr 1
  push_cast
  calc
    _ = -(2*(Real.pi : ℂ)*(y : ℂ)*(Complex.I*Complex.I)) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- The real exponential alone leaves the negative phase character in front
of the leading matrix. The equality identifies every decaying term. -/
theorem jmTransfer_damped_expansion (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) (z : ℂ) :
    (jmDamping y : ℂ) • jmTransfer ℓ₁ ℓ₂ ℓ₃ β E (z+(y : ℂ)*Complex.I) =
      jmNegativeWave z • jmLeadingPlus ℓ₁ ℓ₃ β +
        (jmDamping y : ℂ) • jmConstant ℓ₂ E +
        ((jmDamping y : ℂ)^2*jmPositiveWave z) • jmLeadingMinus ℓ₁ ℓ₃ β := by
  have hd : (jmDamping y : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos (-(2*Real.pi*y))).ne'
  rw [jmTransfer_modes, jmPositiveWave_imagShift, jmNegativeWave_imagShift,
    smul_add, smul_add, smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul,
    ← mul_assoc, ← pow_two]

/-- Remove both the real exponential growth and the leading character. -/
def jmDemodulated (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) (z : ℂ) : M₂ :=
  jmPositiveWave z • ((jmDamping y : ℂ) •
    jmTransfer ℓ₁ ℓ₂ ℓ₃ β E (z+(y : ℂ)*Complex.I))

theorem jmDemodulated_expansion (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) (z : ℂ) :
    jmDemodulated ℓ₁ ℓ₂ ℓ₃ β E y z =
      jmLeadingPlus ℓ₁ ℓ₃ β +
        ((jmDamping y : ℂ)*jmPositiveWave z) • jmConstant ℓ₂ E +
        ((jmDamping y : ℂ)^2*(jmPositiveWave z)^2) • jmLeadingMinus ℓ₁ ℓ₃ β := by
  rw [jmDemodulated, jmTransfer_damped_expansion, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, jmWaves_cancel, one_smul,
    mul_comm (jmPositiveWave z) (jmDamping y : ℂ), mul_left_comm,
    ← pow_two]

/-- Use the damping parameter itself as coordinate, so the limiting family
at zero belongs to the same analytic common-strip family as finite shifts. -/
def jmReducedFamily (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E q z : ℂ) : M₂ :=
  jmLeadingPlus ℓ₁ ℓ₃ β + (q*jmPositiveWave z) • jmConstant ℓ₂ E +
    (q^2*(jmPositiveWave z)^2) • jmLeadingMinus ℓ₁ ℓ₃ β

theorem jmReducedFamily_at_damping (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (y : ℝ) (z : ℂ) :
    jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E (jmDamping y : ℂ) z =
      jmDemodulated ℓ₁ ℓ₂ ℓ₃ β E y z :=
  (jmDemodulated_expansion ℓ₁ ℓ₂ ℓ₃ β E y z).symm

@[simp] theorem jmReducedFamily_zero (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E 0 z = jmLeadingPlus ℓ₁ ℓ₃ β := by
  simp [jmReducedFamily]

theorem jmReducedFamily_periodic (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E q : ℂ) :
    Function.Periodic (jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E q) 1 := by
  intro z
  have he : jmPositiveWave 1 = 1 := by
    unfold jmPositiveWave
    simpa only [mul_one] using Complex.exp_two_pi_mul_I
  rw [jmReducedFamily, jmReducedFamily, jmPositiveWave_add, he, mul_one]

theorem jmReducedFamily_joint_continuous (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) :
    Continuous (Function.uncurry (jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E)) := by
  unfold Function.uncurry jmReducedFamily jmPositiveWave
  fun_prop

theorem jmReducedFamily_entire (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E q : ℂ) :
    AnalyticOnNhd ℂ (jmReducedFamily ℓ₁ ℓ₂ ℓ₃ β E q) Set.univ := by
  intro z _
  unfold jmReducedFamily jmPositiveWave
  fun_prop

theorem jmDamping_tendsto_zero : Tendsto jmDamping atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have hp : 0 < 2*Real.pi := by positivity
  exact tendsto_neg_atTop_atBot.comp
    ((tendsto_const_mul_atTop_of_pos hp).mpr (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))

theorem jmLeadingPlus_charpoly (ℓ₁ ℓ₃ β : ℝ) :
    (jmLeadingPlus ℓ₁ ℓ₃ β).charpoly =
      Polynomial.X^2+Polynomial.X+Polynomial.C ((ℓ₁ : ℂ)*ℓ₃) := by
  rw [Matrix.charpoly_fin_two]
  have hdet : (jmLeadingPlus ℓ₁ ℓ₃ β).det = (ℓ₁ : ℂ)*ℓ₃ := by
    simp [jmLeadingPlus, Matrix.det_fin_two]
    calc
      _ = (ℓ₁ : ℂ)*(ℓ₃ : ℂ)*(jmPositiveWave ((β : ℂ)/2)*jmNegativeWave ((β : ℂ)/2)) := by ring
      _ = _ := by rw [jmWaves_cancel, mul_one]
  rw [hdet]
  simp [jmLeadingPlus, Matrix.trace, Fin.sum_univ_two, sub_eq_add_neg]

/-- The spectrum of the limiting matrix consists of the two quadratic roots. -/
theorem jmLeadingPlus_spectrum (ℓ₁ ℓ₃ β : ℝ) (d : ℂ)
    (hd : d^2 = 1-4*(ℓ₁ : ℂ)*ℓ₃) :
    spectrum ℂ (jmLeadingPlus ℓ₁ ℓ₃ β) =
      {(-1+d)/2, (-1-d)/2} := by
  ext z
  rw [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, jmLeadingPlus_charpoly]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    isUnit_iff_ne_zero, not_ne_iff]
  have he : z^2+z+(ℓ₁ : ℂ)*ℓ₃ = (z-(-1+d)/2)*(z-(-1-d)/2) := by
    linear_combination hd/4
  rw [he, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp

theorem jmLeadingPlus_spectralRadius_max (ℓ₁ ℓ₃ β : ℝ) (d : ℂ)
    (hd : d^2 = 1-4*(ℓ₁ : ℂ)*ℓ₃) :
    spectralRadius ℂ (jmLeadingPlus ℓ₁ ℓ₃ β) =
      max (‖((-1+d)/2 : ℂ)‖₊ : ℝ≥0∞) (‖((-1-d)/2 : ℂ)‖₊ : ℝ≥0∞) := by
  rw [spectralRadius_eq_of_unital, jmLeadingPlus_spectrum _ _ _ d hd]
  refine le_antisymm (iSup_le fun z => iSup_le fun hz => ?_) ?_
  · have h : z = (-1+d)/2 ∨ z = (-1-d)/2 := by simpa using hz
    rcases h with h|h
    · rw [h]
      exact le_max_left _ _
    · rw [h]
      exact le_max_right _ _
  · apply max_le
    · exact le_iSup_of_le ((-1+d)/2) (le_iSup_of_le (by simp) le_rfl)
    · exact le_iSup_of_le ((-1-d)/2) (le_iSup_of_le (by simp) le_rfl)

/-- A nonnegative-real-part square root of the real discriminant. -/
def jmDiscriminantRoot (ℓ₁ ℓ₃ : ℝ) : ℂ :=
  let r := 1-4*ℓ₁*ℓ₃
  if 0 ≤ r then (Real.sqrt r : ℂ) else Complex.I * (Real.sqrt (-r) : ℂ)

theorem jmDiscriminantRoot_sq (ℓ₁ ℓ₃ : ℝ) :
    jmDiscriminantRoot ℓ₁ ℓ₃ ^ 2 = 1-4*(ℓ₁ : ℂ)*ℓ₃ := by
  unfold jmDiscriminantRoot
  dsimp only
  split
  · rename_i h
    have hs := Real.sq_sqrt h
    exact_mod_cast hs
  · rename_i h
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring

theorem jmDiscriminantRoot_re_nonneg (ℓ₁ ℓ₃ : ℝ) :
    0 ≤ (jmDiscriminantRoot ℓ₁ ℓ₃).re := by
  unfold jmDiscriminantRoot
  dsimp only
  split
  · exact Real.sqrt_nonneg _
  · simp [Complex.mul_re]

private theorem jm_minusRoot_norm_le (d : ℂ) (h : 0 ≤ d.re) :
    ‖((-1+d)/2 : ℂ)‖ ≤ ‖((-1-d)/2 : ℂ)‖ := by
  rw [norm_div, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    neg_zero, zero_add, zero_sub]
  nlinarith

/-- The explicit spectral radius used in JM (4.11), also valid when one
diagonal coefficient vanishes. -/
theorem jmLeadingPlus_spectralRadius (ℓ₁ ℓ₃ β : ℝ) :
    (spectralRadius ℂ (jmLeadingPlus ℓ₁ ℓ₃ β)).toReal =
      ‖((1+jmDiscriminantRoot ℓ₁ ℓ₃)/2 : ℂ)‖ := by
  let d := jmDiscriminantRoot ℓ₁ ℓ₃
  rw [jmLeadingPlus_spectralRadius_max _ _ _ d (jmDiscriminantRoot_sq ℓ₁ ℓ₃)]
  have hle : (‖((-1+d)/2 : ℂ)‖₊ : ℝ≥0∞) ≤ (‖((-1-d)/2 : ℂ)‖₊ : ℝ≥0∞) := by
    exact_mod_cast jm_minusRoot_norm_le d (jmDiscriminantRoot_re_nonneg ℓ₁ ℓ₃)
  rw [max_eq_right hle, ENNReal.coe_toReal]
  change ‖((-1-d)/2 : ℂ)‖ = _
  rw [show ((-1-d)/2 : ℂ) = -((1+d)/2) by ring, norm_neg]

private theorem jmLeadingPlus_reverse (ℓ₁ ℓ₃ β : ℝ) :
    jmLeadingPlus ℓ₃ ℓ₁ (-β) = jmLeadingMinus ℓ₁ ℓ₃ β := by
  simp [jmLeadingPlus, jmLeadingMinus, Complex.ofReal_neg, neg_div,
    jmPositiveWave_neg, jmNegativeWave_neg]

private theorem jmLeadingMinus_reverse (ℓ₁ ℓ₃ β : ℝ) :
    jmLeadingMinus ℓ₃ ℓ₁ (-β) = jmLeadingPlus ℓ₁ ℓ₃ β := by
  simpa only [neg_neg] using (jmLeadingPlus_reverse ℓ₃ ℓ₁ (-β)).symm

/-- Reversing the complex phase swaps the first harmonics, including the midpoint phases
on the conjugate preceding bond. -/
theorem jmTransfer_reverse (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    jmTransfer ℓ₁ ℓ₂ ℓ₃ β E z = jmTransfer ℓ₃ ℓ₂ ℓ₁ (-β) E (-z) := by
  rw [jmTransfer_modes ℓ₁, jmTransfer_modes ℓ₃, jmNegativeWave_neg,
    jmPositiveWave_neg, jmLeadingPlus_reverse, jmLeadingMinus_reverse]
  abel

end ExtendedHarper
