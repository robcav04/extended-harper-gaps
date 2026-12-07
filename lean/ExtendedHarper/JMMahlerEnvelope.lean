import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! Uniform comparison of the circle average of the positive logarithm with
the largest coefficient, the finite polynomial estimate behind Avila §2,
(arXiv:0905.3902, (10)–(12)). -/

noncomputable section

namespace ExtendedHarper

open Polynomial Real MeasureTheory

/-- The largest positive logarithm among the first `D+1` coefficients. -/
def jmPolynomialEnvelope (P : Polynomial ℂ) (D : ℕ) : ℝ :=
  (Finset.range (D+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ D)⟩ fun k => log⁺ ‖P.coeff k‖

/-- The unit-circle average of the positive part of the logarithm of the modulus. -/
def jmPolynomialPositiveLogMean (P : Polynomial ℂ) : ℝ :=
  circleAverage (fun z => log⁺ ‖P.eval z‖) 0 1

private theorem jmPolynomialPositiveLog_circleIntegrable (P : Polynomial ℂ) :
    CircleIntegrable (fun z => log⁺ ‖P.eval z‖) 0 1 := by
  change IntervalIntegrable (fun x => log⁺ ‖P.eval (circleMap 0 1 x)‖) volume 0 (2 * π)
  exact (continuous_posLog.comp (P.continuous.comp (continuous_circleMap 0 1)).norm).intervalIntegrable ..

private theorem jmPolynomial_posLog_mahler_le_mean (P : Polynomial ℂ) :
    log⁺ P.mahlerMeasure ≤ jmPolynomialPositiveLogMean P := by
  rw [posLog, ← logMahlerMeasure_eq_log_MahlerMeasure]
  apply max_le
  · exact circleAverage_nonneg_of_nonneg (fun _ _ => posLog_nonneg)
  · exact circleAverage_mono P.intervalIntegrable_mahlerMeasure
      (jmPolynomialPositiveLog_circleIntegrable P) (fun _ _ => le_max_right _ _)

/-- Mignotte's coefficient bound gives the lower comparison with an error
depending only on the degree bound. -/
theorem jmPolynomialEnvelope_le_mean_add_degree (P : Polynomial ℂ)
    {D : ℕ} (hD : P.natDegree ≤ D) :
    jmPolynomialEnvelope P D ≤ jmPolynomialPositiveLogMean P + (D : ℝ) * log 2 := by
  unfold jmPolynomialEnvelope
  apply Finset.sup'_le
  intro k _
  have hchoose : (P.natDegree.choose k : ℝ) ≤ (2 : ℝ)^D := by
    exact_mod_cast (Nat.choose_le_two_pow P.natDegree k).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hD)
  have hn := (P.norm_coeff_le_choose_mul_mahlerMeasure k).trans
    (mul_le_mul_of_nonneg_right hchoose P.mahlerMeasure_nonneg)
  calc
    log⁺ ‖P.coeff k‖ ≤ log⁺ ((2 : ℝ)^D * P.mahlerMeasure) :=
      posLog_le_posLog ((by norm_num : (-1 : ℝ) ≤ 0).trans (norm_nonneg _)) hn
    _ ≤ (D : ℝ) * log 2 + log⁺ P.mahlerMeasure := by
      simpa only [posLog_pow, posLog_eq_log (show (1 : ℝ) ≤ |2| by norm_num)] using
        (posLog_mul (x := (2 : ℝ)^D) (y := P.mahlerMeasure))
    _ ≤ _ := by
      rw [add_comm (jmPolynomialPositiveLogMean P)]
      exact add_le_add_right (jmPolynomial_posLog_mahler_le_mean P) _

/-- The triangle inequality gives the upper comparison with a logarithmic
error in the number of coefficients. -/
theorem jmPolynomialMean_le_envelope_add_log_degree (P : Polynomial ℂ)
    {D : ℕ} (hD : P.natDegree ≤ D) :
    jmPolynomialPositiveLogMean P ≤ jmPolynomialEnvelope P D + log ((D : ℝ)+1) := by
  apply circleAverage_mono_on_of_le_circle (jmPolynomialPositiveLog_circleIntegrable P)
  intro z hz
  have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hcoeff (k : ℕ) (hk : k ∈ Finset.range (D+1)) :
      ‖P.coeff k‖ ≤ exp (jmPolynomialEnvelope P D) := by
    have hs : log⁺ ‖P.coeff k‖ ≤ jmPolynomialEnvelope P D := Finset.le_sup' (fun i => log⁺ ‖P.coeff i‖) hk
    rw [posLog_eq_log_max_one (norm_nonneg _)] at hs
    have hs' := Real.exp_le_exp.mpr hs
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hs'
    exact (le_max_right _ _).trans hs'
  have he : ‖P.eval z‖ ≤ ((D : ℝ)+1) * exp (jmPolynomialEnvelope P D) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hD) z]
    calc
      ‖∑ k ∈ Finset.range (D+1), P.coeff k * z^k‖ ≤
          ∑ k ∈ Finset.range (D+1), ‖P.coeff k * z^k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (D+1), exp (jmPolynomialEnvelope P D) := by
        apply Finset.sum_le_sum
        intro k hk
        simpa only [norm_mul, norm_pow, hz', one_pow, mul_one] using hcoeff k hk
      _ = _ := by simp
  have henv : 0 ≤ jmPolynomialEnvelope P D := by
    exact posLog_nonneg.trans
      (Finset.le_sup' (fun i => log⁺ ‖P.coeff i‖) (Finset.mem_range.mpr (Nat.zero_lt_succ D)))
  calc
    log⁺ ‖P.eval z‖ ≤ log⁺ ((D : ℝ)+1) + log⁺ (exp (jmPolynomialEnvelope P D)) :=
      (posLog_le_posLog ((by norm_num : (-1 : ℝ) ≤ 0).trans (norm_nonneg _)) he).trans posLog_mul
    _ = _ := by
      rw [posLog_eq_log (show 1 ≤ |(D : ℝ)+1| by
        rw [abs_of_nonneg (by positivity)]
        exact le_add_of_nonneg_left (Nat.cast_nonneg D))]
      rw [posLog, log_exp, max_eq_right henv, add_comm]

end ExtendedHarper
