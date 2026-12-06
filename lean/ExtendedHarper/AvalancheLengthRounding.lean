import ExtendedHarper.AvalancheScaleStep
import ExtendedHarper.TransferInverseBound

/-! A uniform change-of-length bound for the final rounding of a
scale by a remainder shorter than the current block length. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1000000

theorem jacobiCocycle_logNorm_length_step (A : JacobiCocycle) (ω : 𝕋)
    (hdet : ∀ φ, (A φ).det ≠ 0) {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ φ, ‖A φ‖ ≤ K) (hI : ∀ φ, ‖(A φ)⁻¹‖ ≤ K)
    (n : ℕ) (φ : 𝕋) :
    |Real.log ‖jacobiCocycleProduct A ω (n+1) φ‖ -
      Real.log ‖jacobiCocycleProduct A ω n φ‖| ≤ Real.log K := by
  let P := jacobiCocycleProduct A ω n φ
  let Q := jacobiCocycleProduct A ω (n+1) φ
  let T := A (φ+n • ω)
  have hpq : Q = T*P := rfl
  have hqp : P = T⁻¹*Q := by
    rw [hpq,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hdet _))]
  have hP : 0 < ‖P‖ := norm_pos_iff.mpr (fun h => jacobiCocycleProduct_det_ne_zero A ω hdet n φ
    (by change P.det = 0; rw [h,Matrix.det_zero]))
  have hQ : 0 < ‖Q‖ := norm_pos_iff.mpr (fun h => jacobiCocycleProduct_det_ne_zero A ω hdet (n+1) φ
    (by change Q.det = 0; rw [h,Matrix.det_zero]))
  have hp : ‖P‖ ≤ K*‖Q‖ := (congrArg norm hqp).le.trans ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right (hI _) (norm_nonneg _)))
  have hq : ‖Q‖ ≤ K*‖P‖ := (congrArg norm hpq).le.trans ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)))
  have hK₀ := (zero_lt_one.trans_le hK).ne'
  have hlp := Real.log_le_log hP hp
  have hlq := Real.log_le_log hQ hq
  rw [Real.log_mul hK₀ hQ.ne'] at hlp
  rw [Real.log_mul hK₀ hP.ne'] at hlq
  change |Real.log ‖Q‖-Real.log ‖P‖| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hlp,hlq]

theorem jacobiCocycle_logMean_length_le (A : JacobiCocycle) (ω : 𝕋) (hc : Continuous A)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) {K : ℝ} (hK : 2 ≤ K)
    (hA : ∀ φ, ‖A φ‖ ≤ K) (n r : ℕ) :
    |jacobiCocycleLogMean A ω (n+r)-jacobiCocycleLogMean A ω n| ≤ (r : ℝ)*Real.log (8*K) := by
  have hd (φ : 𝕋) : (A φ).det ≠ 0 := norm_ne_zero_iff.mp (by rw [hdet]; norm_num)
  have hi (φ : 𝕋) : ‖(A φ)⁻¹‖ ≤ 8*K := by
    have h := matrix_two_inverse_norm_le (A φ)
    rw [hdet,inv_one,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hA _) (by norm_num))
  have hn (φ : 𝕋) : ‖A φ‖ ≤ 8*K := (hA _).trans (by linarith)
  have hstep (k : ℕ) (φ : 𝕋) :=
    jacobiCocycle_logNorm_length_step A ω hd (by linarith : 1 ≤ 8*K) hn hi k φ
  have hlen (r : ℕ) (φ : 𝕋) :
      |Real.log ‖jacobiCocycleProduct A ω (n+r) φ‖ -
        Real.log ‖jacobiCocycleProduct A ω n φ‖| ≤ (r : ℝ)*Real.log (8*K) := by
    induction r with
    | zero => simp
    | succ r ih =>
      let f (j : ℕ) := Real.log ‖jacobiCocycleProduct A ω j φ‖
      change |f (n+r+1)-f n| ≤ _
      rw [show f (n+r+1)-f n = (f (n+r+1)-f (n+r))+(f (n+r)-f n) by ring]
      exact (abs_add_le ..).trans ((add_le_add (hstep (n+r) φ) ih).trans_eq (by push_cast; ring))
  have hdi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ := by
    simp only [hdet, Real.log_one]
    exact integrable_const _
  have hInt := jacobiCocycleProduct_log_norm_integrable A ω hc (Eventually.of_forall hd) hdi
  have hcmp := integral_mono ((hInt (n+r)).sub (hInt n)).abs
    (integrable_const ((r : ℝ)*Real.log (8*K))) (hlen r)
  have hab := norm_integral_le_integral_norm (μ := μ₀) (fun φ =>
    Real.log ‖jacobiCocycleProduct A ω (n+r) φ‖-Real.log ‖jacobiCocycleProduct A ω n φ‖)
  rw [integral_sub (hInt (n+r)) (hInt n)] at hab
  simp only [Real.norm_eq_abs] at hab
  exact hab.trans (by simpa [integral_const] using hcmp)

theorem finiteGrowth_detOne_length_le (A : JacobiCocycle) (ω : 𝕋) (hc : Continuous A)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) {K : ℝ} (hK : 2 ≤ K)
    (hA : ∀ φ, ‖A φ‖ ≤ K) {n : ℕ} (hn : 0 < n) (r : ℕ) :
    |finiteGrowth A ω (n+r)-finiteGrowth A ω n| ≤
      (r : ℝ)*(Real.log (8*K)+Real.log K)/((n+r : ℕ) : ℝ) := by
  let d := jacobiCocycleLogMean A ω (n+r)-jacobiCocycleLogMean A ω n
  let l := finiteGrowth A ω n
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNR : 0 < ((n+r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : finiteGrowth A ω (n+r)-l = (d-(r : ℝ)*l)/((n+r : ℕ) : ℝ) := by
    dsimp [d,l,finiteGrowth]
    push_cast
    field_simp [hnR.ne',show (n : ℝ)+(r : ℝ) ≠ 0 by positivity]
    <;> ring
  change |finiteGrowth A ω (n+r)-l| ≤ _
  rw [he,abs_div,abs_of_pos hNR]
  apply div_le_div_of_nonneg_right _ hNR.le
  have hr : |(r : ℝ)*l| ≤ (r : ℝ)*Real.log K := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (finiteGrowth_detOne_abs_le A ω hc hK hdet hA hn)
      (Nat.cast_nonneg _)
  exact (abs_sub ..).trans ((add_le_add (jacobiCocycle_logMean_length_le A ω hc hdet hK hA n r) hr).trans_eq
    (by ring))

#print axioms finiteGrowth_detOne_length_le
end ExtendedHarper
