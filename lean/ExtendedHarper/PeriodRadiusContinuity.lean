import ExtendedHarper.PeriodicJacobiJensen
import Mathlib.Analysis.InnerProductSpace.Basic

/-! A continuous expression for the period spectral radius when the
determinant is the square of the nonnegative bond product. The
distances to the two foci avoid choosing a quadratic root. -/

noncomputable section
namespace ExtendedHarper
open Real
open scoped Matrix Matrix.Norms.L2Operator ENNReal

def periodRadiusFromTrace (a : ℝ) (t : ℂ) : ℝ :=
  let h := (‖t+2*(a : ℂ)‖ + ‖t-2*(a : ℂ)‖)/4
  h + Real.sqrt (h^2-a^2)

theorem continuous_periodRadiusFromTrace :
    Continuous (fun x : ℝ × ℂ => periodRadiusFromTrace x.1 x.2) := by
  unfold periodRadiusFromTrace
  fun_prop

theorem periodRadiusFromTrace_eq (M : TransferMatrix) {a : ℝ} (ha : 0 < a)
    (hd : M.det = ((a^2 : ℝ) : ℂ)) :
    periodRadiusFromTrace a M.trace = (spectralRadius ℂ M).toReal := by
  obtain ⟨w,hw,hr⟩ := spectrum.exists_nnnorm_eq_spectralRadius M
  have hdet : M.det ≠ 0 := by
    rw [hd]; exact_mod_cast pow_ne_zero 2 ha.ne'
  have hw0 : w ≠ 0 := fun h =>
    spectrum.zero_notMem ℂ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)) (h ▸ hw)
  have hc := transferMatrix_spectral_det_zero M hw
  rw [transferMatrix_det_characteristic,hd] at hc
  have hcast : ((a^2 : ℝ) : ℂ) = (a : ℂ)^2 := by push_cast; rfl
  rw [hcast] at hc
  have ht : M.trace = w+(a : ℂ)^2/w := by
    field_simp
    linear_combination -hc
  have hs : (a : ℂ)^2/w ∈ spectrum ℂ M := by
    apply transferMatrix_spectral_mem_of_det_zero M
    rw [transferMatrix_det_characteristic,ht,hd,hcast]
    field_simp
    ring
  have hmax : ‖(a : ℂ)^2/w‖ ≤ ‖w‖ := by
    have hh : (‖(a : ℂ)^2/w‖₊ : ℝ≥0∞) ≤ (‖w‖₊ : ℝ≥0∞) := by
      rw [hr,spectralRadius_eq_of_unital]
      exact le_iSup_of_le _ (le_iSup_of_le hs le_rfl)
    exact_mod_cast (ENNReal.coe_le_coe.mp hh)
  have hwp := norm_pos_iff.mpr hw0
  have hn : ‖(a : ℂ)‖ = a := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [norm_div,norm_pow,hn,div_le_iff₀ hwp] at hmax
  have haw : a ≤ ‖w‖ := by nlinarith
  have he₁ : M.trace+2*(a : ℂ) = (w+(a : ℂ))^2/w := by
    rw [ht]
    field_simp
    ring
  have he₂ : M.trace-2*(a : ℂ) = (w-(a : ℂ))^2/w := by
    rw [ht]
    field_simp
    ring
  have hp : ‖w+(a : ℂ)‖^2+‖w-(a : ℂ)‖^2 = 2*(‖w‖^2+a^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [periodRadiusFromTrace,he₁,he₂,norm_div,norm_div,norm_pow,norm_pow,← add_div,hp]
  let R := ‖w‖
  have hR : 0 < R := hwp
  have hsmall : a^2 / R ≤ R := (div_le_iff₀ hR).2 (by nlinarith)
  have hmean : 2*(R^2+a^2)/R/4 = (R+a^2/R)/2 := by
    field_simp [hR.ne']; norm_num
  change 2*(R^2+a^2)/R/4 + Real.sqrt ((2*(R^2+a^2)/R/4)^2-a^2) = _
  rw [hmean]
  have hsq : ((R+a^2/R)/2)^2-a^2 = ((R-a^2/R)/2)^2 := by
    field_simp [hR.ne']; norm_num
    ring
  rw [hsq,Real.sqrt_sq (by linarith)]
  have hr' : (spectralRadius ℂ M).toReal = R := (congrArg ENNReal.toReal hr).symm
  rw [hr']
  ring

#print axioms periodRadiusFromTrace_eq
end ExtendedHarper
