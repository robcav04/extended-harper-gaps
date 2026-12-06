import ExtendedHarper.JacobiCircleTransfer
import ExtendedHarper.JacobiCocycleEstimates

/-! Existence of the phase-averaged Lyapunov growth limit of the
manuscript's undivided transfer. This step does not assume it is
continuous at irrational flux. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem undividedCircleTransfer_det_ae_ne_zero {C : ℝ} (hC : 0 < C)
    (D x y s α : ℝ) (z : ℂ) :
    ∀ᵐ φ ∂μ₀, (undividedCircleTransfer C D x y s α z φ).det ≠ 0 := by
  filter_upwards [restoringCircleBond_ae_ne_zero hC D x s α] with φ hφ
  rw [undividedCircleTransfer_det,Complex.ofReal_pow]
  exact pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr hφ)

theorem undividedCircleTransfer_log_det_integrable (C D x y s α : ℝ) (z : ℂ) :
    Integrable (fun φ => Real.log ‖(undividedCircleTransfer C D x y s α z φ).det‖) μ₀ := by
  simp_rw [undividedCircleTransfer_log_det]
  exact (restoringCircleBond_log_integrable C D x s α).const_mul 2

theorem undividedCircleTransfer_log_det_mean {C D x y s : ℝ} (α : ℝ) (z : ℂ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) :
    (∫ φ, Real.log ‖(undividedCircleTransfer C D x y s α z φ).det‖ ∂μ₀) = 2*Real.log C := by
  simp_rw [undividedCircleTransfer_log_det]
  rw [integral_const_mul,restoringCircleBond_log_mean α hC hD hx hs]

theorem undividedCircleTransfer_log_product_mean {C D x y s : ℝ} (α : ℝ) (z : ℂ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (n : ℕ) :
    (∫ φ, Real.log ‖(jacobiCocycleProduct (undividedCircleTransfer C D x y s α z)
      (longitudinalRotation α 1) n φ).det‖ ∂μ₀) = (n : ℝ)*(2*Real.log C) := by
  rw [(jacobiCocycleProduct_log_det_mean _ _ (undividedCircleTransfer_det_ae_ne_zero hC D x y s α z)
    (undividedCircleTransfer_log_det_integrable C D x y s α z) n).2,
    undividedCircleTransfer_log_det_mean α z hC hD hx hs]

theorem undividedSubadditive {C : ℝ} (hC : 0 < C) (D x y s α : ℝ) (z : ℂ) :
    Subadditive (jacobiCocycleLogMean (undividedCircleTransfer C D x y s α z)
      (longitudinalRotation α 1)) :=
  jacobiCocycleLogMean_subadditive _ _
    (jacobiCocycleProduct_log_norm_integrable _ _
      (undividedCircleTransfer_continuous C D x y s α z)
      (undividedCircleTransfer_det_ae_ne_zero hC D x y s α z)
      (undividedCircleTransfer_log_det_integrable C D x y s α z))
    (fun n => (jacobiCocycleProduct_det_ae_ne_zero _ _
      (undividedCircleTransfer_det_ae_ne_zero hC D x y s α z) n).mono
      fun φ h => fun he => h (by rw [he,Matrix.det_zero]))

/-- The phase mean of the undivided logarithmic growth per site. -/
def undividedLyapunov {C : ℝ} (hC : 0 < C) (D x y s α : ℝ) (z : ℂ) : ℝ :=
  (undividedSubadditive hC D x y s α z).lim

theorem tendsto_undividedLyapunov {C : ℝ} (hC : 0 < C) (D x y s α : ℝ) (z : ℂ) :
    Tendsto (fun n : ℕ => jacobiCocycleLogMean (undividedCircleTransfer C D x y s α z)
      (longitudinalRotation α 1) n / n) atTop (𝓝 (undividedLyapunov hC D x y s α z)) :=
  (undividedSubadditive hC D x y s α z).tendsto_lim
    (jacobiCocycleLogMean_div_bddBelow _ _
      (undividedCircleTransfer_continuous C D x y s α z)
      (undividedCircleTransfer_det_ae_ne_zero hC D x y s α z)
      (undividedCircleTransfer_log_det_integrable C D x y s α z))

theorem rationalRotation_period (p : ℤ) (q : ℕ) (hq : 0 < q) :
    q • longitudinalRotation (rationalFlux p q) 1 = 0 := by
  unfold longitudinalRotation rationalFlux
  rw [← QuotientAddGroup.mk_nsmul]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show (q • (2*Real.pi*((p : ℝ)/(q : ℝ))*(1 : ℤ) : ℝ)) = p • (PhasePeriod : ℝ) by
    push_cast
    unfold PhasePeriod
    rw [nsmul_eq_mul,zsmul_eq_mul]
    field_simp]
  rw [QuotientAddGroup.mk_zsmul,AddCircle.coe_period,zsmul_zero]

#print axioms tendsto_undividedLyapunov
#print axioms rationalRotation_period

end ExtendedHarper
