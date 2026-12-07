import ExtendedHarper.JacobiCircleTransfer
import ExtendedHarper.JacobiCocycleEstimates

/-! Existence of the phase-averaged growth rate of the undivided transfer. Continuity at
irrational flux is not assumed. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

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

end ExtendedHarper
