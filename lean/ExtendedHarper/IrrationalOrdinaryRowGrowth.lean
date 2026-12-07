import ExtendedHarper.FluxSiteContinuity
import ExtendedHarper.PeriodicPhysicalBloch
import ExtendedHarper.RationalBlochLog
import ExtendedHarper.PeriodRadiusContinuity
import ExtendedHarper.RationalPotentialUpper
import ExtendedHarper.RationalPotentialLowerReal
import ExtendedHarper.RationalPotentialUpperReal
import ExtendedHarper.RationalFluxApproximation
import ExtendedHarper.Covariance
import ExtendedHarper.AvalancheDetNormalization
import ExtendedHarper.DiagonalJacobi

/-! Unweighted growth of the southeast rows at irrational flux, used for the gap height
in §5. Isolated cuts are allowed; all product identities are used on orbits without
cuts. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

local instance : MeasurableSpace M₂ :=
  inferInstanceAs (MeasurableSpace (Fin 2 → Fin 2 → ℂ))
local instance : BorelSpace M₂ :=
  inferInstanceAs (BorelSpace (Fin 2 → Fin 2 → ℂ))
set_option maxHeartbeats 500000

/-- The printed bond factor, at every phase and longitudinal site. -/
theorem restoringDiagonalBond_eq_phase_mul (C D x y s α φ : ℝ) (j : ℤ) :
    diagonalBond α (restoringHops C D x y s) (φ : 𝕋) j =
      Reflection.phase (φ+(2*(j : ℝ)+1)*Real.pi*α) *
        eastwardBond α (restoringHops C D x y s) (φ : 𝕋) j := by
  rw [diagonalBond_at_angle,eastwardBond_eq_analyticBond,complexBond_eq_circuit]
  let θ := φ+(2*(j : ℝ)+1)*Real.pi*α
  rw [show φ+2*(j : ℝ)*Real.pi*α+Real.pi*α = θ by dsimp [θ]; ring]
  change (C : ℂ) + (s*x : ℝ) * Reflection.phase θ +
      (s^2*D : ℝ) * Reflection.phase (2*θ) =
    Reflection.phase θ * eastCircuitBond C D x s θ
  unfold eastCircuitBond
  rw [show Reflection.phase (2*θ) = Reflection.phase θ ^ 2 from
      (Reflection.phase_pow θ 2).symm, mul_add,mul_add]
  have ht : Reflection.phase θ * Reflection.phase (-θ) = 1 := by
    rw [← Reflection.phase_add,add_neg_cancel,Reflection.phase]
    simp
  linear_combination - (C : ℂ) * ht

theorem restoringDiagonalBond_norm (C D x y s α : ℝ) (φ : 𝕋) (j : ℤ) :
    ‖diagonalBond α (restoringHops C D x y s) φ j‖ =
      ‖eastwardBond α (restoringHops C D x y s) φ j‖ := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [restoringDiagonalBond_eq_phase_mul, norm_mul, phase_norm,one_mul]

end ExtendedHarper
