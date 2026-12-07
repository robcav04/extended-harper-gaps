import ExtendedHarper.PeriodicJacobiJensen

/-! Identify the physical real Jacobi orbit with the normalized
period matrix. Removing the scalar bond division contributes exactly
the period sum of log bond moduli. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Pointwise ENNReal

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem eastwardBond_at_rational_period (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (φ : AddCircle PhasePeriod) :
    Function.Periodic (eastwardBond (rationalFlux p q) t φ) (q : ℤ) := by
  intro j
  have hR := (longitudinalRotation_nat_smul (rationalFlux p q) q).symm.trans
    (rationalRotation_period p q hq)
  have h :
      eastwardBond (rationalFlux p q) t (φ+longitudinalRotation (rationalFlux p q) (q : ℤ)) j =
        eastwardBond (rationalFlux p q) t φ (j+(q : ℤ)) := by
    simp only [eastwardBond,eastwardWeight_rotate]
  rw [hR,add_zero] at h
  exact h.symm

end ExtendedHarper
