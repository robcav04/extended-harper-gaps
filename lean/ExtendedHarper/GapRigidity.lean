import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Rigidity of the integrated density of states along a continuous gap: the algebra of
Kato's intertwiner for nearby projections (§2.1, stability of the filling). The same
intertwiner appears in the Borgnia–Faust–Li formalisation (arXiv:2610.42120v1, Appendix
C.5); the proof here is independent of it. -/

noncomputable section

namespace ExtendedHarper

section ProjectionBridge

variable {A : Type*} [Ring A]

def projectionBridge (P Q : A) : A := Q*P + (1-Q)*(1-P)

theorem projectionBridge_intertwines (P Q : A) (hP : P*P = P) (hQ : Q*Q = Q) :
    Q * projectionBridge P Q = projectionBridge P Q * P := by
  have hPP : (1-P)*P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hQQ : Q*(1-Q) = 0 := by rw [mul_sub, mul_one, hQ, sub_self]
  unfold projectionBridge
  calc
    Q * (Q*P + (1-Q)*(1-P)) = Q*P := by
      rw [mul_add, ← mul_assoc Q Q P, hQ, ← mul_assoc Q (1-Q) (1-P), hQQ, zero_mul, add_zero]
    _ = (Q*P + (1-Q)*(1-P))*P := by
      rw [add_mul, mul_assoc Q P P, hP, mul_assoc (1-Q) (1-P) P, hPP, mul_zero, add_zero]

theorem projectionBridge_eq_one_sub (P Q : A) (hP : P*P = P) :
    projectionBridge P Q = 1 - (P-Q)*(2*P-1) := by
  calc
    _ = 1 - (P-Q)*(2*P-1) + 2*(P*P-P) := by unfold projectionBridge; noncomm_ring
    _ = _ := by rw [hP, sub_self, mul_zero, add_zero]

theorem trace_eq_of_unit_bridge {S : Type*} (τ : A → S)
    (trace_cyclic : ∀ x y, τ (x*y) = τ (y*x)) (P Q : A)
    (hP : P*P = P) (hQ : Q*Q = Q) (ht : IsUnit (projectionBridge P Q)) :
    τ P = τ Q := by
  obtain ⟨u, hu⟩ := ht
  symm
  calc
    τ Q = τ ((Q * (u : A)) * ↑u⁻¹) := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = τ (((u : A) * P) * ↑u⁻¹) := by rw [hu, projectionBridge_intertwines P Q hP hQ]
    _ = τ (↑u⁻¹ * ((u : A) * P)) := trace_cyclic _ _
    _ = τ P := by rw [← mul_assoc, Units.inv_mul, one_mul]

end ProjectionBridge

section NormedProjection

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

theorem reflection_norm_one (P : A) (hP : P*P = P) (hs : IsSelfAdjoint P) :
    ‖2*P-1‖ = 1 := by
  have hh : star (2*P-1) = 2*P-1 := by
    rw [star_sub, star_mul, hs.star_eq, star_ofNat, star_one]
    congr 1
    exact (Nat.cast_commute 2 P).eq.symm
  have hsq : (2*P-1)*(2*P-1) = 1 := by
    calc
      _ = 4*(P*P-P) + 1 := by noncomm_ring
      _ = _ := by rw [hP, sub_self, mul_zero, zero_add]
  have hn := CStarRing.norm_star_mul_self (x := 2*P-1)
  rw [hh, hsq, norm_one] at hn
  nlinarith [norm_nonneg (2*P-1 : A)]

/-- Any cyclic functional has the same value on norm-nearby projections.
The statement applies in the closed magnetic algebra itself, so the inverse
is not taken in a larger algebra where trace cyclicity need not hold. -/
theorem trace_eq_of_nearby_projections {S : Type*} (τ : A → S)
    (trace_cyclic : ∀ x y, τ (x*y) = τ (y*x)) (P Q : A)
    (hP : P*P = P) (hQ : Q*Q = Q) (hs : IsSelfAdjoint P) (hd : ‖P-Q‖ < 1) :
    τ P = τ Q := by
  apply trace_eq_of_unit_bridge τ trace_cyclic P Q hP hQ
  rw [projectionBridge_eq_one_sub P Q hP]
  apply isUnit_one_sub_of_norm_lt_one
  calc
    ‖(P-Q)*(2*P-1)‖ ≤ ‖P-Q‖ * ‖2*P-1‖ := norm_mul_le _ _
    _ = ‖P-Q‖ := by rw [reflection_norm_one P hP hs, mul_one]
    _ < 1 := hd

end NormedProjection

end ExtendedHarper
