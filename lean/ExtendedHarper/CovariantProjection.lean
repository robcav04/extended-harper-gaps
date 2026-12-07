import ExtendedHarper.Covariance
import ExtendedHarper.FermiProjection

/-! A covariant orthogonal projection with `τ(Π) = 0` is zero (§2.1). -/

noncomputable section
namespace ExtendedHarper

/-- A covariant orthogonal projection is determined at zero by its
positive trace. The projection need not belong to the norm-closed
magnetic algebra; covariance alone transports the zero column. -/
theorem covariant_projection_eq_zero (α : ℝ) (P : PlaneOperator)
    (hs : IsSelfAdjoint P) (hp : P*P = P)
    (hc : ∀ p : Site, Commute P (magneticHop (-α) (-p)))
    (hz : originTrace P = 0) : P = 0 := by
  apply operator_eq_zero_of_selfAdjoint_siteVectors P hs
  intro p
  let a := siteVector p
  have hd : inner ℂ a (P a) = 0 := by
    rw [diagonal_eq_origin_of_opposite_commute α P p (hc p), ← originTrace_eq_inner]
    exact hz
  have hpp : P (P a) = P a := congrArg (fun A : PlaneOperator => A a) hp
  have h := ContinuousLinearMap.adjoint_inner_right P a (P a)
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hs, hpp, hd] at h
  exact inner_self_eq_zero.mp h.symm

end ExtendedHarper

