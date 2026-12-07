import ExtendedHarper.HeightDerivative
import ExtendedHarper.VerticalResponse
import ExtendedHarper.QuadrantHeightPrinted

/-! The strict restoring-height rate at a stationary energy in a
gap, along its implicit stationary branch. -/

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace ExtendedHarper

/-- On a differentiable stationary branch, the derivative has the
printed weighted-sum value and lies strictly between zero and two. -/
theorem restoringGap_height_strict_derivative {α : ℝ} (hα : Irrational α)
    (C D x y : ℝ) {s : ℝ} {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' s)
    (hE : (F s : ℂ) ∉ spectrum ℂ (hamiltonian α (restoringHops C D x y (Real.exp s))))
    (hz : planeRealGreen (hamiltonian α (restoringHops C D x y (Real.exp s))) (F s) = 0) :
    let v := resolvent (hamiltonian α (restoringHops C D x y (Real.exp s))) (F s : ℂ) origin
    let rate := 2 * ((∑' p : Site, printedQuadrantWeight p * ‖v p‖^2) /
      (∑' p : Site, ‖v p‖^2))
    HasDerivAt (fun t =>
      gapLogPotential (hamiltonian α (restoringHops C D x y (Real.exp t)))
        (hamiltonian_selfAdjoint α _) (F t) - Real.log C) rate s ∧
      0 < rate ∧ rate < 2 := by
  intro v rate
  let t := restoringHops C D x y (Real.exp s)
  have hv : originTrace (resolvent (hamiltonian α t) (F s : ℂ)) = 0 :=
    Complex.ext hz (originTrace_resolvent_im_zero (hamiltonian α t)
      (hamiltonian_selfAdjoint α t) (F s))
  obtain ⟨k, hk, hkv⟩ := vacancy_nonzero_vertical_response α hα t hE hv
  refine ⟨?_, ?_⟩
  · rw [show rate = _ from (quadrantHeight_ratio_eq_sums v).symm]
    exact restoringGap_height_derivative_all_flux C D x y hF hE hz
  · simpa only [rate, printedQuadrantWeight_eq] using
      quadrantHeight_strict_of_vertical_coefficient v hk hkv

end ExtendedHarper
