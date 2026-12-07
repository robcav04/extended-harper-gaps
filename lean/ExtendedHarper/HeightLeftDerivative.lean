import ExtendedHarper.StrictHeight

/-! The strict height rate at the closed restoring-path endpoint is
a left derivative in the printed path domain. -/

noncomputable section
namespace ExtendedHarper

theorem restoringGap_height_left_derivative {α : ℝ} (hα : Irrational α)
    (C D x y : ℝ) {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' 0)
    (hE : (F 0 : ℂ) ∉ spectrum ℂ (hamiltonian α (restoringHops C D x y (Real.exp 0))))
    (hz : planeRealGreen (hamiltonian α (restoringHops C D x y (Real.exp 0))) (F 0) = 0) :
    let v := resolvent (hamiltonian α (restoringHops C D x y (Real.exp 0))) (F 0 : ℂ) origin
    let rate := 2 * ((∑' p : Site, printedQuadrantWeight p * ‖v p‖^2) /
      (∑' p : Site, ‖v p‖^2))
    HasDerivWithinAt (fun t =>
      gapLogPotential (hamiltonian α (restoringHops C D x y (Real.exp t)))
        (hamiltonian_selfAdjoint α _) (F t) - Real.log C) rate (Set.Iic 0) 0 ∧
      0 < rate ∧ rate < 2 := by
  obtain ⟨hd,hlo,hhi⟩ := restoringGap_height_strict_derivative hα C D x y hF hE hz
  exact ⟨hd.hasDerivWithinAt,hlo,hhi⟩

end ExtendedHarper
