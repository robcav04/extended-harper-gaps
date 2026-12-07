import ExtendedHarper.GapTest
import ExtendedHarper.GapClosing
import ExtendedHarper.JacobiGapLabeling

/-! Theorem 1.1 from the opening at a prescribed filling and the full-strength sign
identity (6.1), with the exhaustion of §6.3. -/

noncomputable section
namespace ExtendedHarper

/-- Opening at a prescribed filling (Theorem 1.1, proof, Step 1): nonzero test values at
the midpoint angles open the gap at filling `N`. -/
def RestoringOpening : Prop :=
  ∀ (α : ℝ), Irrational α → ∀ (t : Hoppings) (label : ℤ × ℤ),
    let H := hamiltonian α t
    0 < filling α label → filling α label < 1 →
    (∀ j < label.2.natAbs, mark t (markAngle α label j) ≠ 0) →
    leftEdge H (filling α label) < rightEdge H (filling α label)

theorem gapLaw_of_opening_and_sign (hopen : RestoringOpening)
    (hsign : RestoringSignTransport) : GapTest := by
  intro α hα t
  refine ⟨?_, gapLaw_exhaustion_of_eastwardJacobiLabels eastwardJacobiLabels α hα t⟩
  intro axis haxis label h₀ h₁
  simp only [gapTestPolynomial_eq_mark t axis _ haxis]
  exact ⟨gapLaw_closing hsign α hα t label h₀ h₁,
    hopen α hα t label h₀ h₁⟩

end ExtendedHarper
