import ExtendedHarper.AnalyticDetSquareRoot
import ExtendedHarper.AnalyticDetSquareRootCocycle
import ExtendedHarper.TransferShiftNoncut

/-! Exact analytic determinant normalization for the physical family on
nonzero nearby shifts. It is a precursor to nonsingular continuity, not
a general Lyapunov continuity theorem. -/

noncomputable section
open Set
open scoped Matrix Matrix.Norms.L2Operator
namespace ExtendedHarper

theorem physicalAnalyticNormalization_near_nonzero_shift {C : ℝ}
    (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < δ → ∀ (α : ℝ) (E : ℂ),
      let A := undividedJacobiTransfer C D x y s α E
      ∃ l r : ℝ, γ ∈ Ioo l r ∧ ∃ g : ℂ → ℂ,
        AnalyticOnNhd ℂ g (analyticDetStrip l r) ∧
        (∀ z ∈ analyticDetStrip l r, g z ^ 2 = (A z).det) ∧
        (∀ i j, AnalyticOnNhd ℂ (fun z => (g z)⁻¹ * A z i j) (analyticDetStrip l r)) ∧
        (∀ z ∈ analyticDetStrip l r, ((g z)⁻¹ • A z).det = 1) ∧
        (∀ z ∈ analyticDetStrip l r, (g (z+(2*Real.pi : ℝ)+(2*Real.pi : ℝ)))⁻¹ •
          A (z+(2*Real.pi : ℝ)+(2*Real.pi : ℝ)) = (g z)⁻¹ • A z) ∧
        ∀ (orbit : ℕ → ℂ), (∀ j, orbit j ∈ analyticDetStrip l r) → ∀ n,
          ‖analyticDetOrbitProduct (fun z => (g z)⁻¹ • A z) orbit n‖ =
            ‖analyticDetOrbitProduct (avalancheNormalize ∘ A) orbit n‖ := by
  obtain ⟨δ,hδ,hD⟩ := transfer_det_ne_zero_punctured_strip_uniform hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro γ hγ hγδ α E
  let A := undividedJacobiTransfer C D x y s α E
  obtain ⟨l,r,hγlr,hstr⟩ : ∃ l r : ℝ, γ ∈ Ioo l r ∧
      ∀ u ∈ Ioo l r, 0 < |u| ∧ |u| < δ := by
    by_cases hpos : 0 < γ
    · refine ⟨0,δ,⟨hpos,by simpa [abs_of_pos hpos] using hγδ⟩,?_⟩
      intro u hu
      exact ⟨abs_pos.mpr hu.1.ne',by simpa [abs_of_pos hu.1] using hu.2⟩
    · have hneg := (le_of_not_gt hpos).lt_of_ne (abs_pos.mp hγ)
      refine ⟨-δ,0,⟨by rw [abs_of_neg hneg] at hγδ; linarith,hneg⟩,?_⟩
      intro u hu
      exact ⟨abs_pos.mpr hu.2.ne,by rw [abs_of_neg hu.2]; linarith [hu.1]⟩
  have hA (i j : Fin 2) : DifferentiableOn ℂ (fun z => A z i j) (analyticDetStrip l r) :=
    (undividedJacobiTransfer_entire C D x y s α E i j).differentiableOn.mono (subset_univ _)
  have hn (z : ℂ) (hz : z ∈ analyticDetStrip l r) : (A z).det ≠ 0 := by
    have hsp := hstr z.im hz
    have hE := hD α E z.re z.im hsp.1 hsp.2
    have hzE : (z.re : ℂ)+(z.im : ℂ)*Complex.I = z := by
      apply Complex.ext
      · simp [Complex.mul_re]
      · simp [Complex.mul_im]
    rwa [hzE] at hE
  obtain ⟨g,hga,hgs,_,ha,hdet,hperiod⟩ := analyticDetSquareRoot_normalize
    (hγlr.1.trans hγlr.2) A hA hn
    (fun z _ => undividedJacobiTransfer_add_period C D x y s α E z)
  refine ⟨l,r,hγlr,g,hga,hgs,ha,hdet,hperiod,?_⟩
  intro orbit horbit n
  apply analyticDetOrbitProduct_norm_eq
  · intro j hzero
    exact hn _ (horbit j) (by rw [← hgs _ (horbit j),hzero]; norm_num)
  · exact fun j => hgs _ (horbit j)

#print axioms physicalAnalyticNormalization_near_nonzero_shift
end ExtendedHarper
