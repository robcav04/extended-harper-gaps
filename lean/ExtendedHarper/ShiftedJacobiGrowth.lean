import ExtendedHarper.TransferShiftNoncut
import ExtendedHarper.UndividedLyapunov

/-! The complexified transfer on each shifted circle and its finite
phase-averaged growth limit throughout the thin strip. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem undividedShift_periodic (C D x y s α ε : ℝ) (z : ℂ) :
    Function.Periodic (fun r : ℝ => undividedJacobiTransfer C D x y s α z
      ((r : ℂ)+(ε : ℂ)*Complex.I)) PhasePeriod := by
  intro r
  simp only
  rw [Complex.ofReal_add,show (r : ℂ)+(PhasePeriod : ℂ)+(ε : ℂ)*Complex.I =
    ((r : ℂ)+(ε : ℂ)*Complex.I)+(PhasePeriod : ℂ) by ring]
  exact undividedJacobiTransfer_add_period C D x y s α z _

def shiftedCircleTransfer (C D x y s α ε : ℝ) (z : ℂ) : JacobiCocycle :=
  (undividedShift_periodic C D x y s α ε z).lift

theorem shiftedCircleTransfer_repr (C D x y s α ε : ℝ) (z : ℂ) (r : ℝ) :
    shiftedCircleTransfer C D x y s α ε z (r : AddCircle PhasePeriod) =
      undividedJacobiTransfer C D x y s α z ((r : ℂ)+(ε : ℂ)*Complex.I) :=
  Function.Periodic.lift_coe _ _

theorem shiftedCircleTransfer_zero (C D x y s α : ℝ) (z : ℂ) :
    shiftedCircleTransfer C D x y s α 0 z = undividedCircleTransfer C D x y s α z := by
  funext φ
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [shiftedCircleTransfer_repr,undividedCircleTransfer_repr]
  simp

theorem continuous_shiftedCircleTransfer (C D x y s α ε : ℝ) (z : ℂ) :
    Continuous (shiftedCircleTransfer C D x y s α ε z) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  have h (i j : Fin 2) :
      Continuous (fun r : ℝ => undividedJacobiTransfer C D x y s α z
        ((r : ℂ)+(ε : ℂ)*Complex.I) i j) := by
    have ha : Continuous (fun t : ℂ => undividedJacobiTransfer C D x y s α z t i j) :=
      continuousOn_univ.mp (undividedJacobiTransfer_entire C D x y s α z i j).continuousOn
    exact ha.comp (Complex.continuous_ofReal.add continuous_const)
  have hc : Continuous (fun r : ℝ => undividedJacobiTransfer C D x y s α z
    ((r : ℂ)+(ε : ℂ)*Complex.I)) := continuous_pi fun i => continuous_pi (h i)
  change Continuous (fun r : ℝ => shiftedCircleTransfer C D x y s α ε z (r : AddCircle PhasePeriod))
  simpa only [shiftedCircleTransfer_repr] using hc

theorem shiftedCocycle_growth_limit (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) (ha : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => jacobiCocycleLogMean A ω n / n) atTop (𝓝 L) := by
  have hs := jacobiCocycleLogMean_subadditive A ω
    (jacobiCocycleProduct_log_norm_integrable A ω hc ha hi)
    (fun n => (jacobiCocycleProduct_det_ae_ne_zero A ω ha n).mono
      (fun φ h he => h (by rw [he, Matrix.det_zero])))
  exact ⟨hs.lim, hs.tendsto_lim (jacobiCocycleLogMean_div_bddBelow A ω hc ha hi)⟩

/-- The real circle allows isolated cuts. Every other circle in the
common strip is pointwise nonsingular. Both cases have integrable log determinant. -/
theorem shiftedCircle_log_det_hypotheses {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ (α : ℝ) (z : ℂ) (ε : ℝ), |ε| < δ →
      (∀ᵐ φ ∂μ₀, (shiftedCircleTransfer C D x y s α ε z φ).det ≠ 0) ∧
      Integrable (fun φ => Real.log ‖(shiftedCircleTransfer C D x y s α ε z φ).det‖) μ₀ := by
  obtain ⟨δ,hδ,hnd⟩ := transfer_det_ne_zero_punctured_strip_uniform hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro α z ε he
  by_cases h0 : ε = 0
  · subst ε
    rw [shiftedCircleTransfer_zero]
    exact ⟨undividedCircleTransfer_det_ae_ne_zero hC D x y s α z,
      undividedCircleTransfer_log_det_integrable C D x y s α z⟩
  let A := shiftedCircleTransfer C D x y s α ε z
  have ha (φ : AddCircle PhasePeriod) : (A φ).det ≠ 0 := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
    unfold A
    rw [shiftedCircleTransfer_repr]
    exact
      hnd α z r ε (abs_pos.mpr h0) he
  have hc : Continuous A := continuous_shiftedCircleTransfer C D x y s α ε z
  have hd : Continuous (fun φ => (A φ).det) := by
    have h (i j : Fin 2) : Continuous (fun φ => A φ i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hc)
    simp only [Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ :=
    (hd.norm.log (fun φ => norm_ne_zero_iff.mpr (ha φ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact ⟨Eventually.of_forall ha, hi⟩

theorem shiftedCircle_growth_limit_exists {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ (α : ℝ) (z : ℂ) (ε : ℝ), |ε| < δ →
      ∃ L : ℝ, Tendsto (fun n : ℕ =>
        jacobiCocycleLogMean (shiftedCircleTransfer C D x y s α ε z)
          (longitudinalRotation α 1) n / n) atTop (𝓝 L) := by
  obtain ⟨δ,hδ,hdet⟩ := shiftedCircle_log_det_hypotheses hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro α z ε he
  obtain ⟨ha,hi⟩ := hdet α z ε he
  exact shiftedCocycle_growth_limit _ _ (continuous_shiftedCircleTransfer C D x y s α ε z) ha hi

#print axioms shiftedCircle_growth_limit_exists
end ExtendedHarper
