import ExtendedHarper.ShiftedAvalancheStep
import ExtendedHarper.AvalancheRationalTerminal

/-! Normalize a nonsingular two-dimensional cocycle, taking account of
the Haar mean of the determinant in the exponent. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem continuous_avalancheNormalize_family {P : Type*} [TopologicalSpace P]
    {A : P → TransferMatrix} (hA : Continuous A) (hd : ∀ p, (A p).det ≠ 0) :
    Continuous (avalancheNormalize ∘ A) := by
  have he (i j : Fin 2) : Continuous (fun p => A p i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hdet : Continuous (fun p => ‖(A p).det‖) := by
    simp only [Matrix.det_fin_two]
    exact (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).norm
  have hsq : Continuous (fun p => Real.sqrt ‖(A p).det‖) := Real.continuous_sqrt.comp hdet
  have hi := hsq.inv₀ (fun p => (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hd p))).ne')
  exact (Complex.continuous_ofReal.comp hi).smul hA

theorem cocycleLyapunov_avalancheNormalize (A : JacobiCocycle) (ω : 𝕋)
    (hA : Continuous A) (hD : ∀ φ, (A φ).det ≠ 0) :
    cocycleLyapunov (avalancheNormalize ∘ A) ω =
      cocycleLyapunov A ω - cocycleDetLogMean A/2 := by
  have hc (i j : Fin 2) : Continuous (fun θ => A θ i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hd : Continuous (fun θ => ‖(A θ).det‖) := by
    simp only [Matrix.det_fin_two]
    exact (((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).norm
  have hi : Integrable (fun θ => Real.log ‖(A θ).det‖) μ₀ := (hd.log (fun θ => norm_ne_zero_iff.mpr (hD θ))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨l,hl⟩ := shiftedCocycle_growth_limit A ω hA (Eventually.of_forall hD) hi
  have hL₀ : cocycleLyapunov A ω = l := hl.limUnder_eq
  have hB := continuous_avalancheNormalize_comp hA hD
  have hdet (φ : 𝕋) : ‖((avalancheNormalize ∘ A) φ).det‖ = 1 := avalancheNormalize_det_norm _ (hD φ)
  have hL := finiteGrowth_detOne_tendsto (avalancheNormalize ∘ A) ω hB hdet
  have hL' : Tendsto (finiteGrowth (avalancheNormalize ∘ A) ω) atTop
      (𝓝 (l-cocycleDetLogMean A/2)) := by
    refine (hl.sub_const (cocycleDetLogMean A/2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    unfold finiteGrowth cocycleDetLogMean
    rw [avalancheNormalize_logMean A ω hA (Eventually.of_forall hD) hi n]
    field_simp
  rw [hL₀]
  exact tendsto_nhds_unique hL hL'

#print axioms cocycleLyapunov_avalancheNormalize
end ExtendedHarper
