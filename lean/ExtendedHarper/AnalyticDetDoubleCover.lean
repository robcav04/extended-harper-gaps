import ExtendedHarper.AnalyticDetSquareRootCocycle
import ExtendedHarper.NonsingularZeroContinuity
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Haar averages over the doubled phase period in analytic determinant
normalization. Products use the unscaled translation upstairs. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

private theorem zmultiples_period_add_le (p : ℝ) :
    AddSubgroup.zmultiples (p+p) ≤ AddSubgroup.zmultiples p := by
  intro t ht
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.add_mem _ (AddSubgroup.mem_zmultiples p)
    (AddSubgroup.mem_zmultiples p)) k

/-- The quotient from the doubled phase circle to the original one. -/
def analyticDetDoubleCover (p : ℝ) : AddCircle (p+p) →+ AddCircle p :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id ℝ) (zmultiples_period_add_le p)

@[simp] theorem analyticDetDoubleCover_coe (p t : ℝ) :
    analyticDetDoubleCover p (t : AddCircle (p+p)) = (t : AddCircle p) := rfl

theorem analyticDetDoubleCover_continuous (p : ℝ) : Continuous (analyticDetDoubleCover p) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact AddCircle.continuous_mk' p

theorem analyticDetDoubleCover_surjective (p : ℝ) :
    Function.Surjective (analyticDetDoubleCover p) := by
  intro t
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective t
  exact ⟨(r : AddCircle (p+p)),rfl⟩

theorem analyticDetDoubleCover_measurePreserving (p : ℝ) (hp : 0 < p) :
    MeasurePreserving (analyticDetDoubleCover p)
      (@AddCircle.haarAddCircle (p+p) ⟨add_pos hp hp⟩) (@AddCircle.haarAddCircle p ⟨hp⟩) := by
  let : Fact (0 < p) := ⟨hp⟩
  let : Fact (0 < p+p) := ⟨add_pos hp hp⟩
  exact AddMonoidHom.measurePreserving (analyticDetDoubleCover_continuous p)
    (analyticDetDoubleCover_surjective p) (by simp)

local notation "𝕋" => AddCircle PhasePeriod
local notation "𝕋₂" => AddCircle (PhasePeriod+PhasePeriod)
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local notation "μ₂" => (@AddCircle.haarAddCircle (PhasePeriod+PhasePeriod)
  ((Fact.mk (add_pos phasePeriod_pos.out phasePeriod_pos.out))))

/-- The exponent of the holomorphically normalized cocycle on the doubled
circle, whose translation projects to the original rotation. -/
def analyticDetCoverLyapunov (B : 𝕋₂ → TransferMatrix) (ω : 𝕋₂) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ =>
    (∫ φ, Real.log ‖analyticDetOrbitProduct B (fun j : ℕ => φ + j • ω) n‖ ∂μ₂) / n)

/-- If the projected products have equal norms, phase averaging introduces
no factor of two: both phase circles carry probability Haar measure. -/
theorem analyticDetCoverLyapunov_eq (B : 𝕋₂ → TransferMatrix) (A : JacobiCocycle)
    (ω : 𝕋₂) (hA : Continuous A)
    (hnorm : ∀ (φ : 𝕋₂) n,
      ‖analyticDetOrbitProduct B (fun j : ℕ => φ + j • ω) n‖ =
      ‖jacobiCocycleProduct A (analyticDetDoubleCover PhasePeriod ω) n
        (analyticDetDoubleCover PhasePeriod φ)‖) :
    analyticDetCoverLyapunov B ω =
      cocycleLyapunov A (analyticDetDoubleCover PhasePeriod ω) := by
  unfold analyticDetCoverLyapunov cocycleLyapunov
  congr 1
  funext n
  congr 1
  unfold jacobiCocycleLogMean
  simp_rw [hnorm]
  let hm := analyticDetDoubleCover_measurePreserving PhasePeriod phasePeriod_pos.out
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable]
  apply AEMeasurable.aestronglyMeasurable
  have aux (k : ℕ) : Continuous (jacobiCocycleProduct A (analyticDetDoubleCover PhasePeriod ω) k) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih => exact (hA.comp (continuous_id.add continuous_const)).mul ih
  exact (Real.measurable_log.comp (aux n).norm.measurable).aemeasurable

#print axioms analyticDetCoverLyapunov_eq
end ExtendedHarper
