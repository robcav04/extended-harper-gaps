import ExtendedHarper.AxialSignReduction
import ExtendedHarper.GapEdges

/-! Negative real scaling reverses the occupied fraction at a gap energy. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set

/-- Dividing by a negative axial hopping is a negative real scaling.
At a resolvent energy the equality of the closed and open tails
makes the two fillings complementary. -/
theorem negativeScale_filling (A : PlaneOperator) (hA : IsSelfAdjoint A)
    {q E : ℝ} (hq : q < 0) (hE : E ∉ realSpectrum A)
    (hB : IsSelfAdjoint (q • A)) :
    integratedCount (q • A) (q*E) = 1-integratedCount A E := by
  let μ := siteEnergyMeasure A hA
  have hpre : (fun e : ℝ => q*e) ⁻¹' Iic (q*E) = Ici E := by
    ext e
    change q*e ≤ q*E ↔ E ≤ e
    constructor
    · intro h
      by_contra! hn
      exact (not_lt_of_ge h) (mul_lt_mul_of_neg_left hn hq)
    · exact fun h => mul_le_mul_of_nonpos_left h hq.le
  rw [integratedCount_eq_siteCDF _ hB, integratedCount_eq_siteCDF _ hA,
    siteEnergyMeasure_smul A hA q hB]
  change (Measure.map (fun e : ℝ => q*e) μ).real (Iic (q*E)) = 1-μ.real (Iic E)
  have ht : μ (Ici E) = μ (Ioi E) := by
    dsimp only [μ,siteEnergyMeasure]
    rw [Measure.map_apply continuous_subtype_val.measurable measurableSet_Ici,
      Measure.map_apply continuous_subtype_val.measurable measurableSet_Ioi]
    congr 1
    ext e
    change E ≤ (e : ℝ) ↔ E < (e : ℝ)
    refine ⟨fun h => lt_of_le_of_ne h ?_, le_of_lt⟩
    intro he
    exact hE (he.symm ▸ e.property)
  have hm : Measurable (fun e : ℝ => q*e) := (continuous_const.mul continuous_id).measurable
  rw [measureReal_def, Measure.map_apply hm measurableSet_Iic, hpre, ht, ← measureReal_def, ← compl_Iic,
    measureReal_compl measurableSet_Iic, probReal_univ]

end ExtendedHarper
