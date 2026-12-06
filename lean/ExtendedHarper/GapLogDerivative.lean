import ExtendedHarper.GapLogPotential

/-! Differentiation at a real energy inside a spectral gap, with the
spectral separation supplying an integrable majorant. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set Metric
open scoped CompactlySupported
set_option maxHeartbeats 1000000

theorem gapLogPotential_hasDerivAt {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {l r E : ℝ} (hgap : ∀ u ∈ Ioo l r, (u : ℂ) ∉ spectrum ℂ H) (hE : E ∈ Ioo l r) :
    HasDerivAt (gapLogPotential H hH) (planeRealGreen H E) E := by
  let δ := min (E-l) (r-E)/2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hE.1) (sub_pos.mpr hE.2))
  have hδl : 2*δ ≤ E-l := by dsimp [δ]; linarith [min_le_left (E-l) (r-E)]
  have hδr : 2*δ ≤ r-E := by dsimp [δ]; linarith [min_le_right (E-l) (r-E)]
  have hbound (t : spectrum ℝ H) (u : ℝ) (hu : u ∈ ball E δ) : δ ≤ |u-(t : ℝ)| := by
    have hu' : |u-E| < δ := by simpa only [mem_ball,Real.dist_eq] using hu
    have hu₁ := (abs_lt.mp hu').1
    have hu₂ := (abs_lt.mp hu').2
    have ht : (t : ℝ) ∉ Ioo l r := fun h =>
      real_not_mem_spectrum_of_complex (hgap _ h) t.property
    by_cases h : (t : ℝ) ≤ l
    · have hh : δ ≤ u-(t : ℝ) := by linarith only [hu₁,hδl,h]
      rwa [abs_of_nonneg (hδ.le.trans hh)]
    · have hr' : r ≤ (t : ℝ) := by
        by_contra! hn
        exact ht ⟨lt_of_not_ge h,hn⟩
      have hh : δ ≤ -(u-(t : ℝ)) := by linarith only [hu₂,hδr,hr']
      rwa [abs_of_nonpos (by linarith only [hh,hδ])]
  let f (u : ℝ) (t : spectrum ℝ H) := Real.log |u-(t : ℝ)|
  let g (u : ℝ) (t : spectrum ℝ H) := (u-(t : ℝ))⁻¹
  have hfmeas (u : ℝ) : AEStronglyMeasurable (f u) (siteMeasure H hH) :=
    (Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_const.sub continuous_subtype_val.measurable))).aestronglyMeasurable
  have hgmeas (u : ℝ) : AEStronglyMeasurable (g u) (siteMeasure H hH) :=
    ((measurable_const.sub continuous_subtype_val.measurable).inv).aestronglyMeasurable
  have hnz (t : spectrum ℝ H) (u : ℝ) (hu : u ∈ ball E δ) : u-(t : ℝ) ≠ 0 :=
    abs_pos.mp (hδ.trans_le (hbound t u hu))
  have hfin : Integrable (f E) (siteMeasure H hH) := by
    have hcont : Continuous (f E) :=
      (continuous_const.sub continuous_subtype_val).abs.log
        (fun t => abs_ne_zero.mpr (hnz t E (mem_ball_self hδ)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdom : ∀ᵐ t ∂siteMeasure H hH, ∀ u ∈ ball E δ, ‖g u t‖ ≤ δ⁻¹ :=
    Eventually.of_forall (fun t u hu => by
      dsimp [g]
      rw [abs_inv]
      exact inv_anti₀ hδ (hbound t u hu))
  have hdiff : ∀ᵐ t ∂siteMeasure H hH, ∀ u ∈ ball E δ, HasDerivAt (fun y => f y t) (g u t) u :=
    Eventually.of_forall (fun t u hu => by
      have h := (Real.hasDerivAt_log (hnz t u hu)).comp u ((hasDerivAt_id u).sub_const (t : ℝ))
      simpa only [f,g,Function.comp_def,id_eq,mul_one,Real.log_abs] using h)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds E hδ)
    (Eventually.of_forall hfmeas) hfin (hgmeas E) hdom (integrable_const δ⁻¹) hdiff).2
  have hE' := hgap E hE
  let gC : C(spectrum ℝ H,ℝ) := ⟨g E,(continuous_const.sub continuous_subtype_val).inv₀
    (fun t => hnz t E (mem_ball_self hδ))⟩
  let gcc : C_c(spectrum ℝ H,ℝ) := ⟨gC,HasCompactSupport.of_compactSpace _⟩
  have he : ∫ t, g E t ∂siteMeasure H hH = planeRealGreen H E := by
    change (∫ t, gcc t ∂siteMeasure H hH) = _
    rw [integral_siteMeasure H hH gcc]
    have hC : cfcHom hH gcc.toContinuousMap = resolvent H (E : ℂ) := cfcHom_gap_inverse H hH hE'
    rw [hC,planeRealGreen,originTrace_eq_inner]
    rfl
  exact he ▸ h

#print axioms gapLogPotential_hasDerivAt
end ExtendedHarper
