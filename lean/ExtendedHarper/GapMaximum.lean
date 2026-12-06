import ExtendedHarper.GapJointSemicontinuity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-! The unique interior gap maximum and its vacancy state. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set
set_option maxHeartbeats 1150000

/-- The fixed-operator endpoint step uses the same hard logarithmic
cutoffs as the moving first-closing step, by taking a constant operator path. -/
theorem upperSemicontinuous_siteLogPotential (H : PlaneOperator) (hH : IsSelfAdjoint H) :
    UpperSemicontinuous (siteLogPotential (siteEnergyMeasure H hH)) := by
  let U : ℝ → EReal := siteLogPotential (siteEnergyMeasure H hH)
  have hu : UpperSemicontinuous (fun z : ℝ × ℝ => U z.2) := by
    unfold U
    exact upperSemicontinuous_siteLogPotential_path
      (H := fun _ : ℝ => H) continuous_const (fun _ => hH)
  let g : ℝ → ℝ × ℝ := fun E => (0,E)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have h := hu.comp hg
  change UpperSemicontinuous U at h
  exact h

theorem gapLogPotential_strictConcaveOn {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {l r : ℝ} (hgap : ∀ u ∈ Ioo l r, (u : ℂ) ∉ spectrum ℂ H) :
    StrictConcaveOn ℝ (Ioo l r) (gapLogPotential H hH) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo ..)
  · exact fun u hu => (gapLogPotential_hasDerivAt hH hgap hu).continuousAt.continuousWithinAt
  · rw [isOpen_Ioo.interior_eq]
    apply (planeRealGreen_strictAntiOn_gap hH hgap).congr
    exact fun u hu => (gapLogPotential_hasDerivAt hH hgap hu).deriv.symm

theorem gapPotential_has_positive_excess {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {l r U₀ : ℝ} (hlr : l < r) (hgap : ∀ u ∈ Ioo l r, (u : ℂ) ∉ spectrum ℂ H)
    (hfloor : ∀ u ∈ Ioo l r, U₀ ≤ gapLogPotential H hH u) :
    ∃ u ∈ Ioo l r, U₀ < gapLogPotential H hH u := by
  let a := (2*l+r)/3
  let b := (l+2*r)/3
  have ha : a ∈ Ioo l r := by dsimp [a]; exact ⟨by linarith,by linarith⟩
  have hb : b ∈ Ioo l r := by dsimp [b]; exact ⟨by linarith,by linarith⟩
  have hab : a ≠ b := by dsimp [a,b]; intro h; linarith only [h,hlr]
  obtain ⟨_,hstrict⟩ := gapLogPotential_strictConcaveOn hH hgap
  have hh := hstrict ha hb hab (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(1/2 : ℝ)*a+(1/2 : ℝ)*b,⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩,?_⟩
  simp only [smul_eq_mul] at hh
  linarith only [hh,hfloor a ha,hfloor b hb]

/-- Manuscript §5: at either spectral endpoint the spectral floor and upper
semicontinuity squeeze the potential to its endpoint value from inside. -/
theorem gapSitePotential_endpoint_limit {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {l r U₀ E : ℝ}
    (hfloor : ∀ u ∈ Ioo l r, (U₀ : EReal) ≤ siteLogPotential (siteEnergyMeasure H hH) u)
    (hE : siteLogPotential (siteEnergyMeasure H hH) E = (U₀ : EReal)) :
    Tendsto (siteLogPotential (siteEnergyMeasure H hH)) (𝓝[Ioo l r] E) (𝓝 (U₀ : EReal)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hb.trans_le (hfloor u hu)
  · intro b hb
    have hu := upperSemicontinuousAt_iff.mp (upperSemicontinuous_siteLogPotential H hH E)
      b (hE ▸ hb)
    exact hu.filter_mono nhdsWithin_le_nhds

theorem gapSitePotential_continuousOn_closed_gap {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {l r U₀ : ℝ} (hlr : l < r) (hgap : ∀ u ∈ Ioo l r, (u : ℂ) ∉ spectrum ℂ H)
    (hfloor : ∀ u ∈ Ioo l r, (U₀ : EReal) ≤ siteLogPotential (siteEnergyMeasure H hH) u)
    (hleft : siteLogPotential (siteEnergyMeasure H hH) l = (U₀ : EReal))
    (hright : siteLogPotential (siteEnergyMeasure H hH) r = (U₀ : EReal)) :
    ContinuousOn (siteLogPotential (siteEnergyMeasure H hH)) (Icc l r) := by
  let U := siteLogPotential (siteEnergyMeasure H hH)
  have hEnds (E : ℝ) (hm : E ∈ ({l,r} : Set ℝ)) (he : U E = (U₀ : EReal)) :
      ContinuousWithinAt U (Icc l r) E := by
    have hh := gapSitePotential_endpoint_limit hH hfloor he
    have ha : ContinuousWithinAt U (Ioo l r) E := by
      change Tendsto U _ (𝓝 (U E))
      rw [he]
      exact hh
    have hb : ContinuousWithinAt U ({l,r} : Set ℝ) E := by
      apply (continuousWithinAt_const (b := (U₀ : EReal))).congr_of_mem _ hm
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hleft
      · exact hright
    rw [← Ioo_union_both hlr.le]
    exact ha.union hb
  intro E he
  by_cases hL : E = l
  · subst E
    exact hEnds l (by simp) hleft
  by_cases hR : E = r
  · subst E
    exact hEnds r (by simp) hright
  have hi : E ∈ Ioo l r := ⟨lt_of_le_of_ne he.1 (Ne.symm hL),lt_of_le_of_ne he.2 hR⟩
  apply ContinuousAt.continuousWithinAt
  apply (continuous_coe_real_ereal.continuousAt.comp
    (gapLogPotential_hasDerivAt hH hgap hi).continuousAt).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hi.1 hi.2] with e hx
  exact (gapLogPotential_eq_siteLogPotential H hH e (real_not_mem_spectrum_of_complex (hgap e hx))).symm

theorem gapSitePotential_unique_interior_max {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {l r U₀ : ℝ} (hlr : l < r) (hgap : ∀ u ∈ Ioo l r, (u : ℂ) ∉ spectrum ℂ H)
    (hfloor : ∀ u ∈ Ioo l r, (U₀ : EReal) ≤ siteLogPotential (siteEnergyMeasure H hH) u)
    (hleft : siteLogPotential (siteEnergyMeasure H hH) l = (U₀ : EReal))
    (hright : siteLogPotential (siteEnergyMeasure H hH) r = (U₀ : EReal)) :
    ∃! E : ℝ, E ∈ Ioo l r ∧
      IsMaxOn (siteLogPotential (siteEnergyMeasure H hH)) (Icc l r) E ∧
      (U₀ : EReal) < siteLogPotential (siteEnergyMeasure H hH) E ∧
      planeRealGreen H E = 0 := by
  let U := siteLogPotential (siteEnergyMeasure H hH)
  have hEq (E : ℝ) (hE : E ∈ Ioo l r) :
      (gapLogPotential H hH E : EReal) = U E :=
    gapLogPotential_eq_siteLogPotential H hH E (real_not_mem_spectrum_of_complex (hgap E hE))
  have hcont : ContinuousOn U (Icc l r) :=
    gapSitePotential_continuousOn_closed_gap hH hlr hgap hfloor hleft hright
  obtain ⟨e,he,he'⟩ := gapPotential_has_positive_excess hH hlr hgap
    (fun u hu => EReal.coe_le_coe_iff.mp (show (U₀ : EReal) ≤ (gapLogPotential H hH u : EReal) by
      rw [hEq u hu]; exact hfloor u hu))
  have hex : (U₀ : EReal) < U e := by
    rw [← hEq e he]
    exact EReal.coe_lt_coe_iff.mpr he'
  obtain ⟨E,hE,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr.le) hcont
  have hpos : (U₀ : EReal) < U E := hex.trans_le (hmax (Ioo_subset_Icc_self he))
  have hint : E ∈ Ioo l r := by
    change U l = (U₀ : EReal) at hleft
    change U r = (U₀ : EReal) at hright
    constructor
    · apply hE.1.lt_of_ne
      intro h
      rw [← h,hleft] at hpos
      exact lt_irrefl _ hpos
    · apply hE.2.lt_of_ne
      intro h
      rw [h,hright] at hpos
      exact lt_irrefl _ hpos
  have hlocal : IsLocalMax (gapLogPotential H hH) E := by
    filter_upwards [Ioo_mem_nhds hint.1 hint.2] with u hu
    apply EReal.coe_le_coe_iff.mp
    rw [hEq u hu,hEq E hint]
    exact hmax (Ioo_subset_Icc_self hu)
  have hz : planeRealGreen H E = 0 := hlocal.hasDerivAt_eq_zero (gapLogPotential_hasDerivAt hH hgap hint)
  refine ⟨E,⟨hint,hmax,hpos,hz⟩,fun F hF => ?_⟩
  exact (planeRealGreen_strictAntiOn_gap hH hgap).injOn hF.1 hint (by rw [hF.2.2.2,hz])

#print axioms gapSitePotential_endpoint_limit
#print axioms gapSitePotential_continuousOn_closed_gap
#print axioms gapSitePotential_unique_interior_max

theorem restoringGap_maximum_and_vacancy {α C D x y s : ℝ} (hα : Irrational α)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Icc 0 1)
    {l r : ℝ} (hlr : l < r) :
    let t := restoringHops C D x y s
    let H := hamiltonian α t
    let U := siteLogPotential (siteEnergyMeasure H (hamiltonian_selfAdjoint α t))
    (l : ℂ) ∈ spectrum ℂ H → (r : ℂ) ∈ spectrum ℂ H →
    (∀ u ∈ Ioo l r, (u : ℂ) ∉ spectrum ℂ H) →
    ∃! E : ℝ, E ∈ Ioo l r ∧ IsMaxOn U (Icc l r) E ∧
      (Real.log C : EReal) < U E ∧ ∃ v : Plane, PlaneVacancyMode H (E : ℂ) v := by
  let t := restoringHops C D x y s
  let H := hamiltonian α t
  let hH := hamiltonian_selfAdjoint α t
  let U := siteLogPotential (siteEnergyMeasure H hH)
  change (l : ℂ) ∈ spectrum ℂ H → (r : ℂ) ∈ spectrum ℂ H → _ 
  intro hl hr hg
  have hfloor (u : ℝ) : (Real.log C : EReal) ≤ U u ∧
      ((u : ℂ) ∈ spectrum ℂ H → U u = (Real.log C : EReal)) :=
    (irrationalLattice_valueOnSpectrum α hα).1 hC hD hx hy hs u
  obtain ⟨E,hE,hu⟩ := gapSitePotential_unique_interior_max hH hlr hg
    (fun u _ => (hfloor u).1) ((hfloor l).2 hl) ((hfloor r).2 hr)
  have hv := (planeVacancy_iff_realGreen_zero hH (hg E hE.1)).mpr hE.2.2.2
  refine ⟨E,⟨hE.1,hE.2.1,hE.2.2.1,hv⟩,fun F hF => ?_⟩
  exact hu F ⟨hF.1,hF.2.1,hF.2.2.1,(planeVacancy_iff_realGreen_zero hH (hg F hF.1)).mp hF.2.2.2⟩

#print axioms restoringGap_maximum_and_vacancy
end ExtendedHarper
