import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import ExtendedHarper.GapEdges
import ExtendedHarper.RestoringLayerStack

/-! The layer momentum and bounded components (§2.2). -/

noncomputable section

namespace ExtendedHarper

open Set

/-- The endpoint-based gap predicate indeed identifies the entire connected component
of the complement containing any energy between its endpoints. -/
theorem BoundedGap.connectedComponentIn_eq_Ioo {H : PlaneOperator} {l r E : ℝ}
    (hg : BoundedGap H l r) (hE : E ∈ Ioo l r) :
    connectedComponentIn (realSpectrum H)ᶜ E = Ioo l r := by
  obtain ⟨_, hl, hr, hgap⟩ := hg
  have hsub : Ioo l r ⊆ (realSpectrum H)ᶜ := fun _ h => hgap _ h.1 h.2
  have hEm := mem_connectedComponentIn (hsub hE)
  have hc : IsPreconnected (connectedComponentIn (realSpectrum H)ᶜ E) :=
    isPreconnected_connectedComponentIn
  refine Subset.antisymm (fun p hp => ⟨?_, ?_⟩)
    (isPreconnected_Ioo.subset_connectedComponentIn hE hsub)
  · by_contra! h
    exact (connectedComponentIn_subset _ _ (hc.Icc_subset hp hEm ⟨h, hE.1.le⟩)) hl
  · by_contra! h
    exact (connectedComponentIn_subset _ _ (hc.Icc_subset hEm hp ⟨hE.2.le, h⟩)) hr

/-- A component bounded on both sides has two spectral endpoints and no spectral energy
between them. This applies to all the paper's self-adjoint magnetic Hamiltonians. -/
theorem boundedResolventComponent_has_edges {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {E : ℝ} (hE : E ∉ realSpectrum H)
    (hlo : BddBelow (connectedComponentIn (realSpectrum H)ᶜ E))
    (hhi : BddAbove (connectedComponentIn (realSpectrum H)ᶜ E)) :
    ∃ l r, BoundedGap H l r ∧ E ∈ Ioo l r ∧
      connectedComponentIn (realSpectrum H)ᶜ E = Ioo l r := by
  let S := realSpectrum H
  have hc : IsCompact S := by
    rw [show S = spectrum ℝ H from realSpectrum_eq_real_algebraSpectrum H hH]
    exact ContinuousFunctionalCalculus.isCompact_spectrum H
  have hL : (S ∩ Iic E).Nonempty := by
    by_contra! h
    have hsub : Iic E ⊆ Sᶜ := fun z hz hzs => by simpa only [h, mem_empty_iff_false] using (show z ∈ S ∩ _ from ⟨hzs, hz⟩)
    have hcomp := isPreconnected_Iic.subset_connectedComponentIn (show E ∈ Iic E from mem_Iic.mpr le_rfl) hsub
    obtain ⟨a, ha⟩ := hlo
    have hm : min (a - 1) E ∈ Iic E := mem_Iic.mpr (min_le_right _ _)
    have hb := ha (hcomp hm)
    linarith [min_le_left (a - 1) E]
  have hR : (S ∩ Ici E).Nonempty := by
    by_contra! h
    have hsub : Ici E ⊆ Sᶜ := fun z hz hzs => by simpa only [h, mem_empty_iff_false] using (show z ∈ S ∩ _ from ⟨hzs, hz⟩)
    have hcomp := isPreconnected_Ici.subset_connectedComponentIn (show E ∈ Ici E from mem_Ici.mpr le_rfl) hsub
    obtain ⟨b, hb⟩ := hhi
    have hm : max (b + 1) E ∈ Ici E := mem_Ici.mpr (le_max_right _ _)
    have ha := hb (hcomp hm)
    linarith [le_max_left (b + 1) E]
  obtain ⟨l, hl, hlmax⟩ := (hc.inter_right isClosed_Iic).exists_isMaxOn hL continuous_id.continuousOn
  obtain ⟨r, hr, hrmin⟩ := (hc.inter_right isClosed_Ici).exists_isMinOn hR continuous_id.continuousOn
  have hle : l < E := lt_of_le_of_ne hl.2 (fun h => hE (h ▸ hl.1))
  have her : E < r := lt_of_le_of_ne hr.2 (fun h => hE (h.symm ▸ hr.1))
  have hg : BoundedGap H l r := by
    refine ⟨hle.trans her, hl.1, hr.1, ?_⟩
    intro z hlz hzr hz
    rcases le_total z E with hzE | hEz
    · exact hlz.not_ge (hlmax ⟨hz, hzE⟩)
    · exact hzr.not_ge (hrmin ⟨hz, hEz⟩)
  exact ⟨l, r, hg, ⟨hle, her⟩, hg.connectedComponentIn_eq_Ioo ⟨hle, her⟩⟩

end ExtendedHarper
