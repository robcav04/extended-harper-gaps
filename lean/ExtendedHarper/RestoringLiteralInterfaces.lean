import ExtendedHarper.GapEdges
import ExtendedHarper.RestoringLayerStack
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Literal interfaces for the layer momentum and bounded components in §2. -/

noncomputable section

namespace ExtendedHarper

open Set

/-- Every restoring parameter in the paper's range is realized by a layer momentum
in the stated interval. The identity is on layer characters. -/
theorem restoringLayerStack_realizes (α C D x y s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ κ ∈ Icc (0 : ℝ) (Real.pi / 2), Real.cos κ = s ∧
      ∀ (f : Plane) (j : ℤ),
        restoringLayerStackApply α C D x y (fun i => stackLayerCharacter κ i • f) j =
          stackLayerCharacter κ j • hamiltonian α (restoringHops C D x y s) f := by
  have hcos := Real.cos_arccos (hs.1.trans' (by norm_num : (-1 : ℝ) ≤ 0)) hs.2
  refine ⟨Real.arccos s, ⟨Real.arccos_nonneg s, Real.arccos_le_pi_div_two.mpr hs.1⟩,
    hcos, ?_⟩
  intro f j
  simpa only [hcos] using restoringLayerStack_character α C D x y (Real.arccos s) f j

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

/-- The bounded connected component at energy `E` is exactly the open interval
of the two IDS quantiles at the filling measured at `E`. -/
theorem boundedResolventComponent_eq_quantiles (α : ℝ) (t : Hoppings) {E : ℝ}
    (hE : E ∉ realSpectrum (hamiltonian α t))
    (hlo : BddBelow (connectedComponentIn (realSpectrum (hamiltonian α t))ᶜ E))
    (hhi : BddAbove (connectedComponentIn (realSpectrum (hamiltonian α t))ᶜ E)) :
    let H := hamiltonian α t
    let N := integratedCount H E
    0 < N ∧ N < 1 ∧
      connectedComponentIn (realSpectrum H)ᶜ E = Ioo (leftEdge H N) (rightEdge H N) := by
  obtain ⟨l, r, hg, hEr, hcomp⟩ :=
    boundedResolventComponent_has_edges (hamiltonian_selfAdjoint α t) hE hlo hhi
  obtain ⟨hn₀, hn₁, hl, hr⟩ := boundedGap_eq_edges α t hg hEr.1 hEr.2
  exact ⟨hn₀, hn₁, by rw [hcomp, hl, hr]⟩

#print axioms restoringLayerStack_realizes
#print axioms boundedResolventComponent_eq_quantiles

end ExtendedHarper
