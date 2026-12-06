import ExtendedHarper.GapLawAssembly
import ExtendedHarper.JacobiCountLimit
import ExtendedHarper.JacobiPointwiseIDS
import ExtendedHarper.JacobiFixedEnergyDrift
import ExtendedHarper.DFZContinuousCircle
import ExtendedHarper.RestoringLiteralInterfaces

/-! The one-frequency DFZ gap-label theorem is applied to the Harper
circle after taking bond moduli. The earlier direct Harper-only
oscillation derivation remains as a cross-check. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace ExtendedHarper
set_option maxHeartbeats 2000000
local instance gapLabelRealNormedAlgebra : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private def gapCutoff (a b e : ℝ) : ℝ := max 0 (min 1 ((b-e)/(b-a)))

private theorem continuous_gapCutoff (a b : ℝ) : Continuous (gapCutoff a b) := by
  unfold gapCutoff
  fun_prop

private theorem gapCutoff_bounds (a b e : ℝ) : 0 ≤ gapCutoff a b e ∧ gapCutoff a b e ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem gapCutoff_one {a b e : ℝ} (hab : a < b) (he : e ≤ a) : gapCutoff a b e = 1 := by
  unfold gapCutoff
  rw [min_eq_left ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)),max_eq_right zero_le_one]

private theorem gapCutoff_zero {a b e : ℝ} (hab : a < b) (he : b ≤ e) : gapCutoff a b e = 0 := by
  unfold gapCutoff
  rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
    (sub_pos.mpr hab).le))]

private theorem gapCutoff_integral (H : PlaneOperator) (hH : IsSelfAdjoint H)
    {a b : ℝ} (hab : a < b) (hgap : ∀ e ∈ Ioc a b, e ∉ realSpectrum H)
    (E : ℝ) (hEa : a ≤ E) (hEb : E ≤ b) :
    (∫ e, gapCutoff a b e ∂siteEnergyMeasure H hH) = integratedCount H E := by
  let μ := siteEnergyMeasure H hH
  let f := (Iic E).indicator (fun _ : ℝ => (1 : ℝ))
  have hf : ∀ᵐ e ∂μ, gapCutoff a b e = f e := by
    change ∀ᵐ e ∂(siteEnergyMeasure H hH), gapCutoff a b e = f e
    unfold siteEnergyMeasure
    apply (ae_map_iff continuous_subtype_val.aemeasurable ?_).mpr
    · apply Eventually.of_forall
      intro e
      by_cases h : (e : ℝ) ≤ a
      · rw [gapCutoff_one hab h,show f e = 1 from indicator_of_mem (show (e : ℝ) ∈ Iic E from h.trans hEa) _]
      · have he : b < (e : ℝ) := lt_of_not_ge (fun he =>
          hgap e ⟨lt_of_not_ge h,he⟩ (by rw [realSpectrum_eq_real_algebraSpectrum H hH]; exact e.property))
        rw [gapCutoff_zero hab he.le,show f e = 0 from indicator_of_notMem
          (show (e : ℝ) ∉ Iic E from not_le.mpr (hEb.trans_lt he)) _]
    · exact measurableSet_eq_fun (continuous_gapCutoff a b).measurable
        (measurable_const.indicator measurableSet_Iic)
  rw [integral_congr_ae hf,integratedCount_eq_siteCDF H hH E]
  simp [f,μ,integral_indicator measurableSet_Iic,Measure.real_def]


private theorem rowEmpiricalBelow_comparison (α : ℝ) (t : Hoppings) {N : ℕ} (hN : 0 < N)
    (a E b : ℝ) (ha : a < E) (hb : E < b) (φ : AddCircle PhasePeriod) :
    rowEmpiricalTest α t N (gapCutoff a E) φ ≤ 1-rowEmpiricalAbove α t N E φ ∧
      1-rowEmpiricalAbove α t N E φ ≤ rowEmpiricalTest α t N (gapCutoff E b) φ := by
  have hbelow :
      1-rowEmpiricalAbove α t N E φ =
        (∑ i : Fin N, if eastwardCompressedEigenvalues α t N φ i ≤ E then (1 : ℝ) else 0)/(N : ℝ) := by
    have hn : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    unfold rowEmpiricalAbove
    apply (eq_div_iff hn.ne').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne',sub_eq_iff_eq_add,← Finset.sum_add_distrib]
    symm
    calc
      _ = ∑ _ : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by
        by_cases he : eastwardCompressedEigenvalues α t N φ i ≤ E
        · simp [he,not_lt.mpr he]
        · simp [he,lt_of_not_ge he]
      _ = _ := by simp
  constructor
  · rw [hbelow,rowEmpiricalTest]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    split
    · exact (gapCutoff_bounds _ _ _).2
    · exact (gapCutoff_zero ha (le_of_not_ge (by assumption))).le
  · rw [hbelow,rowEmpiricalTest]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    split
    · exact (gapCutoff_one hb (by assumption)).ge
    · exact (gapCutoff_bounds _ _ _).1

theorem integratedCount_label_boundedGap (α : ℝ) (hα : Irrational α) (t : Hoppings)
    {l r E : ℝ} (hg : BoundedGap (hamiltonian α t) l r) (hlE : l < E) (hEr : E < r) :
    ∃ n m : ℤ, integratedCount (hamiltonian α t) E = (n : ℝ)+(m : ℝ)*α := by
  have ht : t.east ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0 := by
    by_contra h
    push Not at h
    exact no_boundedGap_pureNorth α hα t h.1 h.2.1 h.2.2 l r hg
  let e := E
  have he : e ∈ Ioo l r := ⟨hlE,hEr⟩
  obtain ⟨φ,L,n,m,hL,hφ⟩ := exists_cofinal_eastwardOscillation α hα t ht e
    (hg.2.2.2 e he.1 he.2)
  let H := hamiltonian α t
  let hs := hamiltonian_selfAdjoint α t
  let a := (l+e)/2
  let b := (e+r)/2
  have hla : l < a := by dsimp [a]; linarith [he.1]
  have hae : a < e := by dsimp [a]; linarith [he.1]
  have heb : e < b := by dsimp [b]; linarith [he.2]
  have hbr : b < r := by dsimp [b]; linarith [he.2]
  have hA := gapCutoff_integral H hs hae (fun y hy => hg.2.2.2 y (hla.trans hy.1) (hy.2.trans_lt he.2))
    e hae.le le_rfl
  have hB := gapCutoff_integral H hs heb (fun y hy => hg.2.2.2 y (he.1.trans hy.1) (hy.2.trans_lt hbr))
    e le_rfl heb.le
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hφ
  have hlimA := (tendsto_rowEmpirical α hα t φ (gapCutoff a e) (continuous_gapCutoff a e)).comp hL
  have hlimB := (tendsto_rowEmpirical α hα t φ (gapCutoff e b) (continuous_gapCutoff e b)).comp hL
  change Tendsto _ atTop (𝓝 (∫ z, gapCutoff a e z ∂siteEnergyMeasure H hs)) at hlimA
  change Tendsto _ atTop (𝓝 (∫ z, gapCutoff e b z ∂siteEnergyMeasure H hs)) at hlimB
  rw [hA] at hlimA
  rw [hB] at hlimB
  have h₁ := le_of_tendsto_of_tendsto hlimA hlim
    ((hL.eventually (eventually_gt_atTop 0)).mono fun _ hN => (rowEmpiricalBelow_comparison α t hN a e b hae heb φ).1)
  have h₂ := le_of_tendsto_of_tendsto hlim hlimB
    ((hL.eventually (eventually_gt_atTop 0)).mono fun _ hN => (rowEmpiricalBelow_comparison α t hN a e b hae heb φ).2)
  refine ⟨1-n,-m,?_⟩
  change integratedCount H E = _
  rw [le_antisymm h₁ h₂]
  push_cast
  ring

private theorem integratedCount_eq_zero_below_spectrum (H : PlaneOperator)
    (hH : IsSelfAdjoint H) {E : ℝ} (h : ∀ e ∈ realSpectrum H, E < e) :
    integratedCount H E = 0 := by
  rw [integratedCount_eq_siteCDF H hH, Measure.real_def, siteEnergyMeasure,
    Measure.map_apply continuous_subtype_val.measurable measurableSet_Iic]
  have hp : (Subtype.val : spectrum ℝ H → ℝ) ⁻¹' Iic E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hsp : (e : ℝ) ∈ realSpectrum H := by
      rw [realSpectrum_eq_real_algebraSpectrum H hH]
      exact e.property
    exact (h e hsp).not_ge he
  simp [hp]

private theorem integratedCount_eq_one_above_spectrum (H : PlaneOperator)
    (hH : IsSelfAdjoint H) {E : ℝ} (h : ∀ e ∈ realSpectrum H, e < E) :
    integratedCount H E = 1 := by
  rw [integratedCount_eq_siteCDF H hH, Measure.real_def, siteEnergyMeasure,
    Measure.map_apply continuous_subtype_val.measurable measurableSet_Iic]
  have hp : (Subtype.val : spectrum ℝ H → ℝ) ⁻¹' Iic E = univ := by
    apply Set.eq_univ_of_forall
    intro e
    have hsp : (e : ℝ) ∈ realSpectrum H := by
      rw [realSpectrum_eq_real_algebraSpectrum H hH]
      exact e.property
    exact (h e hsp).le
  simp [hp]

/-- Classify a real resolvent energy directly from the two closed cuts of
the compact spectrum. If both are nonempty, their neighboring endpoints
give the unique bounded spectral gap containing the energy. -/
private theorem resolventExterior_or_boundedGap (H : PlaneOperator)
    (hH : IsSelfAdjoint H) {E : ℝ} (hE : E ∉ realSpectrum H) :
    (∀ e ∈ realSpectrum H, E < e) ∨ (∀ e ∈ realSpectrum H, e < E) ∨
    ∃ l r, BoundedGap H l r ∧ l < E ∧ E < r := by
  let S := realSpectrum H
  have hc : IsCompact S := by
    rw [show S = spectrum ℝ H from realSpectrum_eq_real_algebraSpectrum H hH]
    exact ContinuousFunctionalCalculus.isCompact_spectrum H
  by_cases hL : (S ∩ Iic E).Nonempty
  · by_cases hR : (S ∩ Ici E).Nonempty
    · obtain ⟨l,hl,hlmax⟩ := (hc.inter_right isClosed_Iic).exists_isMaxOn hL continuous_id.continuousOn
      obtain ⟨r,hr,hrmin⟩ := (hc.inter_right isClosed_Ici).exists_isMinOn hR continuous_id.continuousOn
      have hle : l < E := lt_of_le_of_ne hl.2 (fun h => hE (h ▸ hl.1))
      have her : E < r := lt_of_le_of_ne hr.2 (fun h => hE (h.symm ▸ hr.1))
      refine Or.inr (Or.inr ⟨l,r,⟨hle.trans her,hl.1,hr.1,?_⟩,hle,her⟩)
      intro x hx1 hx2 hx
      rcases le_total x E with hxE | hEx
      · exact hx1.not_ge (hlmax ⟨hx,hxE⟩)
      · exact hx2.not_ge (hrmin ⟨hx,hEx⟩)
    · exact Or.inr (Or.inl fun e he => lt_of_not_ge fun h => hR ⟨e,he,h⟩)
  · exact Or.inl fun e he => lt_of_not_ge fun h => hL ⟨e,he,h⟩

/-- The concrete Jacobi samplers of manuscript §6.3 are continuous,
and the coefficient at site `j` is the sample after `j` rotations. -/
theorem eastwardCircle_sampling (α : ℝ) (t : Hoppings) :
    Continuous (fun φ => eastwardBond α t φ 0) ∧
    Continuous (fun φ => eastwardSiteEnergy α t φ 0) ∧
    ∀ (φ : AddCircle PhasePeriod) (j : ℤ),
      eastwardBond α t φ j = eastwardBond α t (φ+longitudinalRotation α j) 0 ∧
      eastwardSiteEnergy α t φ j = eastwardSiteEnergy α t (φ+longitudinalRotation α j) 0 := by
  refine ⟨eastwardBond_continuous_phase α t 0, eastwardSite_continuous_phase α t 0, ?_⟩
  intro φ j
  constructor
  · simp [eastwardBond,eastwardWeight_rotate]
  · rw [eastwardSiteEnergy_rotate,zero_add]

/-- The Haar probability used in the IDS is invariant under the one-site rotation. -/
theorem eastwardCircle_measurePreserving (α : ℝ) :
    MeasurePreserving (fun φ => φ+longitudinalRotation α 1) μ₀ μ₀ :=
  measurePreserving_add_right μ₀ _

/-- Each irrational eastward phase orbit is dense, in the phase-circle
convention used by the Harper samplers. -/
theorem eastwardCircle_denseOrbit (α : ℝ) (hα : Irrational α) (φ : AddCircle PhasePeriod) :
    DenseRange (fun j : ℤ => φ+longitudinalRotation α j) := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have h : Irrational ((2 * Real.pi * α) / PhasePeriod) := by
    convert hα using 1
    change (2 * Real.pi * α) / (2 * Real.pi) = α
    field_simp
  have hd : DenseRange (longitudinalRotation α) := by
    convert AddCircle.denseRange_zsmul_coe_iff.mpr h using 1
    ext j
    unfold longitudinalRotation
    rw [← QuotientAddGroup.mk_zsmul]
    congr 1
    rw [zsmul_eq_mul]
    ring
  have hsur : Function.Surjective (fun x : AddCircle PhasePeriod => φ+x) :=
    fun y => ⟨y-φ, by abel⟩
  exact hsur.denseRange.comp hd (continuous_const.add continuous_id)

/-- Apply the general one-frequency DFZ theorem, with both cut cases,
to the actual Harper row. Taking bond moduli preserves its spectrum and IDS. -/
theorem dfz_corollary_1_3_harper_circle (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (φ : AddCircle PhasePeriod) {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ (eastwardJacobiOperator α t φ)) :
    ∃ n m : ℤ, eastwardJacobiIDS α t E = (n : ℝ)+(m : ℝ)*α := by
  let a := eastwardCircleBondSample α t
  let b := eastwardCircleSiteSample α t
  have ha (ψ : AddCircle PhasePeriod) : 0 ≤ a ψ :=
    norm_nonneg (eastwardBond α t ψ 0)
  have hE' : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b 0) := by
    dsimp only [a,b]
    rw [continuousCircleJacobi_eastward,eastwardModulusRow_spectrum α hα]
    rwa [eastwardJacobi_spectrum_eq_plane α hα] at hE
  obtain ⟨n,m,he⟩ := dfz_corollary_1_3_continuous_circle α hα a b ha E hE'
  refine ⟨n,m,?_⟩
  rw [eastwardJacobiIDS, ← integratedCount_eq_phase_mean_rowCDF]
  simpa only [a,b,continuousCircleIDS_eastward] using he

theorem eastwardJacobiLabels : EastwardJacobiLabels :=
  fun α hα t φ _ hE => dfz_corollary_1_3_harper_circle α hα t φ hE

/-- The checked Extended Harper Theorem 1.1. -/
theorem extendedHarper_theorem_1_1 : GapLaw :=
  gapLaw_of_eastwardJacobiLabels eastwardJacobiLabels

/-- Literal connected-component form of exhaustion: every bounded real
resolvent component is the interval of quantile edges at a unique label. -/
theorem extendedHarper_bounded_component_label (α : ℝ) (hα : Irrational α)
    (t : Hoppings) {E : ℝ} (hE : E ∉ realSpectrum (hamiltonian α t))
    (hlo : BddBelow (connectedComponentIn (realSpectrum (hamiltonian α t))ᶜ E))
    (hhi : BddAbove (connectedComponentIn (realSpectrum (hamiltonian α t))ᶜ E)) :
    let H := hamiltonian α t
    ∃! label : ℤ × ℤ, 0 < filling α label ∧ filling α label < 1 ∧
      connectedComponentIn (realSpectrum H)ᶜ E =
        Ioo (leftEdge H (filling α label)) (rightEdge H (filling α label)) := by
  obtain ⟨l,r,hg,hinside,hcomp⟩ :=
    boundedResolventComponent_has_edges (hamiltonian_selfAdjoint α t) hE hlo hhi
  obtain ⟨p,hp,hu⟩ := (extendedHarper_theorem_1_1 α hα t).2 l r hg
  refine ⟨p,⟨hp.1,hp.2.1,?_⟩,?_⟩
  · exact hcomp.trans (congrArg₂ Ioo hp.2.2.1 hp.2.2.2)
  · intro q hq
    let L := leftEdge (hamiltonian α t) (filling α q)
    let R := rightEdge (hamiltonian α t) (filling α q)
    have heq : Ioo l r = Ioo L R := hcomp.symm.trans hq.2.2
    have hn : L < R := by
      have he : E ∈ Ioo L R := heq ▸ hinside
      exact he.1.trans he.2
    apply hu
    exact ⟨hq.1,hq.2.1,
      (csInf_Ioo hg.1).symm.trans ((congrArg sInf heq).trans (csInf_Ioo hn)),
      (csSup_Ioo hg.1).symm.trans ((congrArg sSup heq).trans (csSup_Ioo hn))⟩

/-- Theorem 1.1 together with the explicit distinct-gap count separation in
the last paragraph of the manuscript's exhaustion proof. The separation is
stated at arbitrary interior energies, not just at the gap midpoints. -/
theorem extendedHarper_gapLaw_and_distinct_gap_counts :
    GapLaw ∧
      ∀ (α : ℝ) (t : Hoppings) {l₁ r₁ l₂ r₂ E₁ E₂ : ℝ},
        BoundedGap (hamiltonian α t) l₁ r₁ →
        BoundedGap (hamiltonian α t) l₂ r₂ →
        E₁ ∈ Ioo l₁ r₁ → E₂ ∈ Ioo l₂ r₂ → (l₁,r₁) ≠ (l₂,r₂) →
        integratedCount (hamiltonian α t) E₁ ≠ integratedCount (hamiltonian α t) E₂ := by
  refine ⟨extendedHarper_theorem_1_1, ?_⟩
  intro α t l₁ r₁ l₂ r₂ E₁ E₂ hg₁ hg₂ h₁ h₂ hne
  rcases le_total E₁ E₂ with h | h
  · exact (integratedCount_lt_for_distinct_boundedGaps α t hg₁ hg₂ h₁ h₂ hne h).ne
  · exact (integratedCount_lt_for_distinct_boundedGaps α t hg₂ hg₁ h₂ h₁ hne.symm h).ne.symm

#print axioms integratedCount_label_boundedGap
#print axioms eastwardCircle_sampling
#print axioms eastwardCircle_measurePreserving
#print axioms eastwardCircle_denseOrbit
#print axioms dfz_corollary_1_3_harper_circle
#print axioms extendedHarper_theorem_1_1
#print axioms extendedHarper_bounded_component_label
#print axioms extendedHarper_gapLaw_and_distinct_gap_counts
end ExtendedHarper
