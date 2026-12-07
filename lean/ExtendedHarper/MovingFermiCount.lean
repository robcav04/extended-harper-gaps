import ExtendedHarper.FermiProjection
import ExtendedHarper.GapEdges

/-! Stability of the filling in a gap (§2.1): the trace of the occupied projection is
unchanged under simultaneous changes of the energy and the hopping strengths. -/

noncomputable section
namespace ExtendedHarper
open Filter Set Topology MeasureTheory

/-- A moving energy stays at the same count locally along a continuous
hopping path, provided it starts at a resolvent energy. Kato's
intertwiner in the magnetic algebra supplies the perturbation step. -/
theorem eventually_integratedCount_movingEnergy_eq_kato {X : Type*} {l : Filter X}
    (α : ℝ) {H : X → PlaneOperator} {H₀ : PlaneOperator}
    (hH : Tendsto H l (𝓝 H₀)) (hs : ∀ᶠ x in l, IsSelfAdjoint (H x))
    (hm : ∀ᶠ x in l, H x ∈ magneticAlgebra α)
    (hs₀ : IsSelfAdjoint H₀) (hm₀ : H₀ ∈ magneticAlgebra α)
    {E : X → ℝ} {E₀ : ℝ} (hE : Tendsto E l (𝓝 E₀))
    (hE₀ : E₀ ∉ realSpectrum H₀) :
    ∀ᶠ x in l, integratedCount (H x) (E x) = integratedCount H₀ E₀ := by
  have hES : E₀ ∉ spectrum ℝ H₀ := by
    rwa [← realSpectrum_eq_real_algebraSpectrum H₀ hs₀]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (spectrum.isClosed H₀).isOpen_compl E₀ hES
  let S := Icc (E₀ - ε/2) (E₀ + ε/2)
  have hsub : spectrum ℝ H₀ ⊆ Sᶜ := by
    intro e he heS
    have hw : e ∈ Metric.ball E₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h := (show e ∈ S from heS)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact hb hw he
  have hne := (upperHemicontinuous_spectrum ℝ PlaneOperator).upperHemicontinuousAt H₀ _
    (isClosed_Icc.isOpen_compl.mem_nhdsSet.mpr hsub)
  have hnE : ∀ᶠ x in l, E x ∈ Ioo (E₀ - ε/2) (E₀ + ε/2) :=
    hE.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [eventually_integratedCount_eq α hH hs hm hs₀ hm₀ E₀ hE₀,
    hH.eventually hne, hs, hnE] with x hcount hspec hsx hEx
  have hv : ∀ e ∈ S, e ∉ realSpectrum (H x) := by
    intro e he
    rw [realSpectrum_eq_real_algebraSpectrum _ hsx]
    exact fun ht => subset_of_mem_nhdsSet hspec ht he
  refine Eq.trans ?_ hcount
  rcases le_total E₀ (E x) with hl | hr
  · exact integratedCount_eq_of_no_spectrum (H x) hsx hl
      fun _ h => hv _ ⟨by linarith [h.1], h.2.trans hEx.2.le⟩
  · exact (integratedCount_eq_of_no_spectrum (H x) hsx hr
      fun _ h => hv _ ⟨hEx.1.le.trans h.1.le, by linarith [h.2]⟩).symm

/-- The filling is constant along a connected path of operators and
energies in the resolvent. The path may be an interval subtype. -/
theorem integratedCount_eq_along_resolvent_path_kato {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] (α : ℝ)
    {H : X → PlaneOperator} {E : X → ℝ} (hH : Continuous H) (hE : Continuous E)
    (hs : ∀ x, IsSelfAdjoint (H x)) (hm : ∀ x, H x ∈ magneticAlgebra α)
    (hg : ∀ x, E x ∉ realSpectrum (H x)) (x y : X) :
    integratedCount (H x) (E x) = integratedCount (H y) (E y) := by
  have hc : IsLocallyConstant (fun t => integratedCount (H t) (E t)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      eventually_integratedCount_movingEnergy_eq_kato α hH.continuousAt
        (Eventually.of_forall hs) (Eventually.of_forall hm) (hs z) (hm z)
        hE.continuousAt (hg z)
  exact hc.apply_eq_of_preconnectedSpace x y

private theorem integratedCount_norm_tails (H : PlaneOperator) (hs : IsSelfAdjoint H) :
    let B := ‖H‖ * ‖(1 : PlaneOperator)‖ + 1
    (∀ E ≤ -B, integratedCount H E = 0) ∧ (∀ E ≥ B, integratedCount H E = 1) := by
  dsimp only
  let B := ‖H‖ * ‖(1 : PlaneOperator)‖ + 1
  have hb (e : spectrum ℝ H) : -B < e.val ∧ e.val < B := by
    have hh := spectrum.norm_le_norm_mul_of_mem e.property
    rw [Real.norm_eq_abs] at hh
    obtain ⟨h₁, h₂⟩ := abs_le.mp hh
    exact ⟨by dsimp [B]; linarith, by dsimp [B]; linarith⟩
  constructor <;> intro E hE <;>
    rw [integratedCount_eq_siteCDF H hs, measureReal_def, siteEnergyMeasure,
      Measure.map_apply continuous_subtype_val.measurable measurableSet_Iic]
  · have hp : (Subtype.val : spectrum ℝ H → ℝ) ⁻¹' Iic E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact not_le_of_gt (hE.trans_lt (hb e).1) he
    simp [hp]
  · have hp : (Subtype.val : spectrum ℝ H → ℝ) ⁻¹' Iic E = univ := by
      apply Set.eq_univ_of_forall
      intro e
      exact (hb e).2.le.trans hE
    simp [hp]

theorem count_resolvent_inside_quantiles
    (H : PlaneOperator) (hH : IsSelfAdjoint H) (E N : ℝ) (hN₀ : 0 < N) (hN₁ : N < 1)
    (hE : E ∉ realSpectrum H) (hcount : integratedCount H E = N) :
    E ∈ Ioo (leftEdge H N) (rightEdge H N) := by
  obtain ⟨ε,hε,hconst⟩ := integratedCount_locally_constant H hH E hE
  have hleft : integratedCount H (E-ε/2) = N :=
    (hconst (E-ε/2) E (by linarith) (by linarith) (by linarith)).symm.trans hcount
  have hright : integratedCount H (E+ε/2) = N :=
    (hconst E (E+ε/2) (by linarith) (by linarith) (by linarith)).trans hcount
  let B := ‖H‖*‖(1 : PlaneOperator)‖+1
  obtain ⟨hlo,hhi⟩ := integratedCount_norm_tails H hH
  have hB : BddBelow {z : ℝ | N ≤ integratedCount H z} := by
    refine ⟨-B,fun z hz => ?_⟩
    by_contra! hu
    change N ≤ integratedCount H z at hz
    rw [hlo z hu.le] at hz
    exact hN₀.not_ge hz
  have htop : ({z : ℝ | N < integratedCount H z} : Set ℝ).Nonempty :=
    ⟨B,by change N < integratedCount H B; rwa [hhi B le_rfl]⟩
  have hL : leftEdge H N ≤ E-ε/2 := csInf_le hB (show N ≤ integratedCount H (E-ε/2) from hleft.ge)
  have hR : E+ε/2 ≤ rightEdge H N := le_csInf htop (fun z hz => by
    by_contra! hb
    have h := (integratedCount_mono H hH hb.le).trans_eq hright
    exact (show N < integratedCount H z from hz).not_ge h)
  exact ⟨by linarith,by linarith⟩

/-- Stability of the filling (§2.1): a fixed closed interval stays in the resolvent set
nearby, and the trace of the occupied projection is kept by Kato's intertwiner. -/
theorem eventually_fixed_interval_same_filling {X : Type*} [TopologicalSpace X]
    (α : ℝ) {H : X → PlaneOperator} {z₀ : X}
    (hH : ContinuousAt H z₀) (hsa : ∀ z, IsSelfAdjoint (H z))
    (hmag : ∀ z, H z ∈ magneticAlgebra α) {E N : ℝ}
    (hE : E ∉ realSpectrum (H z₀)) (hN : integratedCount (H z₀) E = N) :
    ∃ δ > 0, ∀ᶠ z in 𝓝 z₀, ∀ e ∈ Icc (E-δ) (E+δ),
      e ∉ realSpectrum (H z) ∧ integratedCount (H z) e = N := by
  have hES : E ∉ spectrum ℝ (H z₀) := by
    rwa [← realSpectrum_eq_real_algebraSpectrum (H z₀) (hsa z₀)]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (spectrum.isClosed (H z₀)).isOpen_compl E hES
  let S := Icc (E-ε/2) (E+ε/2)
  have hsub : spectrum ℝ (H z₀) ⊆ Sᶜ := by
    intro e he heS
    have hmem : e ∈ Metric.ball E ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h := (show e ∈ S from heS)
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    exact hball hmem he
  have hne := (upperHemicontinuous_spectrum ℝ PlaneOperator).upperHemicontinuousAt (H z₀) _
    (isClosed_Icc.isOpen_compl.mem_nhdsSet.mpr hsub)
  have hcount := eventually_integratedCount_eq α hH
    (Eventually.of_forall hsa) (Eventually.of_forall hmag) (hsa z₀) (hmag z₀) E hE
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [hH.eventually hne,hcount] with z hz hc e he
  have hsafe (w : ℝ) (hw : w ∈ S) : w ∉ realSpectrum (H z) := by
    rw [realSpectrum_eq_real_algebraSpectrum _ (hsa z)]
    exact fun ht => subset_of_mem_nhdsSet hz ht hw
  have heS : e ∈ S := he
  change E-ε/2 ≤ e ∧ e ≤ E+ε/2 at heS
  refine ⟨hsafe e heS,?_⟩
  rw [← hN,← hc]
  rcases le_total E e with hl | hr
  · apply integratedCount_eq_of_no_spectrum (H z) (hsa z) hl
    intro w hw
    exact hsafe w ⟨by linarith [hw.1],by linarith [hw.2,heS.2]⟩
  · symm
    apply integratedCount_eq_of_no_spectrum (H z) (hsa z) hr
    intro w hw
    exact hsafe w ⟨by linarith [hw.1,heS.1],by linarith [hw.2]⟩

/-- An energy inside a gap stays between the same gap edges for nearby parameters, by
the stability of the filling at fixed energy (§2.1), without continuity of the edges. -/
theorem eventually_fixedEnergy_inside_same_edges {X : Type*} [TopologicalSpace X]
    (α : ℝ) {t : X → Hoppings} {z₀ : X}
    (hH : ContinuousAt (fun z => hamiltonian α (t z)) z₀) {E N : ℝ}
    (hN₀ : 0 < N) (hN₁ : N < 1)
    (hE : E ∈ Ioo (leftEdge (hamiltonian α (t z₀)) N)
      (rightEdge (hamiltonian α (t z₀)) N)) :
    ∀ᶠ z in 𝓝 z₀, E ∈ Ioo (leftEdge (hamiltonian α (t z)) N)
      (rightEdge (hamiltonian α (t z)) N) := by
  let H := fun z => hamiltonian α (t z)
  have hs (z : X) : IsSelfAdjoint (H z) := hamiltonian_selfAdjoint α (t z)
  have hm (z : X) : H z ∈ magneticAlgebra α := hamiltonian_mem_magneticAlgebra α (t z)
  have hRes : E ∉ realSpectrum (H z₀) :=
    (edges_boundedGap α (t z₀) N hN₀ hN₁ (hE.1.trans hE.2)).2.2.2 E hE.1 hE.2
  obtain ⟨δ,hδ,ht⟩ := eventually_fixed_interval_same_filling α hH hs hm hRes
    (integratedCount_eq_inside_edges (H z₀) (hs z₀) hN₀ hN₁ hE.1 hE.2)
  filter_upwards [ht] with z hz
  obtain ⟨hres,hcount⟩ := hz E ⟨by linarith,by linarith⟩
  exact count_resolvent_inside_quantiles (H z) (hs z) E N hN₀ hN₁ hres hcount

end ExtendedHarper
