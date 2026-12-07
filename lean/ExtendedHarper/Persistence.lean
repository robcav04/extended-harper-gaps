import ExtendedHarper.GapPersistence
import ExtendedHarper.HeightDerivative
import ExtendedHarper.MovingFermiCount
import ExtendedHarper.FluxSiteContinuity

/-! Corollary 5.2 (persistence): continuation from a positive weak gap, using Theorem
4.1 along the logarithmic restoring path and the gap-height derivative of Proposition
5.1. -/

noncomputable section
namespace ExtendedHarper
set_option maxHeartbeats 1750000
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace

/-- Theorem 4.1 along the logarithmic restoring path `s = e^t`, `t ≤ 0`: the potential
is at least `log C` everywhere and equals `log C` on the spectrum. -/
def RestoringFloor (α C D x y : ℝ) : Prop :=
  ∀ t ≤ 0, ∀ e : ℝ,
    (Real.log C : EReal) ≤ restoringLogPotentialAt α C D x y t e ∧
    ((e : ℂ) ∈ spectrum ℂ (restoringLogHamiltonian α C D x y t) →
      restoringLogPotentialAt α C D x y t e = (Real.log C : EReal))

/-- Corollary 5.2, monotonicity: while the gap at filling `N` stays open, the
gap height at its stationary energy is nondecreasing in `log s`. Near each
strength the implicit branch of the stationary energy keeps the filling `N`
(stability of the filling in a gap), so it is the stationary energy of the same
gap, and the quadrant-mass formula (5.2) gives a nonnegative derivative. -/
theorem logHeight_monotoneOn {α C D x y N : ℝ} (hN₀ : 0 < N) (hN₁ : N < 1)
    {S : Set ℝ} (hS : Convex ℝ S) {F : ℝ → ℝ}
    (hF : ∀ t ∈ S, F t ∈ Ioo (leftEdge (restoringLogHamiltonian α C D x y t) N)
        (rightEdge (restoringLogHamiltonian α C D x y t) N) ∧
      planeRealGreen (restoringLogHamiltonian α C D x y t) (F t) = 0) :
    MonotoneOn (fun t => restoringLogHeightAt α C D x y t (F t)) S := by
  let H := restoringLogHamiltonian α C D x y
  let L := fun t => leftEdge (H t) N
  let R := fun t => rightEdge (H t) N
  let U := fun t => restoringLogHeightAt α C D x y t (F t)
  have hH : ContDiff ℝ 1 H := restoringLogPath_contDiff α C D x y
  have hsa (t : ℝ) : IsSelfAdjoint (H t) := restoringLogHamiltonian_selfAdjoint α C D x y t
  have hmag (t : ℝ) : H t ∈ magneticAlgebra α :=
    hamiltonian_mem_magneticAlgebra α (restoringHops C D x y (Real.exp t))
  have hgap (t : ℝ) (ht : t ∈ S) : ∀ e ∈ Ioo (L t) (R t), (e : ℂ) ∉ spectrum ℂ (H t) :=
    fun e he => (edges_boundedGap α (restoringHops C D x y (Real.exp t)) N hN₀ hN₁
      ((hF t ht).1.1.trans (hF t ht).1.2)).2.2.2 e he.1 he.2
  let v := fun t => resolvent (H t) (F t : ℂ) origin
  let W := fun t => 2*(inner ℂ (quadrantSiteOperator (v t)) (v t)).re/‖v t‖^2
  have hu (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt U (W t) S t := by
    obtain ⟨G,hGt,hGc,hG⟩ := planeGreen_critical_branch hsa hH.contDiffAt
      (hgap t ht (F t) (hF t ht).1) (hF t ht).2
    have hE₀ : F t ∉ realSpectrum (H t) := hgap t ht (F t) (hF t ht).1
    have hGtend : Tendsto G (𝓝 t) (𝓝 (F t)) := by
      rw [← hGt]
      exact hGc.continuousAt.tendsto
    have hcount := eventually_integratedCount_movingEnergy_eq_kato α (H := H) (H₀ := H t)
      hH.continuous.continuousAt.tendsto (Eventually.of_forall hsa)
      (Eventually.of_forall hmag) (hsa t) (hmag t) hGtend hE₀
    have hN : integratedCount (H t) (F t) = N :=
      integratedCount_eq_inside_edges (H t) (hsa t) hN₀ hN₁ (hF t ht).1.1 (hF t ht).1.2
    have hmem : (t,G t) ∈ {z : ℝ × ℝ | (z.2 : ℂ) ∉ spectrum ℂ (H z.1)} := by
      change (G t : ℂ) ∉ spectrum ℂ (H t)
      rw [hGt]
      exact hE₀
    have hp : ContinuousAt (fun w => (w,G w)) t := continuousAt_id.prodMk hGc.continuousAt
    have hres : ∀ᶠ w in 𝓝 t, (G w : ℂ) ∉ spectrum ℂ (H w) :=
      hp.eventually ((jointPlaneResolvent_open H hH.continuous).eventually_mem hmem)
    have hin : ∀ᶠ w in 𝓝 t, G w ∈ Ioo (L w) (R w) := by
      filter_upwards [hcount, hres] with w hw hrw
      exact count_resolvent_inside_quantiles (H w) (hsa w) (G w) N hN₀ hN₁
        hrw (hw.trans hN)
    have hn : F =ᶠ[𝓝[S] t] G := by
      filter_upwards [hin.filter_mono nhdsWithin_le_nhds, hG.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with w hw hz hwS
      exact (planeRealGreen_strictAntiOn_gap (hsa w) (hgap w hwS)).injOn (hF w hwS).1 hw
        ((hF w hwS).2.trans hz.symm)
    have hE : (G t : ℂ) ∉ spectrum ℂ (H t) := by rw [hGt]; exact hE₀
    have hzero : planeRealGreen (H t) (G t) = 0 := by rw [hGt]; exact (hF t ht).2
    have hd := restoringGap_height_derivative_all_flux C D x y
      (hGc.differentiableAt (by simp)).hasDerivAt hE hzero
    dsimp only at hd
    rw [hGt] at hd
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [hn] with w hw
    simp only [U,hw,restoringLogHeightAt,restoringLogHamiltonian]
  exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := W) hS
    (fun t ht => (hu t ht).continuousWithinAt) (fun t ht => (hu t (interior_subset ht)).mono interior_subset)
    (fun t _ => div_nonneg (mul_nonneg (by norm_num) (quadrantSiteOperator_inner_nonneg (v t)))
      (sq_nonneg _))

theorem gap_persists_log {α C D x y N a b : ℝ} (hfloor : RestoringFloor α C D x y)
    (hN₀ : 0 < N) (hN₁ : N < 1) (hab : a ≤ b) (hb : b ≤ 0)
    (hstart : leftEdge (restoringLogHamiltonian α C D x y a) N <
      rightEdge (restoringLogHamiltonian α C D x y a) N) :
    leftEdge (restoringLogHamiltonian α C D x y b) N <
      rightEdge (restoringLogHamiltonian α C D x y b) N := by
  let H := restoringLogHamiltonian α C D x y
  let L := fun t => leftEdge (H t) N
  let R := fun t => rightEdge (H t) N
  have hH : Continuous H := (restoringLogPath_contDiff α C D x y).continuous
  change L a < R a at hstart
  change L b < R b
  by_contra! hclose
  -- A fixed interior energy continues the same occupied projection locally.
  have hlocal : IsOpen {t : ℝ | L t < R t} := isOpen_iff_mem_nhds.mpr (by
    intro t ht
    obtain ⟨E,hEL,hER⟩ := exists_between (show L t < R t from ht)
    have h := eventually_fixedEnergy_inside_same_edges α
      (t := fun t => restoringHops C D x y (Real.exp t)) hH.continuousAt hN₀ hN₁
      (show E ∈ Ioo (L t) (R t) from ⟨hEL,hER⟩)
    filter_upwards [h] with s hs
    exact hs.1.trans hs.2)
  have hclosed : IsClosed {t : ℝ | R t ≤ L t} := by
    convert hlocal.isClosed_compl using 1
    ext t
    simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  -- The first closed strength is the right endpoint of that continuation.
  let K := Icc a b ∩ {t | R t ≤ L t}
  have hk : IsCompact K := isCompact_Icc.inter_right hclosed
  obtain ⟨c,hc,hmin⟩ := hk.exists_isMinOn ⟨b,⟨⟨hab,le_rfl⟩,hclose⟩⟩
    (continuous_id.continuousOn : ContinuousOn (fun t : ℝ => t) K)
  have hca : a < c := hc.1.1.lt_of_ne (fun e => hstart.not_ge (by simpa [← e] using hc.2))
  let S := Ico a c
  have hs : a ∈ S := ⟨le_rfl,hca⟩
  have hopen (t : ℝ) (ht : t ∈ S) : L t < R t := by
    by_contra! hh
    have hm := hmin (show t ∈ K from ⟨⟨ht.1,ht.2.le.trans hc.1.2⟩,hh⟩)
    exact ht.2.not_ge hm
  have hbg (t : ℝ) (ht : t ∈ S) : BoundedGap (H t) (L t) (R t) :=
    edges_boundedGap α (restoringHops C D x y (Real.exp t)) N hN₀ hN₁ (hopen t ht)
  have hgap (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ Ioo (L t) (R t)) :
      (e : ℂ) ∉ spectrum ℂ (H t) := (hbg t ht).2.2.2 e he.1 he.2
  let U := restoringLogPotentialAt α C D x y
  have htle (t : ℝ) (ht : t ∈ S) : t ≤ 0 := ht.2.le.trans (hc.1.2.trans hb)
  have pex (t : ℝ) (ht : t ∈ S) : ∃ e : ℝ,
      e ∈ Ioo (L t) (R t) ∧ (Real.log C : EReal) < U t e ∧ planeRealGreen (H t) e = 0 := by
    obtain ⟨e,⟨hie,_,hpos,hzero⟩,_⟩ := gapSitePotential_unique_interior_max
      (restoringLogHamiltonian_selfAdjoint α C D x y t) (hopen t ht) (hgap t ht)
      (fun e _ => (hfloor t (htle t ht) e).1)
      ((hfloor t (htle t ht) (L t)).2 (hbg t ht).2.1)
      ((hfloor t (htle t ht) (R t)).2 (hbg t ht).2.2.1)
    exact ⟨e,hie,hpos,hzero⟩
  let F (t : ℝ) : ℝ := if ht : t ∈ S then (pex t ht).choose else 0
  have hp (t : ℝ) (ht : t ∈ S) : F t ∈ Ioo (L t) (R t) ∧
      (Real.log C : EReal) < U t (F t) ∧ planeRealGreen (H t) (F t) = 0 := by
    simpa only [F,dite_eq_left ht] using (pex t ht).choose_spec
  have hm := logHeight_monotoneOn (α := α) (C := C) (D := D) (x := x) (y := y)
    hN₀ hN₁ (F := F) (convex_Ico a c) (fun t ht => ⟨(hp t ht).1,(hp t ht).2.2⟩)
  have hval (t : ℝ) (ht : t ∈ S) :
      U t (F t) = ((restoringLogHeightAt α C D x y t (F t) + Real.log C : ℝ) : EReal) := by
    rw [restoringLogHeightAt, sub_add_cancel]
    exact (gapLogPotential_eq_siteLogPotential (H t)
      (restoringLogHamiltonian_selfAdjoint α C D x y t) (F t)
      (real_not_mem_spectrum_of_complex (hgap t ht (F t) (hp t ht).1))).symm
  have hkeep (t : ℝ) (ht : t ∈ S) : U a (F a) ≤ U t (F t) := by
    rw [hval a hs,hval t ht,EReal.coe_le_coe_iff]
    exact add_le_add (hm hs ht ht.1) le_rfl
  have hstartPos : (Real.log C : EReal) < U a (F a) := (hp a hs).2.1
  have hcb : c ∈ closure S := by
    rw [show S = Ico a c from rfl,closure_Ico hca.ne]
    exact ⟨hca.le,le_rfl⟩
  obtain ⟨u, hu, huc⟩ := mem_closure_iff_seq_limit.mp hcb
  -- The maximising energies lie in a common bounded interval: every gap
  -- edge is a spectral value, bounded by the norm of the Hamiltonian.
  let B := 2*|x|+2*|y|+2*|C|+2*|D|
  have hnormH (t : ℝ) (ht : t ≤ 0) : ‖H t‖ ≤ B := by
    have hs0 : 0 < Real.exp t := Real.exp_pos t
    have hs1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
    have hs2 : Real.exp t ^ 2 ≤ 1 := by nlinarith
    refine (hamiltonian_norm_le_fluxUniform α (restoringHops C D x y (Real.exp t))).trans ?_
    simp only [fluxUniformNormBound, restoringHops, abs_mul, abs_of_pos hs0,
      abs_of_nonneg (sq_nonneg (Real.exp t)), B]
    nlinarith [abs_nonneg x, abs_nonneg y, abs_nonneg D,
      mul_le_of_le_one_left (abs_nonneg x) hs1, mul_le_of_le_one_left (abs_nonneg y) hs1,
      mul_le_of_le_one_left (abs_nonneg D) hs2]
  have hspecB (t : ℝ) (ht : t ≤ 0) (z : ℝ) (hz : z ∈ realSpectrum (H t)) : |z| ≤ B := by
    have h := spectrum.norm_le_norm_mul_of_mem (show (z : ℂ) ∈ spectrum ℂ (H t) from hz)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans ((mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le).trans (hnormH t ht))
  have hbnd (j : ℕ) : F (u j) ∈ Icc (-B) B := by
    have hl := hspecB (u j) (htle (u j) (hu j)) _ (hbg (u j) (hu j)).2.1
    have hr := hspecB (u j) (htle (u j) (hu j)) _ (hbg (u j) (hu j)).2.2.1
    exact ⟨by linarith [(abs_le.mp hl).1, (hp _ (hu j)).1.1],
      by linarith [(abs_le.mp hr).2, (hp _ (hu j)).1.2]⟩
  obtain ⟨e,he,f,hf,hfe⟩ := isCompact_Icc.tendsto_subseq hbnd
  let T (j : ℕ) := u (f j)
  have ht : Tendsto T atTop (𝓝 c) := huc.comp hf.tendsto_atTop
  have hEt : Tendsto (fun j => F (T j)) atTop (𝓝 e) := hfe
  have htS (j : ℕ) : T j ∈ S := hu _
  have hupper : UpperSemicontinuous (fun z : ℝ × ℝ => U z.1 z.2) :=
    upperSemicontinuous_siteLogPotential_path hH (restoringLogHamiltonian_selfAdjoint α C D x y)
  have hvalc : U a (F a) ≤ U c e := by
    by_contra! hlt
    have hevent := (ht.prodMk_nhds hEt).eventually
      ((upperSemicontinuousAt_iff.mp (hupper.upperSemicontinuousAt (c,e))) _ hlt)
    obtain ⟨j,hj⟩ := hevent.exists
    exact (hkeep (T j) (htS j)).not_gt hj
  have heRes : e ∉ realSpectrum (H c) := by
    intro h
    have hz := (hfloor c (hc.1.2.trans hb) e).2 h
    exact (hstartPos.trans_le hvalc).ne' hz
  -- A common resolvent interval contains the maximisers at the limiting strength.
  obtain ⟨δ,hδ,hwindow⟩ := eventually_fixed_interval_same_filling α
    hH.continuousAt (fun j => restoringLogHamiltonian_selfAdjoint α C D x y j)
    (fun j => hamiltonian_mem_magneticAlgebra α (restoringHops C D x y (Real.exp j)))
    heRes (show integratedCount (H c) e = integratedCount (H c) e from rfl)
  have hEwin : ∀ᶠ j in atTop, F (T j) ∈ Ioo (e-δ) (e+δ) :=
    hEt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hmatch : ∀ᶠ j in atTop, integratedCount (H (T j)) (F (T j)) =
      integratedCount (H c) e := by
    filter_upwards [ht.eventually hwindow,hEwin] with j hj hEj
    exact (hj _ (Ioo_subset_Icc_self hEj)).2
  obtain ⟨j,hj⟩ := hmatch.exists
  have hN : integratedCount (H c) e = N := hj.symm.trans
    (integratedCount_eq_inside_edges (H (T j))
      (restoringLogHamiltonian_selfAdjoint α C D x y (T j)) hN₀ hN₁
      (hp _ (htS j)).1.1 (hp _ (htS j)).1.2)
  have hnew : e ∈ Ioo (L c) (R c) :=
    count_resolvent_inside_quantiles (H c)
      (restoringLogHamiltonian_selfAdjoint α C D x y c) e N hN₀ hN₁ heRes hN
  exact (hnew.1.trans hnew.2).not_ge hc.2

theorem gap_persists {α C D x y N a b : ℝ} (hfloor : RestoringFloor α C D x y)
    (hN₀ : 0 < N) (hN₁ : N < 1) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hstart : leftEdge (hamiltonian α (restoringHops C D x y a)) N <
      rightEdge (hamiltonian α (restoringHops C D x y a)) N) :
    leftEdge (hamiltonian α (restoringHops C D x y b)) N <
      rightEdge (hamiltonian α (restoringHops C D x y b)) N := by
  have hbp := ha.trans_le hab
  have hs : Real.log a ≤ Real.log b := Real.strictMonoOn_log.monotoneOn ha hbp hab
  have hz : Real.log b ≤ 0 := Real.log_nonpos hbp.le hb
  have hh := gap_persists_log hfloor hN₀ hN₁ hs hz
    (by simpa [restoringLogHamiltonian,Real.exp_log ha] using hstart)
  simpa [restoringLogHamiltonian,Real.exp_log hbp] using hh

end ExtendedHarper
