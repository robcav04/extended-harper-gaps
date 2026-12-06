import ExtendedHarper.QuadrantHeightPrinted
import ExtendedHarper.IrrationalOrdinaryRowGrowth
import ExtendedHarper.GapJointSemicontinuity
import ExtendedHarper.FiniteSquareLimit
import ExtendedHarper.FreeChainMomentum
import ExtendedHarper.VacancyHeightProposition

/-! Continuation by the manuscript's positive gap height at fixed filling. -/

noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace ExtendedHarper
set_option maxHeartbeats 1750000

def restoringLogHamiltonian (α C D x y s : ℝ) : PlaneOperator :=
  hamiltonian α (restoringHops C D x y (Real.exp s))

theorem restoringLogHamiltonian_selfAdjoint (α C D x y s : ℝ) :
    IsSelfAdjoint (restoringLogHamiltonian α C D x y s) :=
  hamiltonian_selfAdjoint α _

def restoringLogHeightAt (α C D x y s e : ℝ) : ℝ :=
  gapLogPotential (restoringLogHamiltonian α C D x y s)
    (restoringLogHamiltonian_selfAdjoint α C D x y s) e - Real.log C

def restoringLogPotentialAt (α C D x y s e : ℝ) : EReal :=
  siteLogPotential (siteEnergyMeasure (restoringLogHamiltonian α C D x y s)
    (restoringLogHamiltonian_selfAdjoint α C D x y s)) e

/-- Section 5: the logarithmic height on an open gap is the ordinary
southeast-row Lyapunov exponent. -/
theorem restoringLogPotentialAt_eq_southeastRow {α C D x y t : ℝ} (hα : Irrational α)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (ht : t ≤ 0) (e : ℝ) :
    restoringLogPotentialAt α C D x y t e =
      ((southeastRowLyapunov C D x y (Real.exp t) α (e : ℂ) + Real.log C : ℝ) : EReal) :=
  southeastRowLyapunov_Thouless_real hα hC hD hx
    ⟨(Real.exp_pos t).le,Real.exp_le_one_iff.mpr ht⟩
    (fun z => continuousAt_undividedLyapunov_irrational hC D x y (Real.exp t) (α,z) hα) e

theorem restoringLogHeightAt_eq_southeastRow {α C D x y t e : ℝ} (hα : Irrational α)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (ht : t ≤ 0)
    (he : (e : ℂ) ∉ spectrum ℂ (restoringLogHamiltonian α C D x y t)) :
    restoringLogHeightAt α C D x y t e =
      southeastRowLyapunov C D x y (Real.exp t) α (e : ℂ) := by
  have hu := (gapLogPotential_eq_siteLogPotential _ _ e (real_not_mem_spectrum_of_complex he)).trans
    (restoringLogPotentialAt_eq_southeastRow hα hC hD hx ht e)
  unfold restoringLogHeightAt
  rw [EReal.coe_eq_coe_iff] at hu
  rw [hu,add_sub_cancel_right]

theorem restoringLogHeight_monotoneOn {α C D x y : ℝ} (hα : Irrational α)
    {S : Set ℝ} (hS : Convex ℝ S) {L R F : ℝ → ℝ}
    (hL : Continuous L) (hR : Continuous R)
    (hF : ∀ t ∈ S, F t ∈ Ioo (L t) (R t) ∧
      planeRealGreen (restoringLogHamiltonian α C D x y t) (F t) = 0)
    (hg : ∀ t ∈ S, ∀ e ∈ Ioo (L t) (R t),
      (e : ℂ) ∉ spectrum ℂ (restoringLogHamiltonian α C D x y t)) :
    MonotoneOn (fun t => restoringLogHeightAt α C D x y t (F t)) S := by
  let H := restoringLogHamiltonian α C D x y
  let U := fun t => restoringLogHeightAt α C D x y t (F t)
  have hH : ContDiff ℝ 1 H := restoringLogPath_contDiff α C D x y
  let v := fun t => resolvent (H t) (F t : ℂ) origin
  let W := fun t => 2*(inner ℂ (quadrantSiteOperator (v t)) (v t)).re/‖v t‖^2
  have hu (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt U (W t) S t := by
    obtain ⟨G,hGt,hGc,hG⟩ := planeGreen_critical_branch
      (restoringLogHamiltonian_selfAdjoint α C D x y) hH.contDiffAt
      (hg t ht (F t) (hF t ht).1) (hF t ht).2
    have hGl : ∀ᶠ w in 𝓝 t, L w < G w :=
      (hL.continuousAt.eventually_lt hGc.continuousAt) (by rw [hGt]; exact (hF t ht).1.1)
    have hGr : ∀ᶠ w in 𝓝 t, G w < R w :=
      (hGc.continuousAt.eventually_lt hR.continuousAt) (by rw [hGt]; exact (hF t ht).1.2)
    have hn : F =ᶠ[𝓝[S] t] G := by
      filter_upwards [hGl.filter_mono nhdsWithin_le_nhds,hGr.filter_mono nhdsWithin_le_nhds,
        hG.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw₁ hw₂ hz hw
      exact (planeRealGreen_strictAntiOn_gap (restoringLogHamiltonian_selfAdjoint α C D x y w)
        (hg w hw)).injOn (hF w hw).1 ⟨hw₁,hw₂⟩ ((hF w hw).2.trans hz.symm)
    have hE : (G t : ℂ) ∉ spectrum ℂ (H t) := by rw [hGt]; exact hg t ht (F t) (hF t ht).1
    have hzero : planeRealGreen (H t) (G t) = 0 := by rw [hGt]; exact (hF t ht).2
    have hd := restoringGap_height_derivative_printed hα C D x y
      (hGc.differentiableAt (by simp)).hasDerivAt hE hzero
    dsimp only at hd
    rw [← quadrantHeight_ratio_eq_sums,hGt] at hd
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [hn] with w hw
    simp only [U,hw,restoringLogHeightAt,restoringLogHamiltonian]
  exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := W) hS
    (fun t ht => (hu t ht).continuousWithinAt) (fun t ht => (hu t (interior_subset ht)).mono interior_subset)
    (fun t _ => div_nonneg (mul_nonneg (by norm_num) (quadrantSiteOperator_inner_nonneg (v t)))
      (sq_nonneg _))

#print axioms restoringLogHeight_monotoneOn

/-- No first closure can occur, even at the endpoint of the restoring
path: upper semicontinuity would give a spectral point positive excess. -/
theorem restoringGap_persists_log {α C D x y N a b : ℝ} (hα : Irrational α)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < N) (hN₁ : N < 1) (hab : a ≤ b) (hb : b ≤ 0)
    (hstart : leftEdge (restoringLogHamiltonian α C D x y a) N <
      rightEdge (restoringLogHamiltonian α C D x y a) N) :
    leftEdge (restoringLogHamiltonian α C D x y b) N <
      rightEdge (restoringLogHamiltonian α C D x y b) N := by
  let H := restoringLogHamiltonian α C D x y
  let L := fun t => leftEdge (H t) N
  let R := fun t => rightEdge (H t) N
  have hH : Continuous H := (restoringLogPath_contDiff α C D x y).continuous
  have ⟨hL,hR⟩ : Continuous L ∧ Continuous R :=
    edges_continuous_along_path α (fun t => restoringHops C D x y (Real.exp t)) hH hN₀ hN₁
  change L a < R a at hstart
  change L b < R b
  by_contra! hclose
  let K := Icc a b ∩ {t | R t ≤ L t}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_le hR hL)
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
  have hexp (t : ℝ) (ht : t ≤ 0) : Real.exp t ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos t).le,Real.exp_le_one_iff.mpr ht⟩
  let row (t e : ℝ) := southeastRowLyapunov C D x y (Real.exp t) α (e : ℂ)
  have hUrow (t : ℝ) (ht : t ∈ S) (e : ℝ) : U t e = ((row t e + Real.log C : ℝ) : EReal) :=
    restoringLogPotentialAt_eq_southeastRow hα hC hD hx (ht.2.le.trans (hc.1.2.trans hb)) e
  have pex (t : ℝ) (ht : t ∈ S) : ∃ e : ℝ, e ∈ Ioo (L t) (R t) ∧
      (0 < row t e ∧ IsMaxOn (row t) (Icc (L t) (R t)) e) ∧
      planeRealGreen (H t) e = 0 := by
    obtain ⟨e,hei,hemax,_,hepos,v,hvm,_⟩ := restoringVacancy_height_proposition hα hC hD hx hy
      (ht.2.le.trans (hc.1.2.trans hb)) (hopen t ht)
      (hbg t ht).2.1 (hbg t ht).2.2.1 (hgap t ht)
    have hUpos : (Real.log C : EReal) < U t e := hepos
    have hUmax : IsMaxOn (U t) (Icc (L t) (R t)) e := hemax
    rw [hUrow t ht e,EReal.coe_lt_coe_iff] at hUpos
    refine ⟨e,hei,⟨by linarith,?_⟩,
      (planeVacancy_iff_realGreen_zero (restoringLogHamiltonian_selfAdjoint α C D x y t)
        (hgap t ht e hei)).mp ⟨v,hvm⟩⟩
    intro w hw
    have hh : U t w ≤ U t e := hUmax hw
    rw [hUrow t ht w,hUrow t ht e,EReal.coe_le_coe_iff] at hh
    change row t w ≤ row t e
    exact (add_le_add_iff_right (Real.log C)).mp hh
  let F (t : ℝ) : ℝ := if ht : t ∈ S then (pex t ht).choose else 0
  have hp (t : ℝ) (ht : t ∈ S) : F t ∈ Ioo (L t) (R t) ∧
      (0 < row t (F t) ∧ IsMaxOn (row t) (Icc (L t) (R t)) (F t)) ∧
      planeRealGreen (H t) (F t) = 0 := by
    simpa only [F,dite_eq_left ht] using (pex t ht).choose_spec
  have hm := restoringLogHeight_monotoneOn hα (convex_Ico a c) hL hR
    (fun t ht => ⟨(hp t ht).1,(hp t ht).2.2⟩) hgap
  have hheight (t : ℝ) (ht : t ∈ S) : restoringLogHeightAt α C D x y t (F t) = row t (F t) :=
    restoringLogHeightAt_eq_southeastRow hα hC hD hx (ht.2.le.trans (hc.1.2.trans hb))
      (hgap t ht (F t) (hp t ht).1)
  have hrowMono : MonotoneOn (fun t => row t (F t)) S := by
    intro t ht t' ht' hle
    change row t (F t) ≤ row t' (F t')
    rw [← hheight t ht,← hheight t' ht']
    exact hm ht ht' hle
  have hkeep (t : ℝ) (ht : t ∈ S) : U a (F a) ≤ U t (F t) := by
    rw [hUrow a hs (F a),hUrow t ht (F t),EReal.coe_le_coe_iff]
    have hh : row a (F a) ≤ row t (F t) := hrowMono hs ht ht.1
    linarith only [hh]
  have hstartPos : (Real.log C : EReal) < U a (F a) := by
    rw [hUrow a hs (F a),EReal.coe_lt_coe_iff]
    linarith only [(hp a hs).2.1.1]
  have hcb : c ∈ closure S := by
    rw [show S = Ico a c from rfl,closure_Ico hca.ne]
    exact ⟨hca.le,le_rfl⟩
  have hnb : NeBot (𝓝[S] c) := mem_closure_iff_nhdsWithin_neBot.mp hcb
  have hLt : Tendsto L (𝓝[S] c) (𝓝 (L c)) :=
    hL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hRt : Tendsto R (𝓝[S] c) (𝓝 (R c)) :=
    hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : L c = R c := le_antisymm
    (le_of_tendsto_of_tendsto hLt hRt (eventually_mem_nhdsWithin.mono fun t ht => (hopen t ht).le)) hc.2
  have hFt : Tendsto F (𝓝[S] c) (𝓝 (L c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := R) hLt ?_ ?_ ?_
    · rw [heq]
      exact hRt
    · exact eventually_mem_nhdsWithin.mono (fun t ht => (hp t ht).1.1.le)
    · exact eventually_mem_nhdsWithin.mono (fun t ht => (hp t ht).1.2.le)
  have hid : Tendsto (fun t : ℝ => t) (𝓝[S] c) (𝓝 c) := nhdsWithin_le_nhds
  have hsp : (L c : ℂ) ∈ spectrum ℂ (H c) := by
    by_contra hns
    have ho := (jointPlaneResolvent_open H hH).eventually_mem
      (show (c,L c) ∈ {z : ℝ × ℝ | (z.2 : ℂ) ∉ spectrum ℂ (H z.1)} from hns)
    have he := (hid.prodMk_nhds hLt).eventually ho
    have hf : ∀ᶠ t in 𝓝[S] c, False := by
      filter_upwards [eventually_mem_nhdsWithin,he] with t ht hz
      exact hz (hbg t ht).2.1
    obtain ⟨_,hf⟩ := hf.exists
    exact hf
  have hfloor : U c (L c) = (Real.log C : EReal) :=
    (irrationalPlane_floor hα hC hD hx hy (hexp c (hc.1.2.trans hb)) (L c)).2 hsp
  have hupper : UpperSemicontinuous (fun z : ℝ × ℝ => U z.1 z.2) :=
    upperSemicontinuous_siteLogPotential_path hH (restoringLogHamiltonian_selfAdjoint α C D x y)
  have hless := (upperSemicontinuousAt_iff.mp (hupper.upperSemicontinuousAt (c,L c)))
    (U a (F a)) (by rw [hfloor]; exact hstartPos)
  have he := (hid.prodMk_nhds hFt).eventually hless
  have hf : ∀ᶠ t in 𝓝[S] c, False := by
    filter_upwards [eventually_mem_nhdsWithin,he] with t ht hz
    exact (hkeep t ht).not_gt hz
  obtain ⟨_,hf⟩ := hf.exists
  exact hf

#print axioms restoringGap_persists_log

theorem restoringGap_persists {α C D x y N a b : ℝ} (hα : Irrational α)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < N) (hN₁ : N < 1) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hstart : leftEdge (hamiltonian α (restoringHops C D x y a)) N <
      rightEdge (hamiltonian α (restoringHops C D x y a)) N) :
    leftEdge (hamiltonian α (restoringHops C D x y b)) N <
      rightEdge (hamiltonian α (restoringHops C D x y b)) N := by
  have hbp := ha.trans_le hab
  have hs : Real.log a ≤ Real.log b := Real.strictMonoOn_log.monotoneOn ha hbp hab
  have hz : Real.log b ≤ 0 := Real.log_nonpos hbp.le hb
  have hh := restoringGap_persists_log hα hC hD hx hy hN₀ hN₁ hs hz
    (by simpa [restoringLogHamiltonian,Real.exp_log ha] using hstart)
  simpa [restoringLogHamiltonian,Real.exp_log hbp] using hh

/-- The manuscript's persistence corollary on the entire positive path,
starting the height argument at a sufficiently small strength below the
specified endpoint `b`. -/
theorem restoringGap_open_on_entire_positive_path (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y
      (rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)).re ≠ 0)
    {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    leftEdge (hamiltonian α (restoringHops C D x y b)) ((n : ℝ)+(m : ℝ)*α) <
      rightEdge (hamiltonian α (restoringHops C D x y b)) ((n : ℝ)+(m : ℝ)*α) := by
  obtain ⟨_,_,hweak⟩ := weak_restoring_gap_at_label α hα n m hh C D x y hC hN₀ hN₁ hA
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hweak
  let a := min r b / 2
  have ha : 0 < a := half_pos (lt_min hr hb₀)
  have hab : a ≤ b := by dsimp [a]; linarith [min_le_right r b]
  have har : a ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ha]
    dsimp [a]
    linarith [min_le_left r b]
  exact restoringGap_persists hα hC hD hx hy hN₀ hN₁ ha hab hb₁ (hball a har ha).1

/-- Opening direction of Theorem 1.1, through the exact weak reflection
coefficient followed by persistence of the positive height. -/
theorem gapLaw_opening (α : ℝ) (hα : Irrational α) (t : Hoppings) (label : ℤ × ℤ)
    (hN₀ : 0 < filling α label) (hN₁ : filling α label < 1)
    (hmark : ∀ j < label.2.natAbs, mark t (markAngle α label j) ≠ 0) :
    leftEdge (hamiltonian α t) (filling α label) <
      rightEdge (hamiltonian α t) (filling α label) := by
  let n := label.1
  let m := label.2
  let N := filling α label
  have hm : m ≠ 0 := by
    intro hm
    change 0 < (n : ℝ)+(m : ℝ)*α at hN₀
    change (n : ℝ)+(m : ℝ)*α < 1 at hN₁
    rw [hm,Int.cast_zero,zero_mul,add_zero] at hN₀ hN₁
    have h0 : (0 : ℤ) < n := by exact_mod_cast hN₀
    have h1 : n < (1 : ℤ) := by exact_mod_cast hN₁
    omega
  have hh : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hn : t.east ≠ 0 ∨ t.north ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0 := by
    by_contra! hn
    exact hmark 0 hh (by simp [mark,magnitude,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2])
  let C := restoringC t
  let D := restoringD t
  have hC : 0 < C := restoringC_pos t hn
  obtain ⟨x,y,hx,hy,hS,hT,hμ⟩ := restoring_endpoint t
  have hhx : |x| ≤ C+D := (restoringC_add_D t).symm ▸ hx
  have hhy : |y| ≤ C+D := (restoringC_add_D t).symm ▸ hy
  let w := Real.pi*α
  let R := 1-n
  let h := m.natAbs
  let E₀ := rowFreeEnergy w R h C 0
  have hw : forwardAmplitudeAtEnergy w R h C D x y E₀ ≠ 0 := by
    apply (Reflection.row_forwardWalk_ne_zero_iff α hα R h hh C D x y
      (Complex.ofReal_ne_zero.mpr hC.ne')).mpr
    intro j hj
    rw [Reflection.midpointAngle_eq_markAngle α label j,
      Reflection.restoredMark_eq_original t x y _ hS hT]
    exact hmark j hj
  have hA : (forwardAmplitudeAtEnergy w R h C D x y E₀).re ≠ 0 := by
    have hform := tuned_forwardAmplitude_formula α hα R h hh C D x y hC.ne'
    rw [hform,Complex.ofReal_re]
    rw [hform] at hw
    exact Complex.ofReal_ne_zero.mp hw
  have hend := restoringGap_open_on_entire_positive_path α hα n m hh C D x y hC
    (restoringC_ge_abs t) hhx hhy hN₀ hN₁ hA zero_lt_one le_rfl
  have heq : integratedCount (hamiltonian α t) =
      integratedCount (hamiltonian α (restoringHops C D x y 1)) := by
    funext E
    rw [integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α t),
      integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α _),hμ α]
  simpa only [leftEdge,rightEdge,heq,filling,n,m] using hend

#print axioms gapLaw_opening
end ExtendedHarper
