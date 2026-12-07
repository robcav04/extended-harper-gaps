import ExtendedHarper.WeakGapCommonWaves
import ExtendedHarper.WeakGapEndpointCutoff
import ExtendedHarper.WeakGapWaveMargin
import ExtendedHarper.ResponseWeakHeight
import ExtendedHarper.RestoringLiteralInterfaces

/-! Proposition A.1: both edges of the weak gap, from the inner exclusion and the two
cut-off spectral trials. -/

noncomputable section
open Set Filter Topology
namespace ExtendedHarper

/-- The inner exclusion and the two cut-off spectral trials bound the
quantile edges from opposite sides. -/
theorem edge_comparison_from_trials (S : Set ℝ) (l r e μ p η : ℝ)
    (hμ : 0 < μ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hη : 0 ≤ η) (hημ : η < μ) (he : e ∈ Ioo l r)
    (hl : l ∈ S) (hr : r ∈ S) (hgap : Disjoint (Ioo l r) S)
    (hexcl : Disjoint (Icc (e-μ*Real.sqrt (1-p^2)) (e+μ*Real.sqrt (1-p^2))) S)
    (hleft : ∃ z ∈ S, |e-μ-z| ≤ η)
    (hright : ∃ z ∈ S, |e+μ-z| ≤ η) :
    |l-(e-μ)| ≤ max η (μ*p^2) ∧ |r-(e+μ)| ≤ max η (μ*p^2) := by
  obtain ⟨v,hv,hdv⟩ := hleft
  obtain ⟨w,hw,hdw⟩ := hright
  have hvL : v ≤ l := by
    by_contra! h
    have hvE : v < e := by linarith [(abs_le.mp hdv).1]
    exact Set.disjoint_left.mp hgap ⟨h,hvE.trans he.2⟩ hv
  have hwR : r ≤ w := by
    by_contra! h
    have hwE : e < w := by linarith [(abs_le.mp hdw).2]
    exact Set.disjoint_left.mp hgap ⟨he.1.trans hwE,h⟩ hw
  let a := Real.sqrt (1-p^2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hla : l < e-μ*a := by
    by_contra! h
    exact Set.disjoint_left.mp hexcl ⟨h,he.1.le.trans
      (le_add_of_nonneg_right (mul_nonneg hμ.le ha))⟩ hl
  have hra : e+μ*a < r := by
    by_contra! h
    exact Set.disjoint_left.mp hexcl ⟨(sub_le_self _ (mul_nonneg hμ.le ha)).trans he.2.le,h⟩ hr
  have hep := mul_le_mul_of_nonneg_left (waveExclusion_innerEdge_error p hp hp₁).2 hμ.le
  have hm1 : η ≤ max η (μ*p^2) := le_max_left _ _
  have hm2 : μ*p^2 ≤ max η (μ*p^2) := le_max_right _ _
  constructor <;> apply abs_le.mpr
  · exact ⟨by linarith [(abs_le.mp hdv).2],by dsimp [a] at hla; nlinarith only [hla,hep,hm2]⟩
  · exact ⟨by dsimp [a] at hra; nlinarith only [hra,hep,hm2],by linarith [(abs_le.mp hdw).1]⟩

theorem weakGap_edges
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    ∃ K ≥ 0, WeakEdgesAt α C D x y n m e K := by
  let A := |leadingAmplitude α n m C D x y|
  let h := m.natAbs
  have hAp : 0 < A := abs_pos.mpr hA
  have hW := common_waves_sharp_of_graph α hα n m hh C D x y hC u v huv hp
    hN₀ hN₁ hA e t he ht heA htA htuned 1 le_rfl
  obtain ⟨L,hL,hexcl⟩ := nearEdge_exact_exclusion α hα C D x y n m
    hC hD hx hh u v huv hp hN₀ hN₁ hA e t he ht heA htA htuned
  obtain ⟨K,hK,hout⟩ := actual_endpoint_spectra α C D x y hα n m hh hC
    u v huv hp hA e t hW
  obtain ⟨_,_,hcentre⟩ := openingAtTunedCentre α hα n m hh C D x y hC hD hx
    u v huv hp hN₀ hN₁ hA e t he ht heA htA htuned
  let G := max K (A*L^2)
  have hG : 0 ≤ G := hK.trans (le_max_left _ _)
  have hLs : ∀ᶠ s in 𝓝[>] (0 : ℝ), L*s ≤ 1 := by
    have hc : Continuous (fun s : ℝ => L*s) := by fun_prop
    have ht : Tendsto (fun s : ℝ => L*s) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (ht.eventually (eventually_le_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  have hKs : ∀ᶠ s in 𝓝[>] (0 : ℝ), K*s^2 < A := by
    have hc : Continuous (fun s : ℝ => K*s^2) := by fun_prop
    have ht : Tendsto (fun s : ℝ => K*s^2) (𝓝 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (ht.eventually (eventually_lt_nhds hAp)).filter_mono nhdsWithin_le_nhds
  refine ⟨G,hG,?_⟩
  unfold WeakEdgesAt
  filter_upwards [hexcl,hout,hcentre,hLs,hKs,
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)] with s hsx hso hsc hp₁ hsmall hs
  let μ := A*s^h
  let H := hamiltonian α (restoringHops C D x y s)
  let N := (n : ℝ)+(m : ℝ)*α
  let l := leftEdge H N
  let r := rightEdge H N
  let p := L*s
  let b := Real.sqrt (1-p^2)
  let η := K*s^(h+2)
  have hμ : 0 < μ := mul_pos hAp (pow_pos hs h)
  have hp₀ : 0 ≤ p := mul_nonneg hL.le hs.le
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb1 : b ≤ 1 := calc
    b ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg p])
    _ = 1 := Real.sqrt_one
  have hbsq : b^2 = 1-p^2 := Real.sq_sqrt (by nlinarith)
  have hη : 0 ≤ η := mul_nonneg hK (pow_nonneg hs.le _)
  have hημ : η < μ := by
    dsimp [η,μ]
    rw [pow_add]
    nlinarith only [mul_lt_mul_of_pos_right hsmall (pow_pos hs h)]
  have hlr : l < r := hsc.1.1.trans hsc.1.2
  have hg : BoundedGap H l r := edges_boundedGap α _ _ hN₀ hN₁ hlr
  have hgdis : Disjoint (Ioo l r) (realSpectrum H) := Set.disjoint_left.mpr fun z hz hs =>
    hg.2.2.2 z hz.1 hz.2 hs
  have hi : Disjoint (Icc (e s-μ*b) (e s+μ*b)) (realSpectrum H) := by
    apply Set.disjoint_left.mpr
    intro U hU hspec
    let X := (U-e s)/μ
    have hrep : e s+μ*X = U := by dsimp [X]; field_simp; ring
    have hXb : |X| ≤ b := by
      apply abs_le.mpr
      constructor
      · apply (le_div_iff₀ hμ).mpr
        linarith [hU.1]
      · apply (div_le_iff₀ hμ).mpr
        linarith [hU.2]
    have hXsq : X^2 ≤ b^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg X) hXb 2
    have hcut : p ≤ Real.sqrt (1-X^2) :=
      (Real.le_sqrt hp₀ (by linarith [hbsq,sq_nonneg p])).mpr (by linarith [hbsq])
    have hns := hsx X (hXb.trans hb1) hcut 0
    rw [diagonalJacobi_spectrum_eq_plane α hα] at hns
    change (e s+μ*X) ∉ realSpectrum H at hns
    exact hns (hrep ▸ hspec)
  have hleft : ∃ z ∈ realSpectrum H, |e s-μ-z| ≤ η := by
    simpa only [mul_neg, mul_one, sub_eq_add_neg] using hso (-1) (by norm_num)
  have hright : ∃ z ∈ realSpectrum H, |e s+μ-z| ≤ η := by
    simpa only [mul_one] using hso 1 (by norm_num)
  obtain ⟨hlest,hrest⟩ := edge_comparison_from_trials (realSpectrum H) l r (e s)
    μ p η hμ hp₀ hp₁ hη hημ hsc.1 hg.2.1 hg.2.2.1 hgdis hi hleft hright
  have hmajor : max η (μ*p^2) ≤ G*s^(h+2) := by
    apply max_le
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hs.le _)
    · rw [show μ*p^2 = (A*L^2)*s^(h+2) by dsimp [μ,p]; rw [pow_add]; ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hs.le _)
  have hl := hlest.trans hmajor
  have hr := hrest.trans hmajor
  refine ⟨hsc.2.1,hg,hsc.1,hg.connectedComponentIn_eq_Ioo hsc.1,hl,hr,?_⟩
  change |(r-l)-2*A*s^h| ≤ _
  rw [show (r-l)-2*A*s^h = (r-(e s+μ))-(l-(e s-μ)) by dsimp [μ]; ring]
  rw [sub_eq_add_neg (r-(e s+μ))]
  have hneg : |-(l-(e s-μ))| ≤ G*s^(h+2) := by simpa only [abs_neg] using hl
  have htot := (abs_add_le _ _).trans (add_le_add hr hneg)
  linarith only [htot]

end ExtendedHarper
