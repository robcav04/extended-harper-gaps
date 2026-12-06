import ExtendedHarper.GapPersistence
import ExtendedHarper.StandingWaveMidpointAsymptotic

/-! In §6.1 the nonzero real response of the reflected row keeps its
weak-hopping sign along the same filling gap. -/

noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace ExtendedHarper
set_option maxHeartbeats 1400000

theorem diagonalJacobiOperator_continuous_hoppings {X : Type*} [TopologicalSpace X]
    (α : ℝ) (t : X → Hoppings) (φ : AddCircle PhasePeriod)
    (ha : Continuous (fun x => (t x).east)) (hb : Continuous (fun x => (t x).north))
    (hc : Continuous (fun x => (t x).southeast)) (hd : Continuous (fun x => (t x).northeast)) :
    Continuous (fun x => diagonalJacobiOperator α (t x) φ) := by
  simp_rw [diagonalRow_eq_phasedPairs,phasedLongitudinalPair]
  exact ((((Complex.continuous_ofReal.comp ha).smul continuous_const).add
    ((Complex.continuous_ofReal.comp hb).smul continuous_const)).add
    ((Complex.continuous_ofReal.comp hc).smul continuous_const)).add
    ((Complex.continuous_ofReal.comp hd).smul continuous_const)

theorem restoringMidpointGreen_continuousAt {X : Type*} [TopologicalSpace X]
    (α : ℝ) {t : X → Hoppings} {E : X → ℝ} {z : X}
    (ht : ContinuousAt (fun x => diagonalJacobiOperator α (t x) 0) z)
    (hE : ContinuousAt E z) (hg : (E z : ℂ) ∉ spectrum ℂ (diagonalJacobiOperator α (t z) 0)) :
    ContinuousAt (fun x => restoringMidpointGreen α (t x) (E x)) z := by
  let A : X → RowOperator := fun x => algebraMap ℂ RowOperator (E x : ℂ) - diagonalJacobiOperator α (t x) 0
  have ha : ContinuousAt A z :=
    ((continuous_algebraMap ℂ RowOperator).continuousAt.comp
      (Complex.continuous_ofReal.continuousAt.comp hE)).sub ht
  have hi : ContinuousAt Ring.inverse (A z) :=
    (contDiffAt_ringInverse ℂ (n := 1) (spectrum.notMem_iff.mp hg).unit).continuousAt
  have hr := (ContinuousLinearMap.apply ℂ Row rowOrigin).continuous.continuousAt.comp (hi.comp ha)
  exact continuousAt_const.inner hr

theorem restoringMidpointGreen_re_ne_zero (α : ℝ) (t : Hoppings) {e : ℝ}
    (hg : (e : ℂ) ∉ spectrum ℂ (diagonalJacobiOperator α t 0)) :
    (restoringMidpointGreen α t e).re ≠ 0 := by
  let J := diagonalJacobiOperator α t 0
  let R := resolvent J (e : ℂ)
  have hs : IsSelfAdjoint R := by
    apply IsSelfAdjoint.ringInverse
    rw [Algebra.algebraMap_eq_smul_one]
    exact ((show IsSelfAdjoint (e : ℂ) by simp [isSelfAdjoint_iff]).smul
      (IsSelfAdjoint.one RowOperator)).sub (diagonalJacobiOperator_selfAdjoint α t 0)
  have ha := ContinuousLinearMap.isSelfAdjoint_iff'.mp hs
  have he := ContinuousLinearMap.adjoint_inner_right R rowOrigin rowOrigin
  rw [ha] at he
  have hc : (starRingEnd ℂ) (inner ℂ rowOrigin (R rowOrigin)) =
      inner ℂ rowOrigin (R rowOrigin) := by rw [inner_conj_symm,he]
  have him := congrArg Complex.im hc
  change -(restoringMidpointGreen α t e).im = (restoringMidpointGreen α t e).im at him
  intro hr
  have hz : restoringMidpointGreen α t e = 0 := Complex.ext (by simpa using hr) (by simp; linarith)
  exact diagonalJacobi_origin_resolvent_ne_zero α t (e : ℂ) hg hz

private theorem negative_on_preconnected_of_nonzero {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S)
    (hn : ∀ t ∈ S, f t ≠ 0) {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hneg : f a < 0) :
    f b < 0 := by
  by_contra! hh
  obtain ⟨z,hz,he⟩ := hS.intermediate_value ha hb hf (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨hneg.le,hh⟩)
  exact hn z hz he

#print axioms restoringMidpointGreen_re_ne_zero

def restoringLeadingAmplitude (α : ℝ) (n m : ℤ) (C D x y : ℝ) : ℝ :=
  (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y
    (rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)).re

private theorem weakMirrorSign (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : restoringLeadingAmplitude α n m C D x y ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), 0 < s → ∃ e : ℝ,
      let t := restoringHops C D x y s
      let H := hamiltonian α t
      let N := (n : ℝ)+(m : ℝ)*α
      e ∈ Ioo (leftEdge H N) (rightEdge H N) ∧
        restoringLeadingAmplitude α n m C D x y * (restoringMidpointGreen α t e).re < 0 := by
  let A := restoringLeadingAmplitude α n m C D x y
  let v := carrierVelocity C (labelledPositiveMomentum α n m)
  let k := standingWaveSeparation A 0 / v
  have hv := carrierVelocity_pos C _ hC
    (labelledPositiveMomentum_mem α n m hN₀ hN₁).1
    (labelledPositiveMomentum_mem α n m hN₀ hN₁).2
  have hkpos : 0 < A*k := by
    by_cases h : 0 < A
    · exact mul_pos h (by simpa [k,standingWaveSeparation,h] using (div_pos (show (0 : ℝ) < 1 by norm_num) hv))
    · have h' : A < 0 := lt_of_le_of_ne (le_of_not_gt h) hA
      have hv' : (-1 : ℝ) / v < 0 := div_neg_of_neg_of_pos (by norm_num) hv
      exact mul_pos_of_neg_of_neg h' (by simpa [k,standingWaveSeparation,h] using hv')
  have hk : k ≠ 0 := fun hz => hkpos.ne' (by rw [hz,mul_zero])
  obtain ⟨Ef,Eg,B,P,_,_,hweak⟩ :=
    weak_restoring_width_and_midpoint_sign α hα n m hh C D x y hC hN₀ hN₁ hA
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, P*s < |k| :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simp [abs_pos.mpr hk])
  filter_upwards [hweak,hsmall] with s hs hw hs₀
  obtain ⟨l,r,hl,hr,hle,her,hgap,hN,_,hb⟩ := hs hs₀
  let t := restoringHops C D x y s
  let H := hamiltonian α t
  let e := (Ef s+Eg s)/2
  have hcast (u : ℝ) : u ∈ spectrum ℝ H ↔ (u : ℂ) ∈ spectrum ℂ H :=
    (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := PlaneOperator) (a := H) (r := u)).symm
  have hbg : BoundedGap H l r :=
    ⟨hle.trans her,(hcast l).mp hl,(hcast r).mp hr,
      fun z hzl hzr hz => hgap z ⟨hzl,hzr⟩ ((hcast z).mpr hz)⟩
  have hedge := boundedGap_eq_edges α t hbg hle her
  dsimp [t] at hedge
  rw [hN] at hedge
  have hg : |(restoringMidpointGreen α t e).re+k| < |k| := by
    apply lt_of_le_of_lt _ hw
    have he := (Complex.abs_re_le_norm (restoringMidpointGreen α t e+(k : ℂ))).trans hb
    simpa [Complex.add_re] using he
  refine ⟨e,⟨hedge.2.2.1 ▸ hle,hedge.2.2.2 ▸ her⟩,?_⟩
  have hh := abs_lt.mp hg
  by_cases h : 0 < A
  · have hkp : 0 < k := pos_of_mul_pos_right hkpos h.le
    rw [abs_of_pos hkp] at hh
    exact mul_neg_of_pos_of_neg h (by linarith only [hh.2])
  · have ha : A < 0 := lt_of_le_of_ne (le_of_not_gt h) hA
    have hkn : k < 0 := neg_of_mul_pos_right hkpos ha.le
    rw [abs_of_neg hkn] at hh
    exact mul_neg_of_neg_of_pos ha (by linarith only [hh.1])

private theorem mirrorSign_same_gap (α : ℝ) (hα : Irrational α) (t : Hoppings) {l r e E A : ℝ}
    (hA : A ≠ 0) (he : e ∈ Ioo l r) (hE : E ∈ Ioo l r)
    (hgap : ∀ z ∈ Ioo l r, (z : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    (hsign : A * (restoringMidpointGreen α t e).re < 0) :
    A * (restoringMidpointGreen α t E).re < 0 := by
  have hr (z : ℝ) (hz : z ∈ Ioo l r) :
      (z : ℂ) ∉ spectrum ℂ (diagonalJacobiOperator α t 0) := by
    rw [diagonalJacobi_spectrum_eq_plane α hα]
    exact hgap z hz
  have hc : ContinuousOn (fun z => A * (restoringMidpointGreen α t z).re) (Ioo l r) :=
    fun z hz => (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (restoringMidpointGreen_continuousAt α continuousAt_const continuousAt_id (hr z hz)))).continuousWithinAt
  exact negative_on_preconnected_of_nonzero isPreconnected_Ioo hc
    (fun z hz => mul_ne_zero hA (restoringMidpointGreen_re_ne_zero α t (hr z hz))) he hE hsign

/-- The sign from the weak spatial force persists at every energy of the
gap at any later restoring strength. -/
theorem restoringMirrorSign_transport (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : restoringLeadingAmplitude α n m C D x y ≠ 0)
    {b E : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hE : let H := hamiltonian α (restoringHops C D x y b)
      let N := (n : ℝ)+(m : ℝ)*α
      E ∈ Ioo (leftEdge H N) (rightEdge H N)) :
    restoringLeadingAmplitude α n m C D x y *
      (restoringMidpointGreen α (restoringHops C D x y b) E).re < 0 := by
  let A := restoringLeadingAmplitude α n m C D x y
  let N := (n : ℝ)+(m : ℝ)*α
  let t := restoringHops C D x y
  let H := fun s => hamiltonian α (t s)
  let L := fun s => leftEdge (H s) N
  let R := fun s => rightEdge (H s) N
  let mid := fun s => (L s+R s)/2
  obtain ⟨δ,hδ,hweak⟩ := Metric.eventually_nhds_iff_ball.mp
    (weakMirrorSign α hα n m hh C D x y hC hN₀ hN₁ hA)
  let a := min δ b/2
  have ha : 0 < a := half_pos (lt_min hδ hb)
  have hab : a ≤ b := by dsimp [a]; linarith [min_le_right δ b]
  have had : a ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha]
    dsimp [a]
    linarith [min_le_left δ b]
  obtain ⟨e,he,hsign⟩ := hweak a had ha
  have hopen (s : ℝ) (hs : s ∈ Icc a b) : L s < R s :=
    restoringGap_persists hα hC hD hx hy hN₀ hN₁ ha hs.1 (hs.2.trans hb₁) (he.1.trans he.2)
  have hGap (s : ℝ) (hs : s ∈ Icc a b) :
      ∀ z ∈ Ioo (L s) (R s), (z : ℂ) ∉ spectrum ℂ (H s) :=
    fun z hz => (edges_boundedGap α (t s) N hN₀ hN₁ (hopen s hs)).2.2.2 z hz.1 hz.2
  have hmid (s : ℝ) (hs : s ∈ Icc a b) : mid s ∈ Ioo (L s) (R s) := by
    have hh := hopen s hs
    exact ⟨by dsimp [mid]; linarith,by dsimp [mid]; linarith⟩
  have hlop (s : ℝ) (hs : s ∈ Icc a b) :
      (mid s : ℂ) ∉ spectrum ℂ (diagonalJacobiOperator α (t s) 0) := by
    rw [diagonalJacobi_spectrum_eq_plane α hα]
    exact hGap s hs _ (hmid s hs)
  have hH : Continuous H := hamiltonian_continuous_of_hoppings α t
    (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
    (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
  obtain ⟨hL,hR⟩ := edges_continuous_along_path α t hH hN₀ hN₁
  have hm : Continuous mid := (hL.add hR).div_const 2
  have ht : Continuous (fun s => diagonalJacobiOperator α (t s) 0) :=
    diagonalJacobiOperator_continuous_hoppings α t 0
      (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
      (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
  let G := fun s => A * (restoringMidpointGreen α (t s) (mid s)).re
  have hc : ContinuousOn G (Icc a b) :=
    fun s hs => (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (restoringMidpointGreen_continuousAt α ht.continuousAt hm.continuousAt (hlop s hs)))).continuousWithinAt
  have hn (s : ℝ) (hs : s ∈ Icc a b) : G s ≠ 0 :=
    mul_ne_zero hA (restoringMidpointGreen_re_ne_zero α _ (hlop s hs))
  have hga : G a < 0 := mirrorSign_same_gap α hα (t a) hA he (hmid a ⟨le_rfl,hab⟩)
    (hGap a ⟨le_rfl,hab⟩) hsign
  have hgb : G b < 0 :=
    negative_on_preconnected_of_nonzero isPreconnected_Icc hc hn ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hga
  exact mirrorSign_same_gap α hα (t b) hA (hmid b ⟨hab,le_rfl⟩) hE (hGap b ⟨hab,le_rfl⟩) hgb

#print axioms restoringMirrorSign_transport
end ExtendedHarper
