import ExtendedHarper.Persistence
import ExtendedHarper.GapTestAssembly

/-! The gap test from Theorem 4.1 and Proposition 3.3. The central sign of the weak gap
is carried along the gap at fixed filling (Lemma 6.1, (6.1)); with Corollary 5.2,
Proposition 6.2 and the exhaustion of §6.3 this proves Theorem 1.1. The two hypotheses
`FloorInputs` (Theorem 4.1 on every restoring path) and `WeakSignInputs` (the central
sign of Proposition 3.3) are proved in `restoringFloor_all` and `weakSignInputs`. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology Set

/-- Theorem 4.1 on every restoring path with `C > 0`. Proved in `restoringFloor_all`. -/
def FloorInputs : Prop :=
  ∀ (α : ℝ), Irrational α → ∀ (C D x y : ℝ),
    0 < C → |D| ≤ C → |x| ≤ C+D → |y| ≤ C+D → RestoringFloor α C D x y

/-- The central sign of Proposition 3.3: for small `s > 0`, the gap at filling `N`
contains an energy at which `A · Re G_{J₀}` is negative. Proved in `weakSignInputs`. -/
def WeakSignInputs : Prop :=
  ∀ (α : ℝ), Irrational α → ∀ (n m : ℤ), 0 < m.natAbs →
    ∀ (C D x y : ℝ), 0 < C → |D| ≤ C → |x| ≤ C+D → |y| ≤ C+D →
      let N := (n : ℝ)+(m : ℝ)*α
      let A := leadingAmplitude α n m C D x y
      0 < N → N < 1 → A ≠ 0 →
      ∀ᶠ s : ℝ in 𝓝 0, 0 < s →
        let t := restoringHops C D x y s
        let H := hamiltonian α t
        ∃ e : ℝ, e ∈ Ioo (leftEdge H N) (rightEdge H N) ∧
          A * (restoringMidpointGreen α t e).re < 0

private theorem negative_on_preconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S)
    (hn : ∀ t ∈ S, f t ≠ 0) {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hneg : f a < 0) :
    f b < 0 := by
  by_contra! hh
  obtain ⟨z,hz,he⟩ := hS.intermediate_value ha hb hf (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨hneg.le,hh⟩)
  exact hn z hz he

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
  exact negative_on_preconnected isPreconnected_Ioo hc
    (fun z hz => mul_ne_zero hA (restoringMidpointGreen_re_ne_zero α t (hr z hz))) he hE hsign

theorem mirrorSign_transport (hfloor : FloorInputs) (hweakSeed : WeakSignInputs)
    (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    {b E : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hE : let H := hamiltonian α (restoringHops C D x y b)
      let N := (n : ℝ)+(m : ℝ)*α
      E ∈ Ioo (leftEdge H N) (rightEdge H N)) :
    leadingAmplitude α n m C D x y *
      (restoringMidpointGreen α (restoringHops C D x y b) E).re < 0 := by
  let A := leadingAmplitude α n m C D x y
  let N := (n : ℝ)+(m : ℝ)*α
  let t := restoringHops C D x y
  let H := fun s => hamiltonian α (t s)
  let L := fun s => leftEdge (H s) N
  let R := fun s => rightEdge (H s) N
  obtain ⟨δ,hδ,hweak⟩ := Metric.eventually_nhds_iff_ball.mp
    (hweakSeed α hα n m hh C D x y hC hD hx hy hN₀ hN₁ hA)
  let a := min δ b/2
  have ha : 0 < a := half_pos (lt_min hδ hb)
  have hab : a ≤ b := by dsimp [a]; linarith [min_le_right δ b]
  have had : a ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha]
    dsimp [a]
    linarith [min_le_left δ b]
  obtain ⟨e,he,hsign⟩ := hweak a had ha
  have hopen (s : ℝ) (hs : s ∈ Icc a b) : L s < R s :=
    gap_persists (hfloor α hα C D x y hC hD hx hy) hN₀ hN₁ ha hs.1
      (hs.2.trans hb₁) (he.1.trans he.2)
  have hGap (s : ℝ) (hs : s ∈ Icc a b) :
      ∀ z ∈ Ioo (L s) (R s), (z : ℂ) ∉ spectrum ℂ (H s) :=
    fun z hz => (edges_boundedGap α (t s) N hN₀ hN₁ (hopen s hs)).2.2.2 z hz.1 hz.2
  have hH : Continuous H := hamiltonian_continuous_of_hoppings α t
    (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
    (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
  have ht : Continuous (fun s => diagonalJacobiOperator α (t s) 0) :=
    diagonalJacobiOperator_continuous_hoppings α t 0
      (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
      (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
  let S := Icc a b
  -- The sign is independent of the chosen interior energy, and each can
  -- be held fixed on a neighbourhood with the same occupied count.
  let P : S → Prop := fun z =>
    ∃ E ∈ Ioo (L z) (R z), A * (restoringMidpointGreen α (t z) E).re < 0
  have hlocal : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq P).2
    intro z
    obtain ⟨E,heL,heR⟩ := exists_between (hopen z z.property)
    have he : E ∈ Ioo (L z) (R z) := ⟨heL,heR⟩
    have hfix : ∀ᶠ s in 𝓝 (z : ℝ), E ∈ Ioo (L s) (R s) :=
      eventually_fixedEnergy_inside_same_edges α (t := t) hH.continuousAt hN₀ hN₁ he
    have hrow : (E : ℂ) ∉ spectrum ℂ (diagonalJacobiOperator α (t z) 0) := by
      rw [diagonalJacobi_spectrum_eq_plane α hα]
      exact hGap z z.property E he
    let g : ℝ → ℝ := fun s => A * (restoringMidpointGreen α (t s) E).re
    have hg : ContinuousAt g (z : ℝ) :=
      continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
        (restoringMidpointGreen_continuousAt α ht.continuousAt continuousAt_const hrow))
    have hgn : g z ≠ 0 :=
      mul_ne_zero hA (restoringMidpointGreen_re_ne_zero α _ hrow)
    have hsign' : ∀ᶠ s in 𝓝 (z : ℝ), 0 < g s * g z :=
      continuousAt_const.eventually_lt (hg.mul continuousAt_const) (mul_self_pos.mpr hgn)
    have hz : ContinuousAt (Subtype.val : S → ℝ) z := continuous_subtype_val.continuousAt
    filter_upwards [hz.eventually hfix,hz.eventually hsign'] with w hw hgw
    apply propext
    constructor
    · rintro ⟨e',he',hne⟩
      have hn : g w < 0 :=
        mirrorSign_same_gap α hα (t w) hA he' hw (hGap w w.property) hne
      refine ⟨E,he,?_⟩
      by_contra! hge
      exact (mul_nonpos_of_nonpos_of_nonneg hn.le hge).not_gt hgw
    · rintro ⟨e',he',hne⟩
      have hn : g z < 0 :=
        mirrorSign_same_gap α hα (t z) hA he' he (hGap z z.property) hne
      refine ⟨E,hw,?_⟩
      by_contra! hge
      exact (mul_nonpos_of_nonneg_of_nonpos hge hn.le).not_gt hgw
  let za : S := ⟨a,⟨le_rfl,hab⟩⟩
  let zb : S := ⟨b,⟨hab,le_rfl⟩⟩
  let _ : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Icc
  have hp : P za := ⟨e,he,hsign⟩
  have hpb : P zb := hlocal.apply_eq_of_preconnectedSpace za zb ▸ hp
  obtain ⟨e',he',hsign'⟩ := hpb
  exact mirrorSign_same_gap α hα (t b) hA he' hE (hGap b ⟨hab,le_rfl⟩) hsign'

theorem restoringSign_of_inputs (hfloor : FloorInputs) (hseed : WeakSignInputs) :
    RestoringSignTransport := by
  intro α hα n m hh C D x y hC hD hx hy
  dsimp only
  intro hN₀ hN₁ hA E hE
  exact mirrorSign_transport hfloor hseed α hα n m hh C D x y hC hD hx hy
    hN₀ hN₁ hA zero_lt_one le_rfl hE

theorem openingFromInputs (hfloor : FloorInputs) (hweak : WeakSignInputs)
    (α : ℝ) (hα : Irrational α) (t : Hoppings) (label : ℤ × ℤ)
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

  have hD : |D| ≤ C := restoringC_ge_abs t
  have hA : leadingAmplitude α n m C D x y ≠ 0 := by
    apply (leadingAmplitude_ne_zero_iff α hα n m C D x y hC.ne').mpr
    intro j hj
    rw [Reflection.midpointAngle_eq_markAngle α label j,
      Reflection.restoredMark_eq_original t x y _ hS hT]
    exact hmark j hj
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hweak α hα n m hh C D x y hC hD hhx hhy hN₀ hN₁ hA)
  let a := min δ 1 / 2
  have ha : 0 < a := half_pos (lt_min hδ zero_lt_one)
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [min_le_right δ (1:ℝ)]
  have had : a ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha]
    dsimp [a]
    linarith [min_le_left δ (1:ℝ)]
  obtain ⟨_,hei,_⟩ := hsmall a had ha
  have hend := gap_persists (hfloor α hα C D x y hC hD hhx hhy)
    hN₀ hN₁ ha ha1 le_rfl (hei.1.trans hei.2)
  have heq : integratedCount (hamiltonian α t) =
      integratedCount (hamiltonian α (restoringHops C D x y 1)) := by
    funext E
    rw [integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α t),
      integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α _),hμ α]
  simpa only [leftEdge,rightEdge,heq,filling,n,m] using hend

/-- Theorem 1.1 (printed form) from Theorem 4.1 on every restoring path and the central
sign of Proposition 3.3. -/
theorem gapLaw_of_floor_and_seed (hfloor : FloorInputs) (hseed : WeakSignInputs) :
    GapTest :=
  gapLaw_of_opening_and_sign (openingFromInputs hfloor hseed)
    (restoringSign_of_inputs hfloor hseed)

end ExtendedHarper
