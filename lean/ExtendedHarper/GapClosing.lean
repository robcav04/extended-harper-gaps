import ExtendedHarper.MovingFermiCount
import ExtendedHarper.LeadingCoefficient
import ExtendedHarper.MirrorSignTransport

/-! Proposition 6.2 (closing of the gap) from the full-strength sign identity (6.1),
using neighbourhoods in which `C` varies and the crossing geometry of §6.2. -/

noncomputable section
open Filter Topology Set
namespace ExtendedHarper

/-- The full-strength sign identity (6.1): at `s = 1` on a restoring path with `A ≠ 0`,
`A · Re G_{J₀}(E) < 0` at every energy `E` of the gap at filling `N`. Proved in
`restoringMirrorSign`. -/
def RestoringSignTransport : Prop :=
  ∀ (α : ℝ), Irrational α → ∀ (n m : ℤ), 0 < m.natAbs →
    ∀ (C D x y : ℝ), 0 < C → |D| ≤ C → |x| ≤ C+D → |y| ≤ C+D →
      let N := (n : ℝ)+(m : ℝ)*α
      let t := restoringHops C D x y 1
      let H := hamiltonian α t
      let A := leadingAmplitude α n m C D x y
      0 < N → N < 1 → A ≠ 0 → ∀ E : ℝ,
        E ∈ Ioo (leftEdge H N) (rightEdge H N) →
          A * (restoringMidpointGreen α t E).re < 0

/-- Keep a fixed interior energy while the parameters vary in all four
coordinates. A nearby pair of opposite amplitudes contradicts the sign
of the same nonzero central response. -/
theorem cancellation_edges_eq (htransport : RestoringSignTransport) (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hzero : leadingAmplitude α n m C D x y = 0) :
    leftEdge (hamiltonian α (restoringHops C D x y 1)) ((n : ℝ)+(m : ℝ)*α) =
      rightEdge (hamiltonian α (restoringHops C D x y 1)) ((n : ℝ)+(m : ℝ)*α) := by
  apply le_antisymm
  · exact leftEdge_le_rightEdge _ (hamiltonian_selfAdjoint α _) hN₀ hN₁
  apply le_of_not_gt
  intro hopen
  let N := (n : ℝ)+(m : ℝ)*α
  let z : ℝ × ((ℝ × ℝ) × ℝ) := (C,((x,D),y))
  let t (u : ℝ × ((ℝ × ℝ) × ℝ)) := restoringHops u.1 u.2.1.2 u.2.1.1 u.2.2 1
  let H := fun u => hamiltonian α (t u)
  let L := fun u => leftEdge (H u) N
  let R := fun u => rightEdge (H u) N
  let E := (L z+R z)/2
  let G := fun u => (restoringMidpointGreen α (t u) E).re
  have hJ : Continuous (fun u => diagonalJacobiOperator α (t u) 0) :=
    diagonalJacobiOperator_continuous_hoppings α t 0 (by dsimp [t,restoringHops]; fun_prop)
      (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
      (by dsimp [t,restoringHops]; fun_prop)
  have hH : Continuous H := hamiltonian_continuous_of_hoppings α t
    (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
    (by dsimp [t,restoringHops]; fun_prop) (by dsimp [t,restoringHops]; fun_prop)
  change L z < R z at hopen
  have hE : E ∈ Ioo (L z) (R z) := ⟨by dsimp [E]; linarith,by dsimp [E]; linarith⟩
  have hrow : (E : ℂ) ∉ spectrum ℂ (diagonalJacobiOperator α (t z) 0) := by
    rw [diagonalJacobi_spectrum_eq_plane α hα]
    exact (edges_boundedGap α (t z) N hN₀ hN₁ hopen).2.2.2 _ hE.1 hE.2
  have hGc : ContinuousAt G z :=
    Complex.continuous_re.continuousAt.comp
      (restoringMidpointGreen_continuousAt α hJ.continuousAt continuousAt_const hrow)
  have hGn : G z ≠ 0 := restoringMidpointGreen_re_ne_zero α (t z) hrow
  have hG : ∀ᶠ u in 𝓝 z, 0 < G u*G z :=
    continuousAt_const.eventually_lt (hGc.mul continuousAt_const) (mul_self_pos.mpr hGn)
  have hgap : ∀ᶠ u in 𝓝 z, E ∈ Ioo (L u) (R u) :=
    eventually_fixedEnergy_inside_same_edges α (t := t) hH.continuousAt hN₀ hN₁ hE
  let S := {u : ℝ × ((ℝ × ℝ) × ℝ) | E ∈ Ioo (L u) (R u) ∧ 0 < G u*G z}
  obtain ⟨U,hUS,hU,hzU⟩ := mem_nhds_iff.mp (show S ∈ 𝓝 z from hgap.and hG)
  obtain ⟨⟨u,hu,hbu,hpos⟩,⟨v,hv,hbv,hneg⟩⟩ :=
    cancellation_both_signs_closedBounds α hα n m hh C D x y
      hC hD hx hy hzero hU hzU
  have hsign (p : ℝ × ((ℝ × ℝ) × ℝ)) (hp : p ∈ U)
      (hbound : 0 < p.1 ∧ |p.2.1.2| < p.1 ∧
        |p.2.1.1| < p.1+p.2.1.2 ∧ |p.2.2| < p.1+p.2.1.2)
      (hA : leadingAmplitude α n m p.1 p.2.1.2 p.2.1.1 p.2.2 ≠ 0) :
      leadingAmplitude α n m p.1 p.2.1.2 p.2.1.1 p.2.2 * G p < 0 := by
    obtain ⟨hpC,hpD,hpx,hpy⟩ := hbound
    exact htransport α hα n m hh p.1 p.2.1.2 p.2.1.1 p.2.2 hpC hpD.le hpx.le hpy.le
      hN₀ hN₁ hA E (hUS hp).1
  have hGu : G u < 0 := neg_of_mul_neg_right (hsign u hu hbu hpos.ne') hpos.le
  have hGv : 0 < G v := pos_of_mul_neg_right (hsign v hv hbv hneg.ne) hneg.le
  have hg := mul_pos (hUS hu).2 (hUS hv).2
  change 0 < (G u*G z)*(G v*G z) at hg
  rw [show (G u*G z)*(G v*G z) = (G u*G v)*(G z)^2 by ring] at hg
  exact (mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos hGu hGv).le (sq_nonneg (G z))).not_gt hg

/-- The closing direction of Theorem 1.1 at a prescribed filling, from the sign identity
(6.1). -/
theorem gapLaw_closing (htransport : RestoringSignTransport) (α : ℝ) (hα : Irrational α) (t : Hoppings) (label : ℤ × ℤ)
    (hN₀ : 0 < filling α label) (hN₁ : filling α label < 1)
    (ho : leftEdge (hamiltonian α t) (filling α label) <
      rightEdge (hamiltonian α t) (filling α label)) :
    ∀ j < label.2.natAbs, mark t (markAngle α label j) ≠ 0 := by
  intro j hj hzero
  let n := label.1
  let m := label.2
  let N := filling α label
  have hh : 0 < m.natAbs := Nat.zero_le j |>.trans_lt hj
  have hn : t.east ≠ 0 ∨ t.north ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0 := by
    by_contra! hn
    have hH : hamiltonian α t = 0 := by
      ext f p
      rw [hamiltonian_apply]
      simp [hn.1,hn.2.1,hn.2.2.1,hn.2.2.2]
    let l := leftEdge (hamiltonian α t) N
    let r := rightEdge (hamiltonian α t) N
    have hg := edges_boundedGap α t N hN₀ hN₁ ho
    have hz (u : ℝ) (hu : u ∈ realSpectrum (hamiltonian α t)) : u = 0 := by
      change (u : ℂ) ∈ spectrum ℂ (hamiltonian α t) at hu
      have h := spectrum.norm_le_norm_mul_of_mem hu
      simp only [hH,norm_zero,zero_mul,Complex.norm_real,Real.norm_eq_abs] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    exact (ne_of_lt ho) ((hz l hg.2.1).trans (hz r hg.2.2.1).symm)
  let C := restoringC t
  let D := restoringD t
  have hC : 0 < C := restoringC_pos t hn
  obtain ⟨x,y,hx,hy,hS,hT,hμ⟩ := restoring_endpoint t
  have hhx : |x| ≤ C+D := (restoringC_add_D t).symm ▸ hx
  have hhy : |y| ≤ C+D := (restoringC_add_D t).symm ▸ hy
  have hA : leadingAmplitude α n m C D x y = 0 := by
    by_contra ha
    have he := (leadingAmplitude_ne_zero_iff α hα n m C D x y hC.ne').mp ha j hj
    rw [Reflection.midpointAngle_eq_markAngle α label j,
      Reflection.restoredMark_eq_original t x y _ hS hT] at he
    exact he hzero
  have heq : integratedCount (hamiltonian α t) =
      integratedCount (hamiltonian α (restoringHops C D x y 1)) := by
    funext E
    rw [integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α t),
      integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α _),hμ α]
  change leftEdge (hamiltonian α t) N < rightEdge (hamiltonian α t) N at ho
  have hclosed := cancellation_edges_eq htransport α hα n m hh C D x y hC
    (restoringC_ge_abs t) hhx hhy hN₀ hN₁ hA
  have hopen : leftEdge (hamiltonian α (restoringHops C D x y 1)) N <
      rightEdge (hamiltonian α (restoringHops C D x y 1)) N := by
    simpa only [leftEdge,rightEdge,heq] using ho
  exact (ne_of_lt hopen) hclosed

end ExtendedHarper
