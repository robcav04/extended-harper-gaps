import ExtendedHarper.CancellationGeometry
import ExtendedHarper.GapEdges
import ExtendedHarper.MirrorSignTransport

/-! Section 6.2: the signed determinant product reverses at a
cancellation and contradicts the transported real response in any open gap. -/

noncomputable section
open Filter Topology Set Finset
namespace ExtendedHarper
set_option maxHeartbeats 1800000

private def reflectionDenominator (α : ℝ) (R : ℤ) (h : ℕ) (C : ℝ) : ℝ :=
  ∏ j ∈ range (h-1),
    (rowFreeEnergy (Real.pi*α) R h C 0-rowFreeEnergy (Real.pi*α) R h C ((j : ℤ)+1))

private theorem reflectionDenominator_ne_zero (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C : ℝ) (hC : C ≠ 0) :
    reflectionDenominator α R h C ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj hz
  have hj' := mem_range.mp hj
  have he := (rowFreeEnergy_eq_at_resonance_iff α hα R h C hC ((j : ℤ)+1)).mp
    (sub_eq_zero.mp hz).symm
  omega

private theorem restoringLeadingAmplitude_formula (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : C ≠ 0) :
    let R := 1-n
    let h := m.natAbs
    let w := Real.pi*α
    restoringLeadingAmplitude α n m C D x y =
      ((y+(-1 : ℝ)^R*x)^(h%2)*∏ j ∈ range (h/2),
        Reflection.restoredMark x y (C*D) (Reflection.midpointAngle w R h j)) /
        reflectionDenominator α R h C := by
  dsimp only [restoringLeadingAmplitude,reflectionDenominator]
  rw [tuned_forwardAmplitude_formula α hα (1-n) m.natAbs hh C D x y hC,Complex.ofReal_re]

theorem restoringLeadingAmplitude_ne_zero_iff (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : C ≠ 0) :
    restoringLeadingAmplitude α n m C D x y ≠ 0 ↔
      ∀ j < m.natAbs, Reflection.restoredMark x y (C*D)
        (Reflection.midpointAngle (Real.pi*α) (1-n) m.natAbs j) ≠ 0 := by
  let E := rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0
  let A := forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y E
  have hr : A = (A.re : ℂ) := by
    unfold A E
    rw [tuned_forwardAmplitude_formula α hα (1-n) m.natAbs hh C D x y hC,Complex.ofReal_re]
  have he := Reflection.row_forwardWalk_ne_zero_iff α hα (1-n) m.natAbs hh C D x y
    (Complex.ofReal_ne_zero.mpr hC)
  change A ≠ 0 ↔ _ at he
  rwa [hr,Complex.ofReal_ne_zero] at he

theorem restoringLeadingAmplitude_scaled (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y r : ℝ) (hC : C ≠ 0) :
    restoringLeadingAmplitude α n m C (r^2*D) (r*x) (r*y) =
      r^m.natAbs*restoringLeadingAmplitude α n m C D x y := by
  rw [restoringLeadingAmplitude_formula α hα n m hh _ _ _ _ hC,
    restoringLeadingAmplitude_formula α hα n m hh _ _ _ _ hC]
  rw [show r*y+(-1 : ℝ)^(1-n)*(r*x) = r*(y+(-1 : ℝ)^(1-n)*x) by ring, mul_pow]
  have he (θ : ℝ) :
      Reflection.restoredMark (r*x) (r*y) (C*(r^2*D)) θ =
        r^2*Reflection.restoredMark x y (C*D) θ := by
    unfold Reflection.restoredMark
    ring
  simp_rw [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,← pow_mul]
  have hrpow : r^m.natAbs = r^(m.natAbs%2)*r^(2*(m.natAbs/2)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hrpow]
  ring

theorem restoringLeadingAmplitude_both_signs (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C x : ℝ) (hC : 0 < C)
    {z : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hz : z ∈ U)
    (hzero : restoringLeadingAmplitude α n m C z.2 x z.1 = 0) :
    (∃ u ∈ U, 0 < restoringLeadingAmplitude α n m C u.2 x u.1) ∧
      (∃ v ∈ U, restoringLeadingAmplitude α n m C v.2 x v.1 < 0) := by
  let h := m.natAbs
  let R := 1-n
  let θ := Reflection.midpointAngle (Real.pi*α) R h
  let t := pairedCos α R h
  let K := fun j => 4*C*(1-t j^2)
  let P := fun j => cancellationParabola C x (t j)
  let A := fun u : ℝ × ℝ => restoringLeadingAmplitude α n m C u.2 x u.1
  let c := (∏ j ∈ range (h/2), K j) / reflectionDenominator α R h C
  let y₀ := -(-1 : ℝ)^R*x
  have hK (j : ℕ) (hj : j < h/2) : 0 < K j :=
    mul_pos (mul_pos (by norm_num) hC) (sub_pos.mpr (pairedCos_sq_lt_one hα R hj))
  have hc : c ≠ 0 := div_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j hj => (hK j (mem_range.mp hj)).ne')
    (reflectionDenominator_ne_zero α hα R h C hC.ne')
  have he (u : ℝ × ℝ) : A u = signedCurveProduct c y₀ (h%2) (h/2) P u := by
    rw [show A u = _ from restoringLeadingAmplitude_formula α hα n m hh C u.2 x u.1 hC.ne']
    change ((u.1+(-1 : ℝ)^R*x)^(h%2)*∏ j ∈ range (h/2),
      Reflection.restoredMark x u.1 (C*u.2) (θ j)) / reflectionDenominator α R h C = _
    have he' : (∏ j ∈ range (h/2), Reflection.restoredMark x u.1 (C*u.2) (θ j)) =
        ∏ j ∈ range (h/2), K j*(P j u.1-u.2) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact pairedMark_eq_parabola C x u.1 u.2 (θ j) (hK j (mem_range.mp hj)).ne'
    rw [he',Finset.prod_mul_distrib]
    unfold signedCurveProduct c y₀
    simp only [neg_mul,sub_neg_eq_add]
    ring
  have hPc (j : ℕ) (_ : j < h/2) : Continuous (P j) := by
    unfold P cancellationParabola
    fun_prop
  have hfin (i : ℕ) (hi : i < h/2) (j : ℕ) (hj : j < h/2) (hij : i ≠ j) :
      {y | P i y = P j y}.Finite :=
    cancellationParabola_intersections_finite C x (t i) (t j) hC.ne'
      (fun hh => hij (pairedCos_sq_inj hα R hi hj hh))
  have hZ : signedCurveProduct c y₀ (h%2) (h/2) P z = 0 := (he z).symm.trans hzero
  simpa only [← he,A] using
    signedCurveProduct_both_signs hc (by omega : h%2 ≤ 1) hPc hfin hU hz hZ

#print axioms restoringLeadingAmplitude_both_signs

/-- The signed amplitude takes both signs arbitrarily near any
cancellation under the closed hopping bounds. First scale into the
strict bounds, then keep the new x fixed and cross a nearby simple
zero of the parabola/line product. -/
theorem restoringLeadingAmplitude_both_signs_closedBounds (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hzero : restoringLeadingAmplitude α n m C D x y = 0)
    {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U) (hz : (x, y, D) ∈ U) :
    let good := fun u : ℝ × (ℝ × ℝ) =>
      |u.2.2| < C ∧ |u.1| < C+u.2.2 ∧ |u.2.1| < C+u.2.2
    let A := fun u : ℝ × (ℝ × ℝ) => restoringLeadingAmplitude α n m C u.2.2 u.1 u.2.1
    (∃ u ∈ U, good u ∧ 0 < A u) ∧ (∃ v ∈ U, good v ∧ A v < 0) := by
  dsimp only
  let curve (r : ℝ) : ℝ × (ℝ × ℝ) := (r*x, r*y, r^2*D)
  have hcont : Continuous curve := by dsimp [curve]; fun_prop
  have h1 : curve 1 ∈ U := by simpa [curve] using hz
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont.continuousAt.eventually (hU.mem_nhds h1))
  let r := 1-min δ 1/2
  have hr : 0 < r := by dsimp [r]; linarith [min_le_right δ 1]
  have hr₁ : r < 1 := by dsimp [r]; linarith [lt_min hδ zero_lt_one]
  have hrb : r ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hr₁)]
    dsimp [r]
    linarith [min_le_left δ 1]
  obtain ⟨hDr,hxr,hyr⟩ := scaled_restoring_interior hC hD hx hy hr hr₁
  have hZ : restoringLeadingAmplitude α n m C (r^2*D) (r*x) (r*y) = 0 := by
    rw [restoringLeadingAmplitude_scaled α hα n m hh C D x y r hC.ne',hzero,mul_zero]
  let embed (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (r*x,p)
  let W := {p : ℝ × ℝ | |p.2| < C ∧ |r*x| < C+p.2 ∧ |p.1| < C+p.2}
  have hW : IsOpen W :=
    (isOpen_lt continuous_snd.abs continuous_const).inter
      ((isOpen_lt continuous_const (continuous_const.add continuous_snd)).inter
        (isOpen_lt continuous_fst.abs (continuous_const.add continuous_snd)))
  have hpath : IsOpen (embed ⁻¹' U) :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hmem : (r*y, r^2*D) ∈ (embed ⁻¹' U) ∩ W :=
    ⟨hball r hrb, ⟨hDr,hxr,hyr⟩⟩
  obtain ⟨⟨u,hu,hpos⟩,⟨v,hv,hneg⟩⟩ :=
    restoringLeadingAmplitude_both_signs α hα n m hh C (r*x) hC
      (hpath.inter hW) hmem hZ
  exact ⟨⟨embed u,hu.1,hu.2,hpos⟩,⟨embed v,hv.1,hv.2,hneg⟩⟩

/-- Proposition 6.2: the two quantile edges actually coincide at cancellation. -/
theorem restoringCancellation_edges_eq (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hzero : restoringLeadingAmplitude α n m C D x y = 0) :
    leftEdge (hamiltonian α (restoringHops C D x y 1)) ((n : ℝ)+(m : ℝ)*α) =
      rightEdge (hamiltonian α (restoringHops C D x y 1)) ((n : ℝ)+(m : ℝ)*α) := by
  apply le_antisymm
  · exact leftEdge_le_rightEdge _ (hamiltonian_selfAdjoint α _) hN₀ hN₁
  apply le_of_not_gt
  intro hopen
  let N := (n : ℝ)+(m : ℝ)*α
  let z : ℝ × (ℝ × ℝ) := (x,y,D)
  let t (u : ℝ × (ℝ × ℝ)) := restoringHops C u.2.2 u.1 u.2.1 1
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
  have ⟨hL,hR⟩ : Continuous L ∧ Continuous R := edges_continuous_along_path α t hH hN₀ hN₁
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
    (hL.continuousAt.eventually_lt continuousAt_const hE.1).and
      (continuousAt_const.eventually_lt hR.continuousAt hE.2)
  let S := {u : ℝ × (ℝ × ℝ) | E ∈ Ioo (L u) (R u) ∧ 0 < G u*G z}
  obtain ⟨U,hUS,hU,hzU⟩ := mem_nhds_iff.mp (show S ∈ 𝓝 z from hgap.and hG)
  obtain ⟨⟨u,hu,hbu,hpos⟩,⟨v,hv,hbv,hneg⟩⟩ :=
    restoringLeadingAmplitude_both_signs_closedBounds α hα n m hh C D x y
      hC hD hx hy hzero hU hzU
  have hsign (p : ℝ × (ℝ × ℝ)) (hp : p ∈ U)
      (hbound : |p.2.2| < C ∧ |p.1| < C+p.2.2 ∧ |p.2.1| < C+p.2.2)
      (hA : restoringLeadingAmplitude α n m C p.2.2 p.1 p.2.1 ≠ 0) :
      restoringLeadingAmplitude α n m C p.2.2 p.1 p.2.1 * G p < 0 := by
    obtain ⟨hpD,hpx,hpy⟩ := hbound
    exact restoringMirrorSign_transport α hα n m hh C p.2.2 p.1 p.2.1 hC hpD.le hpx.le hpy.le
      hN₀ hN₁ hA zero_lt_one le_rfl (hUS hp).1
  have hGu : G u < 0 := neg_of_mul_neg_right (hsign u hu hbu hpos.ne') hpos.le
  have hGv : 0 < G v := pos_of_mul_neg_right (hsign v hv hbv hneg.ne) hneg.le
  have hg := mul_pos (hUS hu).2 (hUS hv).2
  change 0 < (G u*G z)*(G v*G z) at hg
  rw [show (G u*G z)*(G v*G z) = (G u*G v)*(G z)^2 by ring] at hg
  exact (mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos hGu hGv).le (sq_nonneg (G z))).not_gt hg

#print axioms restoringCancellation_edges_eq

/-- Backwards-compatible non-opening formulation of the cancellation result. -/
theorem restoringCancellation_closes (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hzero : restoringLeadingAmplitude α n m C D x y = 0) :
    ¬leftEdge (hamiltonian α (restoringHops C D x y 1)) ((n : ℝ)+(m : ℝ)*α) <
      rightEdge (hamiltonian α (restoringHops C D x y 1)) ((n : ℝ)+(m : ℝ)*α) := by
  rw [restoringCancellation_edges_eq α hα n m hh C D x y hC hD hx hy hN₀ hN₁ hzero]
  exact lt_irrefl _

#print axioms restoringCancellation_closes

/-- At every prescribed filling, an open gap excludes every vanishing
mark. This is the closing direction of Theorem 1.1. -/
theorem gapLaw_closing (α : ℝ) (hα : Irrational α) (t : Hoppings) (label : ℤ × ℤ)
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
  have hA : restoringLeadingAmplitude α n m C D x y = 0 := by
    by_contra ha
    have he := (restoringLeadingAmplitude_ne_zero_iff α hα n m hh C D x y hC.ne').mp ha j hj
    rw [Reflection.midpointAngle_eq_markAngle α label j,
      Reflection.restoredMark_eq_original t x y _ hS hT] at he
    exact he hzero
  have heq : integratedCount (hamiltonian α t) =
      integratedCount (hamiltonian α (restoringHops C D x y 1)) := by
    funext E
    rw [integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α t),
      integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α _),hμ α]
  change leftEdge (hamiltonian α t) N < rightEdge (hamiltonian α t) N at ho
  have hclosed := restoringCancellation_edges_eq α hα n m hh C D x y hC
    (restoringC_ge_abs t) hhx hhy hN₀ hN₁ hA
  have hopen : leftEdge (hamiltonian α (restoringHops C D x y 1)) N <
      rightEdge (hamiltonian α (restoringHops C D x y 1)) N := by
    simpa only [leftEdge,rightEdge,heq] using ho
  exact (ne_of_lt hopen) hclosed

theorem gapLaw_criterion (α : ℝ) (hα : Irrational α) (t : Hoppings) (label : ℤ × ℤ)
    (hN₀ : 0 < filling α label) (hN₁ : filling α label < 1) :
    (leftEdge (hamiltonian α t) (filling α label) <
      rightEdge (hamiltonian α t) (filling α label)) ↔
    (∀ j < label.2.natAbs, mark t (markAngle α label j) ≠ 0) :=
  ⟨gapLaw_closing α hα t label hN₀ hN₁,gapLaw_opening α hα t label hN₀ hN₁⟩

#print axioms gapLaw_criterion
end ExtendedHarper
