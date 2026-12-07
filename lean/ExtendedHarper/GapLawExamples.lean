import ExtendedHarper.MainTheorem
import ExtendedHarper.OriginalLatticeFloor

/-! The axial and complementary-label examples in the introduction. -/

noncomputable section
open Filter Set Topology ProbabilityTheory MeasureTheory
namespace ExtendedHarper
set_option maxHeartbeats 1050000

local instance : Nontrivial PlaneOperator := ⟨⟨0,1,by
  intro he
  have hu := congrArg (fun A : PlaneOperator => A (lp.single 2 (0 : Site) 1) 0) he
  simp only [zero_apply,one_apply_eq_self,lp.coeFn_zero,Pi.zero_apply,lp.single_apply_self] at hu
  exact zero_ne_one hu⟩⟩

/-- At the zero operator the IDS jumps from zero to one. Both quantiles
must still be zero at every interior filling. -/
theorem zero_operator_quantile_edges {N : ℝ} (hN₀ : 0 < N) (hN₁ : N < 1) :
    leftEdge (0 : PlaneOperator) N = 0 ∧ rightEdge (0 : PlaneOperator) N = 0 := by
  have hs : IsSelfAdjoint (0 : PlaneOperator) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    exact map_zero _
  have count (E : ℝ) :
      integratedCount (0 : PlaneOperator) E = if 0 ≤ E then 1 else 0 := by
    rw [integratedCount_eq_siteCDF _ hs, measureReal_def,
      originalFloor_zero_siteEnergyMeasure hs, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h : 0 ≤ E <;> simp [h]
  have hleft : {E : ℝ | N ≤ integratedCount (0 : PlaneOperator) E} = Ici 0 := by
    ext E
    rw [mem_ofPred_eq, mem_Ici, count]
    by_cases h : 0 ≤ E <;> simp [h, hN₁.le, hN₀.not_ge]
  have hright : {E : ℝ | N < integratedCount (0 : PlaneOperator) E} = Ici 0 := by
    ext E
    rw [mem_ofPred_eq, mem_Ici, count]
    by_cases h : 0 ≤ E <;> simp [h, hN₁, hN₀.le.not_gt]
  simp only [leftEdge, rightEdge, hleft, hright, csInf_Ici, and_self]

/-- At the eastward marking axis the printed mark is the squared
transverse bond, with its real and imaginary parts separated. -/
theorem gapTestPolynomial_east_transverse (t : Hoppings) (θ : ℝ) :
    let σ := markSign t.east
    let B := ((σ*t.north : ℝ) : ℂ) + (t.southeast : ℂ)*Complex.exp (((-θ : ℝ) : ℂ)*Complex.I) +
      (t.northeast : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)
    gapTestPolynomial t .east θ = ‖B‖^2 ∧
      gapTestPolynomial t .east θ =
        (σ*t.north+(t.southeast+t.northeast)*Real.cos θ)^2 +
          (t.southeast-t.northeast)^2*(Real.sin θ)^2 := by
  intro σ B
  have hσ : σ^2 = 1 := by
    change markSign t.east ^ 2 = 1
    by_cases h : t.east < 0 <;> simp [markSign,h]
  have hB : ‖B‖^2 =
      (σ*t.north)^2+(t.southeast+t.northeast)^2 +
        2*(σ*t.north)*(t.southeast+t.northeast)*Real.cos θ -
          4*t.southeast*t.northeast*(Real.sin θ)^2 :=
    squaredBond_formula (σ*t.north) t.southeast t.northeast θ
  have hmark : gapTestPolynomial t .east θ = ‖B‖^2 := by
    change ‖(t.north : ℂ) + ((σ*(t.southeast+t.northeast) : ℝ) : ℂ)*Reflection.phase θ‖^2 -
      4*t.southeast*t.northeast*(Real.sin θ)^2 = ‖B‖^2
    rw [gapTestPolynomial_norm_sq,hB]
    simp only [mul_pow,hσ,one_mul]
    ring
  refine ⟨hmark,?_⟩
  rw [hmark,hB]
  linear_combination -(t.southeast+t.northeast)^2 * Real.sin_sq_add_cos_sq θ

/-- The opposite midpoint angles give exactly the same test; the first
ceiling-half of the list suffices even when there is a middle angle. -/
theorem gapTestPolynomial_firstHalf_iff (α : ℝ) (n m : ℤ) (t : Hoppings) (axis : MarkAxis)
    (hmax : |(markEntries t axis).1| = magnitude t) :
    let h := m.natAbs
    let θ := Reflection.midpointAngle (Real.pi*α) (1-n) h
    (∀ j < h, gapTestPolynomial t axis (θ j) ≠ 0) ↔
      ∀ j < (h+1)/2, gapTestPolynomial t axis (θ j) ≠ 0 := by
  intro h θ
  have hpair (j : ℕ) (hj : j < h) :
      gapTestPolynomial t axis (θ (h-1-j)) = gapTestPolynomial t axis (θ j) := by
    have hn : h-1-j+j+1 = h := by omega
    have hr : ((h-1-j : ℕ) : ℝ)+j+1 = h := by exact_mod_cast hn
    have hθ : θ (h-1-j) = -θ j + ((1-n : ℤ) : ℝ)*(2*Real.pi) := by
      unfold θ Reflection.midpointAngle
      linear_combination 2*(Real.pi*α)*hr
    rw [gapTestPolynomial_eq_mark t axis _ hmax,gapTestPolynomial_eq_mark t axis _ hmax,hθ]
    unfold mark
    rw [Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi,Real.cos_neg,Real.sin_neg]
    ring
  constructor
  · intro hmark j hj
    exact hmark j (by omega)
  · intro hmark j hj
    by_cases hlo : j < (h+1)/2
    · exact hmark j hlo
    · have hh : h-1-j < (h+1)/2 := by omega
      exact hpair j hj ▸ hmark (h-1-j) hh

theorem axial_mark_eq_square_min (a b θ : ℝ) :
    mark ⟨a,b,0,0⟩ θ = (min |a| |b|)^2 := by
  unfold mark magnitude
  simp only [add_zero, abs_zero, max_eq_left (abs_nonneg b), mul_zero, zero_mul,
    zero_div, sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h,min_eq_left h,sq_abs,sq_abs]
    ring
  · rw [max_eq_left h,min_eq_right h,sq_abs,sq_abs]
    ring

private theorem label_count_pos (α : ℝ) (label : ℤ × ℤ)
    (h0 : 0 < filling α label) (h1 : filling α label < 1) : 0 < label.2.natAbs := by
  rcases label with ⟨n,m⟩
  by_contra! h
  have hm : m = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hn0 : (0 : ℝ) < n := by simpa [filling,hm] using h0
  have hn1 : (n : ℝ) < 1 := by simpa [filling,hm] using h1
  have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
  have hn1' : n < (1 : ℤ) := by exact_mod_cast hn1
  omega

theorem axial_gap_open_iff_both_hoppings (α : ℝ) (hα : Irrational α)
    (a b : ℝ) (label : ℤ × ℤ) (h0 : 0 < filling α label) (h1 : filling α label < 1) :
    leftEdge (hamiltonian α ⟨a,b,0,0⟩) (filling α label) <
      rightEdge (hamiltonian α ⟨a,b,0,0⟩) (filling α label) ↔ a ≠ 0 ∧ b ≠ 0 := by
  rw [(extendedHarper_theorem_1_1 α hα ⟨a,b,0,0⟩).1 label h0 h1]
  simp_rw [axial_mark_eq_square_min]
  have hm (ha : a ≠ 0) (hb : b ≠ 0) : 0 < min |a| |b| :=
    lt_min (abs_pos.mpr ha) (abs_pos.mpr hb)
  constructor
  · intro h
    have hz := h 0 (label_count_pos α label h0 h1)
    constructor
    · intro ha
      apply hz
      simp [ha]
    · intro hb
      apply hz
      simp [hb]
  · rintro ⟨ha,hb⟩ _ _
    exact pow_ne_zero 2 (hm ha hb).ne'

theorem axial_no_boundedGap_if_missing_hop (α : ℝ) (hα : Irrational α)
    (a b : ℝ) (hz : a=0 ∨ b=0) (l r : ℝ) :
    ¬ BoundedGap (hamiltonian α ⟨a,b,0,0⟩) l r := by
  intro hg
  have h := (extendedHarper_theorem_1_1 α hα ⟨a,b,0,0⟩).2 l r hg
  obtain ⟨label,hl,_⟩ := h
  have hopen : leftEdge (hamiltonian α ⟨a,b,0,0⟩) (filling α label) <
      rightEdge (hamiltonian α ⟨a,b,0,0⟩) (filling α label) := by
    rw [← hl.2.2.1,← hl.2.2.2]
    exact hg.1
  obtain ⟨ha,hb⟩ := (axial_gap_open_iff_both_hoppings α hα a b label hl.1 hl.2.1).1 hopen
  exact hz.elim ha hb

/-- With one of the axial hops absent, the real spectrum is one closed interval. -/
theorem axial_single_band_if_missing_hop (α : ℝ) (hα : Irrational α)
    (a b : ℝ) (hz : a=0 ∨ b=0) :
    ∃ l r : ℝ, realSpectrum (hamiltonian α ⟨a,b,0,0⟩) = Icc l r := by
  let H := hamiltonian α ⟨a,b,0,0⟩
  let S := realSpectrum H
  have hH := hamiltonian_selfAdjoint α ⟨a,b,0,0⟩
  have heq : S = spectrum ℝ H := realSpectrum_eq_real_algebraSpectrum H hH
  have hc : IsCompact S := heq ▸ ContinuousFunctionalCalculus.isCompact_spectrum H
  have hne : S.Nonempty := heq ▸ ContinuousFunctionalCalculus.spectrum_nonempty H hH
  obtain ⟨l,hl,hlmin⟩ := hc.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨r,hr,hrmax⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  refine ⟨l,r,Set.Subset.antisymm (fun x hx => ⟨hlmin hx,hrmax hx⟩) ?_⟩
  intro E hE
  by_contra hn
  have hL : (S ∩ Iic E).Nonempty := ⟨l,hl,hE.1⟩
  have hR : (S ∩ Ici E).Nonempty := ⟨r,hr,hE.2⟩
  obtain ⟨u,hu,humax⟩ := (hc.inter_right isClosed_Iic).exists_isMaxOn hL continuous_id.continuousOn
  obtain ⟨v,hv,hvmin⟩ := (hc.inter_right isClosed_Ici).exists_isMinOn hR continuous_id.continuousOn
  have hua : u < E := lt_of_le_of_ne hu.2 fun h => hn (h ▸ hu.1)
  have hvb : E < v := lt_of_le_of_ne hv.2 fun h => hn (h.symm ▸ hv.1)
  apply axial_no_boundedGap_if_missing_hop α hα a b hz u v
  refine ⟨hua.trans hvb,hu.1,hv.1,?_⟩
  intro x hx1 hx2 hx
  rcases le_total x E with hxE | hEx
  · exact hx1.not_ge (humax ⟨hx,hxE⟩)
  · exact hx2.not_ge (hvmin ⟨hx,hEx⟩)

theorem diagonal_example_mark (θ : ℝ) : mark ⟨3,-1,1,0⟩ θ = 2-2*Real.cos θ := by
  unfold mark magnitude
  norm_num [max_def]
  ring

/-- In the printed asymmetric example the label alpha opens while its
complement closes, for every irrational alpha strictly between 0 and 1. -/
theorem diagonal_example_complementary_gap (α : ℝ) (hα : Irrational α) (h0 : 0 < α)
    (h1 : α < 1) :
    let H := hamiltonian α ⟨3,-1,1,0⟩
    leftEdge H α < rightEdge H α ∧ leftEdge H (1-α) = rightEdge H (1-α) := by
  let t : Hoppings := ⟨3,-1,1,0⟩
  have hA : filling α (0,1) = α := by simp [filling]
  have hB : filling α (1,-1) = 1-α := by simp [filling,sub_eq_add_neg]
  have hA0 : 0 < filling α (0,1) := by rw [hA]; exact h0
  have hA1 : filling α (0,1) < 1 := by rw [hA]; exact h1
  have haOpen : leftEdge (hamiltonian α t) (filling α (0,1)) <
      rightEdge (hamiltonian α t) (filling α (0,1)) := by
    apply ((extendedHarper_theorem_1_1 α hα t).1 (0,1) hA0 hA1).2
    intro j hj
    have hzero : j = 0 := by simpa using hj
    subst j
    have hθ : markAngle α (0,1) 0 = Real.pi := by norm_num [markAngle]
    rw [hθ,show mark t Real.pi = 4 from by
      change mark ⟨3,-1,1,0⟩ Real.pi = _
      rw [diagonal_example_mark,Real.cos_pi]
      norm_num]
    norm_num
  have hB0 : 0 < filling α (1,-1) := by rw [hB]; linarith
  have hB1 : filling α (1,-1) < 1 := by rw [hB]; linarith
  have hbClosed : leftEdge (hamiltonian α t) (filling α (1,-1)) =
      rightEdge (hamiltonian α t) (filling α (1,-1)) := by
    apply le_antisymm (leftEdge_le_rightEdge (hamiltonian α t) (hamiltonian_selfAdjoint α t) hB0 hB1)
    apply le_of_not_gt
    intro hg
    have hz := ((extendedHarper_theorem_1_1 α hα t).1 (1,-1) hB0 hB1).1 hg 0 (by decide)
    apply hz
    have hθ : markAngle α (1,-1) 0 = 0 := by norm_num [markAngle]
    rw [hθ]
    change mark ⟨3,-1,1,0⟩ 0 = _
    rw [diagonal_example_mark,Real.cos_zero]
    norm_num
  exact ⟨by simpa only [hA] using haOpen,by simpa only [hB] using hbClosed⟩

end ExtendedHarper
