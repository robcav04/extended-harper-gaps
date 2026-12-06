import ExtendedHarper.Covariance

/-! Counts and edges in §2.1. Work with the actual closed CDF; no atomless
hypothesis is needed for either infimum formula. -/

noncomputable section

open Set MeasureTheory

namespace ExtendedHarper

theorem integratedCount_mono (H : PlaneOperator) (hs : IsSelfAdjoint H) :
    Monotone (integratedCount H) := by
  intro x y h
  rw [integratedCount_eq_siteCDF H hs, integratedCount_eq_siteCDF H hs]
  exact measureReal_mono (Iic_subset_Iic.mpr h)

theorem integratedCount_sub_eq (H : PlaneOperator) (hs : IsSelfAdjoint H)
    {a b : ℝ} (hab : a ≤ b) :
    integratedCount H b - integratedCount H a = (siteEnergyMeasure H hs).real (Ioc a b) := by
  rw [integratedCount_eq_siteCDF H hs, integratedCount_eq_siteCDF H hs]
  have hsd : Iic b \ Iic a = Ioc a b := by
    ext x
    simp [and_comm]
  rw [← hsd]
  exact (measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic).symm

theorem integratedCount_lt_of_spectral_between (α : ℝ) (t : Hoppings) {a b E : ℝ}
    (ha : a < E) (hb : E < b) (hE : E ∈ realSpectrum (hamiltonian α t)) :
    integratedCount (hamiltonian α t) a < integratedCount (hamiltonian α t) b := by
  let H := hamiltonian α t
  let hh := hamiltonian_selfAdjoint α t
  let μ := siteEnergyMeasure H hh
  have hpos : 0 < μ (Ioo a b) := siteEnergyMeasure_Ioo_pos α t E a b ha hb hE
  have hp : 0 < μ (Ioc a b) := hpos.trans_le (measure_mono Ioo_subset_Ioc_self)
  have hr : 0 < μ.real (Ioc a b) :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top μ _)
  apply sub_pos.mp
  rw [integratedCount_sub_eq H hh (ha.trans hb).le]
  exact hr

local instance edgeRealNormedAlgebra : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator

theorem integratedCount_eq_of_no_spectrum (H : PlaneOperator) (hs : IsSelfAdjoint H)
    {a b : ℝ} (hab : a ≤ b) (hg : ∀ e ∈ Ioc a b, e ∉ realSpectrum H) :
    integratedCount H b = integratedCount H a := by
  apply sub_eq_zero.mp
  rw [integratedCount_sub_eq H hs hab]
  rw [measureReal_def]
  have hz : siteEnergyMeasure H hs (Ioc a b) = 0 := by
    rw [siteEnergyMeasure, Measure.map_apply continuous_subtype_val.measurable measurableSet_Ioc]
    have hpre : Subtype.val ⁻¹' Ioc a b = (∅ : Set (spectrum ℝ H)) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact hg e he (by rw [realSpectrum_eq_real_algebraSpectrum H hs]; exact e.property)
    rw [hpre, measure_empty]
  simp [hz]


/-- Every bounded spectral gap has a unique interior count and its two
endpoints are exactly the manuscript's quantile infima. -/
theorem boundedGap_eq_edges (α : ℝ) (t : Hoppings) {l r E : ℝ}
    (hg : BoundedGap (hamiltonian α t) l r) (hlE : l < E) (hEr : E < r) :
    let H := hamiltonian α t
    let N := integratedCount H E
    0 < N ∧ N < 1 ∧ l = leftEdge H N ∧ r = rightEdge H N := by
  dsimp only
  let H := hamiltonian α t
  let F := integratedCount H
  have hH : IsSelfAdjoint H := hamiltonian_selfAdjoint α t
  have hF : Monotone F := integratedCount_mono H hH
  have hmono (x : ℝ) (hx : l ≤ x) (hxr : x < r) : F x = F l :=
    integratedCount_eq_of_no_spectrum H hH hx (fun e he => hg.2.2.2 e he.1 (he.2.trans_lt hxr))
  have hplateau := hmono E hlE.le hEr
  have hbefore (x : ℝ) (hx : x < l) : F x < F E :=
    integratedCount_lt_of_spectral_between α t hx hlE hg.2.1
  have hafter (x : ℝ) (hx : r < x) : F E < F x :=
    integratedCount_lt_of_spectral_between α t hEr hx hg.2.2.1
  have hnonneg (x : ℝ) : 0 ≤ F x := by
    change 0 ≤ integratedCount H x
    rw [integratedCount_eq_siteCDF H hH]
    exact measureReal_nonneg
  have hleone (x : ℝ) : F x ≤ 1 := by
    change integratedCount H x ≤ 1
    rw [integratedCount_eq_siteCDF H hH]
    exact measureReal_le_one
  have hlow : l ∈ lowerBounds {x | F E ≤ F x} := by
    intro x hx
    exact le_of_not_gt (fun hxl => (not_le_of_gt (hbefore x hxl)) hx)
  have hrlo : r ∈ lowerBounds {x | F E < F x} := by
    intro x hx
    change F E < F x at hx
    by_contra! hxr
    by_cases hxl : l ≤ x
    · exact lt_irrefl (F l) (by simpa only [hmono x hxl hxr, hplateau] using hx)
    · exact not_lt_of_ge (hF ((lt_of_not_ge hxl).trans hlE).le) hx
  refine ⟨(hnonneg (l-1)).trans_lt (hbefore _ (by linarith)), (hafter (r+1) (by linarith)).trans_le
    (hleone (r+1)), ?_, ?_⟩
  · change l = sInf {x | F E ≤ F x}
    have hlmem : l ∈ {x | F E ≤ F x} := hplateau.le
    exact le_antisymm (le_csInf ⟨l, hlmem⟩ hlow) (csInf_le ⟨l, hlow⟩ hlmem)
  · change r = sInf {x | F E < F x}
    apply le_antisymm
    · exact le_csInf ⟨r+1, hafter _ (by linarith)⟩ hrlo
    · apply le_of_forall_gt_imp_ge_of_dense
      intro x hx
      exact csInf_le ⟨r, hrlo⟩ (hafter x hx)

/-- Irrationality makes the manuscript's integer label unique. -/
theorem filling_injective (α : ℝ) (hα : Irrational α) :
    Function.Injective (filling α) := by
  rintro ⟨n,m⟩ ⟨n',m'⟩ he
  change (n : ℝ) + (m : ℝ)*α = (n' : ℝ) + (m' : ℝ)*α at he
  by_cases hm : m = m'
  · subst m'
    have hn : (n : ℝ) = (n' : ℝ) := by linarith only [he]
    exact Prod.ext (by exact_mod_cast hn) rfl
  · exfalso
    have hmd : m - m' ≠ 0 := sub_ne_zero.mpr hm
    apply (irrational_iff_ne_rational α).mp hα (n'-n) (m-m') hmd
    push_cast
    have hf : (m : ℝ) - (m' : ℝ) ≠ 0 := by exact_mod_cast hmd
    apply (eq_div_iff hf).2
    linarith only [he]

#print axioms boundedGap_eq_edges
#print axioms filling_injective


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


private theorem quantileSets_nonempty_bddBelow (A : PlaneOperator) (hs : IsSelfAdjoint A)
    {N : ℝ} (hN₀ : 0 < N) (hN₁ : N < 1) :
    ({x | N ≤ integratedCount A x} : Set ℝ).Nonempty ∧
    BddBelow {x | N ≤ integratedCount A x} ∧
    ({x | N < integratedCount A x} : Set ℝ).Nonempty ∧
    BddBelow {x | N < integratedCount A x} := by
  let B := ‖A‖ * ‖(1 : PlaneOperator)‖ + 1
  obtain ⟨hlo, hhi⟩ := integratedCount_norm_tails A hs
  have hb : integratedCount A B = 1 := hhi B le_rfl
  have hl : ∀ x, N ≤ integratedCount A x → -B ≤ x := by
    intro x hx
    by_contra! he
    rw [hlo x he.le] at hx
    exact (not_le_of_gt hN₀) hx
  exact ⟨⟨B, show N ≤ integratedCount A B by rw [hb]; exact hN₁.le⟩, ⟨-B, hl⟩,
    ⟨B, show N < integratedCount A B by rwa [hb]⟩, ⟨-B, fun x hx => hl x (show N < integratedCount A x from hx).le⟩⟩

/-- The weak and strict CDF quantiles are ordered at every interior filling,
even if the CDF has a jump or the gap is closed. -/
theorem leftEdge_le_rightEdge (H : PlaneOperator) (hs : IsSelfAdjoint H)
    {N : ℝ} (hN₀ : 0 < N) (hN₁ : N < 1) :
    leftEdge H N ≤ rightEdge H N := by
  obtain ⟨_, hleft, hright, _⟩ := quantileSets_nonempty_bddBelow H hs hN₀ hN₁
  exact le_csInf hright (fun E hE =>
    csInf_le hleft (show N ≤ integratedCount H E from (show N < integratedCount H E from hE).le))

/-- One-sided CDF inequalities at the two quantiles. The strict and weak
inequalities reflect the two different superlevel sets; no inference is
made at either quantile itself. -/
private theorem quantile_count_bounds (H : PlaneOperator) (hs : IsSelfAdjoint H)
    {N : ℝ} (hN₀ : 0 < N) (hN₁ : N < 1) :
    (∀ E < leftEdge H N, integratedCount H E < N) ∧
    (∀ E > leftEdge H N, N ≤ integratedCount H E) ∧
    (∀ E < rightEdge H N, integratedCount H E ≤ N) ∧
    (∀ E > rightEdge H N, N < integratedCount H E) := by
  obtain ⟨hl, hlb, hr, hrb⟩ := quantileSets_nonempty_bddBelow H hs hN₀ hN₁
  have hmono := integratedCount_mono H hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E hE
    by_contra! h
    exact hE.not_ge (csInf_le hlb h)
  · intro E hE
    obtain ⟨e, he, heE⟩ := exists_lt_of_csInf_lt hl hE
    exact (show N ≤ integratedCount H e from he).trans (hmono heE.le)
  · intro E hE
    by_contra! h
    exact hE.not_ge (csInf_le hrb h)
  · intro E hE
    obtain ⟨e, he, heE⟩ := exists_lt_of_csInf_lt hr hE
    exact (show N < integratedCount H e from he).trans_le (hmono heE.le)

/-- The actual CDF on the open interval between the two quantile edges.
The same fact is used to recover a label's count in manuscript §6.3. -/
theorem integratedCount_eq_inside_edges (H : PlaneOperator) (hs : IsSelfAdjoint H)
    {N E : ℝ} (hN₀ : 0 < N) (hN₁ : N < 1)
    (hl : leftEdge H N < E) (hr : E < rightEdge H N) :
    integratedCount H E = N := by
  obtain ⟨_, hlow, hupp, _⟩ := quantile_count_bounds H hs hN₀ hN₁
  exact le_antisymm (hupp E hr) (hlow E hl)

private theorem quantileInf_le_add_of_shift {S T : Set ℝ} {δ : ℝ}
    (hS : S.Nonempty) (hT : BddBelow T)
    (h : ∀ x ∈ S, x + δ ∈ T) : sInf T ≤ sInf S + δ := by
  have hl : sInf T - δ ≤ sInf S := le_csInf hS fun x hx =>
    sub_le_iff_le_add.mpr (csInf_le hT (h x hx))
  linarith

/-- The last step of the finite-square argument in §2.1. The closed-CDF
sandwich shifts both defining superlevel sets, even at atoms and even
when the two nominal edges coincide. -/
theorem edges_shift_bound_of_count_comparison {H K : PlaneOperator}
    (hsH : IsSelfAdjoint H) (hsK : IsSelfAdjoint K)
    {N δ : ℝ} (hN₀ : 0 < N) (hN₁ : N < 1)
    (hHK : ∀ x, integratedCount H x ≤ integratedCount K (x + δ))
    (hKH : ∀ x, integratedCount K x ≤ integratedCount H (x + δ)) :
    |leftEdge H N - leftEdge K N| ≤ δ ∧
    |rightEdge H N - rightEdge K N| ≤ δ := by
  obtain ⟨hHl, hHlb, hHr, hHrb⟩ := quantileSets_nonempty_bddBelow H hsH hN₀ hN₁
  obtain ⟨hKl, hKlb, hKr, hKrb⟩ := quantileSets_nonempty_bddBelow K hsK hN₀ hN₁
  have hl₁ : leftEdge K N ≤ leftEdge H N + δ :=
    quantileInf_le_add_of_shift hHl hKlb fun x hx =>
      (show N ≤ integratedCount H x from hx).trans (hHK x)
  have hl₂ : leftEdge H N ≤ leftEdge K N + δ :=
    quantileInf_le_add_of_shift hKl hHlb fun x hx =>
      (show N ≤ integratedCount K x from hx).trans (hKH x)
  have hr₁ : rightEdge K N ≤ rightEdge H N + δ :=
    quantileInf_le_add_of_shift hHr hKrb fun x hx =>
      (show N < integratedCount H x from hx).trans_le (hHK x)
  have hr₂ : rightEdge H N ≤ rightEdge K N + δ :=
    quantileInf_le_add_of_shift hKr hHrb fun x hx =>
      (show N < integratedCount K x from hx).trans_le (hKH x)
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

#print axioms edges_shift_bound_of_count_comparison

/-- The CDF is constant in a small open interval about a resolvent energy. -/
theorem integratedCount_locally_constant (H : PlaneOperator) (hs : IsSelfAdjoint H)
    (E : ℝ) (hE : E ∉ realSpectrum H) :
    ∃ ε > 0, ∀ x y, E-ε < x → x ≤ y → y < E+ε →
      integratedCount H y = integratedCount H x := by
  rw [realSpectrum_eq_real_algebraSpectrum H hs] at hE
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (spectrum.isClosed H).isOpen_compl E hE
  refine ⟨ε, hε, fun x y hx hxy hy => integratedCount_eq_of_no_spectrum H hs hxy ?_⟩
  intro e he
  rw [realSpectrum_eq_real_algebraSpectrum H hs]
  apply hb
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [he.1], by linarith [he.2]⟩

/-- The converse in §2.1: two distinct nominal edges bound a true gap. -/
theorem edges_boundedGap (α : ℝ) (t : Hoppings) (N : ℝ) (hN₀ : 0 < N) (hN₁ : N < 1)
    (hgap : leftEdge (hamiltonian α t) N < rightEdge (hamiltonian α t) N) :
    BoundedGap (hamiltonian α t) (leftEdge (hamiltonian α t) N)
      (rightEdge (hamiltonian α t) N) := by
  let H := hamiltonian α t
  let F := integratedCount H
  let L := leftEdge H N
  let R := rightEdge H N
  have hLR : L < R := hgap
  have hH : IsSelfAdjoint H := hamiltonian_selfAdjoint α t
  obtain ⟨hl₀, _, _, hr₁⟩ := quantile_count_bounds H hH hN₀ hN₁
  have hp (x : ℝ) (hlx : L < x) (hxr : x < R) : F x = N :=
    integratedCount_eq_inside_edges H hH hN₀ hN₁ hlx hxr
  refine ⟨hLR, ?_, ?_, ?_⟩
  · by_contra hn
    obtain ⟨ε, hε, hh⟩ := integratedCount_locally_constant H hH L hn
    obtain ⟨x,hx₁,hx₂⟩ := exists_between (show L-ε < L by linarith)
    obtain ⟨y,hy₁,hy₂⟩ := exists_between (show L < min (L+ε) R by
      exact lt_min (by linarith) hLR)
    have hy₂' := lt_min_iff.mp hy₂
    have heq := hh x y hx₁ (hx₂.trans hy₁).le hy₂'.1
    change F y = F x at heq
    rw [hp y hy₁ hy₂'.2] at heq
    exact (hl₀ x hx₂).ne heq.symm
  · by_contra hn
    obtain ⟨ε, hε, hh⟩ := integratedCount_locally_constant H hH R hn
    obtain ⟨x,hx₁,hx₂⟩ := exists_between (show max (R-ε) L < R by
      exact max_lt (by linarith) hLR)
    obtain ⟨y,hy₁,hy₂⟩ := exists_between (show R < R+ε by linarith)
    have hx₁' := max_lt_iff.mp hx₁
    have heq := hh x y hx₁'.1 (hx₂.trans hy₁).le hy₂
    change F y = F x at heq
    rw [hp x hx₁'.2 hx₂] at heq
    exact (hr₁ y hy₁).ne heq.symm
  · intro e hel her hs
    obtain ⟨x,hLx,hxe⟩ := exists_between hel
    obtain ⟨y,hey,hyR⟩ := exists_between her
    have ht := integratedCount_lt_of_spectral_between α t hxe hey hs
    change F x < F y at ht
    rw [hp x hLx (hxe.trans her), hp y (hel.trans hey) hyR] at ht
    exact (lt_irrefl N) ht

#print axioms edges_boundedGap

end ExtendedHarper
