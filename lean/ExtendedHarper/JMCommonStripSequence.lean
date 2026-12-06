import ExtendedHarper.AnalyticJointLyapunovContinuity
import ExtendedHarper.AnalyticStripFamilyTopology

/-! JM's joint continuity in the fixed-strip uniform metric and its
common-strip sequential formulation. The perturbing frequencies are
arbitrary reals, not only irrationals. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1400000

/-- The real-axis exponent on the packed analytic fixed-strip space. -/
def jmCommonStripExponent {l r : ℝ} (p : ℝ × AnalyticStripSampling l r) : ℝ :=
  analyticShiftLyapunov (l := l) (r := r) p.2.eval (PhasePeriod*p.1) 0 (fun t _ => p.2.periodic_global t)

theorem jmCommonStripExponent_continuousAt {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    (x : ℝ) (A : AnalyticStripSampling l r) (hx : Irrational x)
    (hdet : ∃ z ∈ analyticDetStrip l r, (A.eval z).det ≠ 0) :
    ContinuousAt (jmCommonStripExponent (l := l) (r := r)) (x,A) :=
  jm_theorem_2_19_fixedStrip hl hr (fun p : ℝ × AnalyticStripSampling l r => p.2.eval)
    Prod.fst (continuousOn_analyticStripSampling_uncurry l r) continuous_fst hx
    (fun p => p.2.analytic) (fun p t _ => p.2.periodic_global t) hdet

/-- All data may be specified on one common strip after discarding
finitely many terms. Convergence in the matrix coordinate is ordinary
uniform convergence there. An open stage can always be shrunk first
when a sequence is originally specified on an open strip. -/
theorem jmCommonStripExponent_tendsto
    {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    {x : ℝ} {A : AnalyticStripSampling l r} (hx : Irrational x)
    (hdet : ∃ z ∈ analyticDetStrip l r, (A.eval z).det ≠ 0)
    {freq : ℕ → ℝ} (hfreq : Tendsto freq atTop (𝓝 x))
    {F : ℕ → AnalyticStripSampling l r}
    (hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ analyticDetClosedStrip l r,
      dist ((F n).eval z) (A.eval z) ≤ ε) :
    Tendsto (fun n => jmCommonStripExponent (freq n,F n)) atTop
      (𝓝 (jmCommonStripExponent (x,A))) := by
  have ht : Tendsto F atTop (𝓝 A) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    exact (hF (ε/2) (half_pos hε)).mono (fun n hn =>
      ((AnalyticStripSampling.dist_le_iff (half_pos hε).le).mpr hn).trans_lt (half_lt_self hε))
  exact (jmCommonStripExponent_continuousAt hl hr x A hx hdet).tendsto.comp
    (hfreq.prodMk_nhds ht)

/-- Convenience form for a sequence of exponents only eventually
represented on the common strip. -/
theorem tendsto_exponents_of_eventually_commonStrip
    {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    {x : ℝ} {A : AnalyticStripSampling l r} (hx : Irrational x)
    (hdet : ∃ z ∈ analyticDetStrip l r, (A.eval z).det ≠ 0)
    {freq : ℕ → ℝ} (hfreq : Tendsto freq atTop (𝓝 x))
    {F : ℕ → AnalyticStripSampling l r}
    (hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ analyticDetClosedStrip l r,
      dist ((F n).eval z) (A.eval z) ≤ ε)
    {L : ℕ → ℝ} (hL : ∀ᶠ n in atTop, jmCommonStripExponent (freq n,F n) = L n) :
    Tendsto L atTop (𝓝 (jmCommonStripExponent (x,A))) :=
  (jmCommonStripExponent_tendsto hl hr hx hdet hfreq hF).congr' hL

#print axioms jmCommonStripExponent_continuousAt
#print axioms tendsto_exponents_of_eventually_commonStrip

/-- For an increasing countable exhaustion carrying the final topology,
a sequence converging to a point in the exhaustion has a tail in a
single stage. Closed-set detection is sufficient; compactness of the
stages need not be imposed in this lemma. -/
theorem eventually_mem_of_tendsto_final_exhaustion
    {X : Type*} [TopologicalSpace X] [T1Space X]
    (K : ℕ → Set X) (hK : Monotone K)
    (hfinal : ∀ A : Set X, (∀ i : ℕ, IsClosed (((↑) : K i → X) ⁻¹' A)) → IsClosed A)
    {f : ℕ → X} {y : X} (hy : ∃ i, y ∈ K i) (hf : Tendsto f atTop (𝓝 y)) :
    ∃ i, ∀ᶠ n in atTop, f n ∈ K i := by
  classical
  by_contra! h
  obtain ⟨j,hj⟩ := hy
  have hchoose (i : ℕ) : ∃ n ≥ i, f n ∉ K (i+j) := by
    by_contra! h'
    exact h (i+j) (eventually_atTop.mpr ⟨i,fun n hn hn' => hn' (h' n hn)⟩)
  choose n hn hbad using hchoose
  let s := f ∘ n
  have hclosed : IsClosed (range s) := by
    apply hfinal
    intro i
    have hsub : ((↑) : K i → X) ⁻¹' range s ⊆
        ((↑) : K i → X) ⁻¹' (s '' Iio i) := by
      intro z hz
      obtain ⟨k,hk⟩ := hz
      have hk' : f (n k) = z.val := hk
      refine ⟨k,(show k < i from lt_of_not_ge ?_),hk⟩
      intro hki
      exact hbad k (hK (hki.trans (Nat.le_add_right k j)) (hk' ▸ z.2))
    have he : (s '' Iio i).Finite := (finite_Iio _).image _
    exact ((he.preimage Subtype.val_injective.injOn).subset hsub).isClosed
  have hyn : y ∉ range s := by
    rintro ⟨i,hi⟩
    have hi' : f (n i) = y := hi
    exact hbad i (hK (Nat.le_add_left j i) (hi' ▸ hj))
  have hntop : Tendsto n atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    exact (eventually_ge_atTop b).mono fun i hi => hi.trans (hn i)
  have hs : Tendsto s atTop (𝓝 y) := hf.comp hntop
  have he := hs.eventually (hclosed.isOpen_compl.mem_nhds hyn)
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  exact hm m le_rfl (mem_range_self m)

/-- A convergent sequence in a countable final exhaustion is entirely
in one stage, once the exhaustion covers the whole space. -/
theorem mem_of_tendsto_final_exhaustion
    {X : Type*} [TopologicalSpace X] [T1Space X]
    (K : ℕ → Set X) (hK : Monotone K)
    (hfinal : ∀ A : Set X, (∀ i : ℕ, IsClosed (((↑) : K i → X) ⁻¹' A)) → IsClosed A)
    (hcover : ∀ y : X, ∃ i, y ∈ K i) {f : ℕ → X} {y : X} (hf : Tendsto f atTop (𝓝 y)) :
    ∃ i, y ∈ K i ∧ ∀ n, f n ∈ K i := by
  classical
  obtain ⟨j,hj⟩ := hcover y
  obtain ⟨i,hi⟩ := eventually_mem_of_tendsto_final_exhaustion K hK hfinal ⟨j,hj⟩ hf
  obtain ⟨m,hm⟩ := eventually_atTop.mp hi
  choose g hg using fun n : ℕ => hcover (f n)
  let I := Finset.range m
  let M := I.sup g
  refine ⟨max j (max i M),hK (le_max_left ..) hj,?_⟩
  intro n
  by_cases hn : m ≤ n
  · exact hK ((le_max_left i M).trans (le_max_right j _)) (hm n hn)
  · have hM : g n ≤ M := Finset.le_sup (f := g) (Finset.mem_range.mpr (lt_of_not_ge hn))
    exact hK (hM.trans ((le_max_right i M).trans (le_max_right j _))) (hg n)

#print axioms mem_of_tendsto_final_exhaustion
end ExtendedHarper
