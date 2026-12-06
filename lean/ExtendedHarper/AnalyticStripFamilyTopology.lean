import ExtendedHarper.AnalyticDetSquareRoot
import ExtendedHarper.JacobiPeriodicGrowth
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Complex.Convex

/-! Fixed-strip analytic sampling with the uniform-norm metric. A
sampling is a bounded continuous function on the closed strip, periodic
horizontally and holomorphic in its interior. The ambient extension is
used only to state ordinary locality and continuity on the strip. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology
open scoped Matrix Matrix.Norms.L2Operator BoundedContinuousFunction

def analyticDetClosedStrip (l r : ℝ) : Set ℂ := {z | z.im ∈ Icc l r}

private theorem analyticDetStrip_subset_closed (l r : ℝ) :
    analyticDetStrip l r ⊆ analyticDetClosedStrip l r :=
  fun _ h => ⟨le_of_lt h.1,le_of_lt h.2⟩

private theorem analyticDetClosedStrip_add_real {l r : ℝ} {z : ℂ}
    (hz : z ∈ analyticDetClosedStrip l r) (t : ℝ) :
    z+(t : ℂ) ∈ analyticDetClosedStrip l r := by
  simpa [analyticDetClosedStrip] using hz

def analyticStripExtend {l r : ℝ} (f : (analyticDetClosedStrip l r) →ᵇ TransferMatrix)
    (z : ℂ) : TransferMatrix := by
  classical
  exact if hz : z ∈ analyticDetClosedStrip l r then f ⟨z,hz⟩ else 0

@[simp]
theorem analyticStripExtend_mem {l r : ℝ} (f : (analyticDetClosedStrip l r) →ᵇ TransferMatrix)
    {z : ℂ} (hz : z ∈ analyticDetClosedStrip l r) :
    analyticStripExtend f z = f ⟨z,hz⟩ := dite_eq_left hz

def IsAnalyticStripSampling {l r : ℝ}
    (f : (analyticDetClosedStrip l r) →ᵇ TransferMatrix) : Prop :=
  AnalyticOnNhd ℂ (analyticStripExtend f) (analyticDetStrip l r) ∧
    ∀ z ∈ analyticDetClosedStrip l r,
      analyticStripExtend f (z+(PhasePeriod : ℂ)) = analyticStripExtend f z

abbrev AnalyticStripSampling (l r : ℝ) :=
  {f : (analyticDetClosedStrip l r) →ᵇ TransferMatrix // IsAnalyticStripSampling f}

def AnalyticStripSampling.eval {l r : ℝ} (f : AnalyticStripSampling l r) : ℂ → TransferMatrix :=
  analyticStripExtend f.1

theorem AnalyticStripSampling.analytic {l r : ℝ} (f : AnalyticStripSampling l r) :
    AnalyticOnNhd ℂ f.eval (analyticDetStrip l r) := f.2.1

theorem AnalyticStripSampling.periodic {l r : ℝ} (f : AnalyticStripSampling l r) :
    ∀ z ∈ analyticDetClosedStrip l r, f.eval (z+(PhasePeriod : ℂ)) = f.eval z := f.2.2

theorem AnalyticStripSampling.periodic_global {l r : ℝ} (f : AnalyticStripSampling l r) :
    Function.Periodic f.eval (PhasePeriod : ℂ) := by
  intro z
  by_cases hz : z ∈ analyticDetClosedStrip l r
  · exact f.periodic z hz
  · have hz' : z+(PhasePeriod : ℂ) ∉ analyticDetClosedStrip l r := by
      simpa [analyticDetClosedStrip] using hz
    simp only [AnalyticStripSampling.eval,analyticStripExtend,dite_eq_right hz,dite_eq_right hz']

theorem AnalyticStripSampling.dist_le_iff {l r : ℝ} {f g : AnalyticStripSampling l r}
    {B : ℝ} (hB : 0 ≤ B) :
    dist f g ≤ B ↔ ∀ z ∈ analyticDetClosedStrip l r, dist (f.eval z) (g.eval z) ≤ B := by
  change dist f.1 g.1 ≤ B ↔ _
  rw [BoundedContinuousFunction.dist_le hB]
  exact ⟨fun h z hz => by simpa [AnalyticStripSampling.eval,hz] using h ⟨z,hz⟩,
    fun h z => by simpa [AnalyticStripSampling.eval,z.property] using h z z.property⟩

theorem continuous_analyticStripSampling_eval_subtype (l r : ℝ) :
    Continuous (fun p : AnalyticStripSampling l r × (analyticDetClosedStrip l r) => p.1.1 p.2) :=
  continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem continuousOn_analyticStripSampling_eval (l r : ℝ) :
    ContinuousOn (fun p : AnalyticStripSampling l r × ℂ => p.1.eval p.2)
      (univ ×ˢ analyticDetClosedStrip l r) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let J (p : univ ×ˢ analyticDetClosedStrip l r) :
    AnalyticStripSampling l r × (analyticDetClosedStrip l r) := (p.1.1,⟨p.1.2,p.2.2⟩)
  have hJ : Continuous J := by
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  convert (continuous_analyticStripSampling_eval_subtype l r).comp hJ using 1
  funext p
  exact analyticStripExtend_mem p.1.1.1 p.2.2

/-- Jointly continuous evaluation on the strip, with a free real
frequency parameter. No restriction is imposed on the frequency. -/
theorem continuousOn_analyticStripSampling_uncurry (l r : ℝ) :
    ContinuousOn (Function.uncurry
      (fun p : ℝ × AnalyticStripSampling l r => p.2.eval))
      (univ ×ˢ analyticDetStrip l r) := by
  apply (continuousOn_analyticStripSampling_eval l r).comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
  intro p hp
  exact ⟨mem_univ _,analyticDetStrip_subset_closed l r hp.2⟩

#print axioms continuousOn_analyticStripSampling_uncurry

/-- Positive strip half-width, indexing the symmetric strip stages. -/
abbrev AnalyticStripWidth := {r : ℝ // 0 < r}

abbrev CenteredAnalyticStripSampling (r : AnalyticStripWidth) :=
  AnalyticStripSampling (-r.1) r.1

/-- The analytic data are identified by their restriction to the real
axis, not by arbitrary choices of values outside a strip of holomorphy. -/
def PeriodicAnalyticRealSampling :=
  {f : ℝ → TransferMatrix // ∃ (r : AnalyticStripWidth) (A : CenteredAnalyticStripSampling r),
    ∀ t : ℝ, A.eval (t : ℂ) = f t}

def PeriodicAnalyticRealSampling.eval (f : PeriodicAnalyticRealSampling) : ℝ → TransferMatrix :=
  f.1

def PeriodicAnalyticRealSampling.stage (r : AnalyticStripWidth)
    (A : CenteredAnalyticStripSampling r) : PeriodicAnalyticRealSampling :=
  ⟨fun t : ℝ => A.eval (t : ℂ),⟨r,A,fun _ => rfl⟩⟩

def PeriodicAnalyticRealSampling.sumStage :
    (Σ r : AnalyticStripWidth, CenteredAnalyticStripSampling r) → PeriodicAnalyticRealSampling :=
  fun p => stage p.1 p.2

instance : TopologicalSpace PeriodicAnalyticRealSampling :=
  TopologicalSpace.coinduced PeriodicAnalyticRealSampling.sumStage inferInstance

theorem PeriodicAnalyticRealSampling.isQuotientMap_sumStage :
    IsQuotientMap sumStage := by
  refine ⟨⟨rfl⟩,?_⟩
  intro f
  obtain ⟨r,A,hA⟩ := f.2
  refine ⟨⟨r,A⟩,?_⟩
  apply Subtype.ext
  exact funext hA

theorem PeriodicAnalyticRealSampling.continuous_stage (r : AnalyticStripWidth) :
    Continuous (stage r) :=
  isQuotientMap_sumStage.continuous.comp (continuous_sigmaMk (i := r))

theorem PeriodicAnalyticRealSampling.continuous_iff_stage
    {X : Type*} [TopologicalSpace X] {g : PeriodicAnalyticRealSampling → X} :
    Continuous g ↔ ∀ r : AnalyticStripWidth, Continuous (g ∘ stage r) := by
  rw [isQuotientMap_sumStage.continuous_iff,continuous_sigma_iff]
  rfl

/-- The final topology of the fixed-strip stages still has their
universal property after adjoining a locally compact parameter (in
particular the full real frequency line, with rational approaches). -/
theorem PeriodicAnalyticRealSampling.continuous_prod_iff_stage
    {Y X : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] [TopologicalSpace X]
    {g : Y × PeriodicAnalyticRealSampling → X} :
    Continuous g ↔ ∀ r : AnalyticStripWidth,
      Continuous (fun p : Y × CenteredAnalyticStripSampling r => g (p.1,stage r p.2)) := by
  constructor
  · intro hg r
    exact hg.comp (continuous_fst.prodMk ((continuous_stage r).comp continuous_snd))
  · intro hg
    apply isQuotientMap_sumStage.continuous_lift_prod_right
    let Gi (r : AnalyticStripWidth) : C(CenteredAnalyticStripSampling r,C(Y,X)) :=
      ContinuousMap.curry ⟨fun p => g (p.2,stage r p.1),(hg r).comp continuous_swap⟩
    let G : (Σ r : AnalyticStripWidth, CenteredAnalyticStripSampling r) → C(Y,X) :=
      fun p => Gi p.1 p.2
    have hG : Continuous G := continuous_sigma_iff.mpr fun r => (Gi r).continuous
    exact (ContinuousMap.continuous_uncurry_of_continuous ⟨G,hG⟩).comp continuous_swap

#print axioms PeriodicAnalyticRealSampling.continuous_prod_iff_stage
end ExtendedHarper
