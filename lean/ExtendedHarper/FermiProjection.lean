import ExtendedHarper.Covariance
import ExtendedHarper.GapRigidity
import ExtendedHarper.MagneticTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-! A real continuous cutoff becomes the Fermi projection when its transition
interval misses the spectrum, and its magnetic trace is the IDS there. -/

noncomputable section

open Set Filter Topology
open scoped ContinuousFunctionalCalculus

namespace ExtendedHarper

local instance : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator

local instance : StarModule ℝ PlaneOperator where
  star_smul r A := by
    change star ((r : ℂ) • A) = ((star r : ℝ) : ℂ) • star A
    rw [star_smul]
    simp only [RCLike.star_def, Complex.conj_ofReal, star_trivial]

private theorem planeOperator_zero_ne_one : (0 : PlaneOperator) ≠ 1 := by
  intro h
  have hv := congrArg (fun A : PlaneOperator => A origin (0,0)) h
  change (0 : ℂ) = origin (0,0) at hv
  simp [origin] at hv

theorem originTrace_eq_inner (A : PlaneOperator) :
    originTrace A = inner ℂ origin (A origin) := by
  rw [originTrace_apply]
  unfold origin
  rw [lp.inner_single_left]
  simp

theorem countCutoff_eq_zero_of_mul_ge_one {E e : ℝ} {n : ℕ}
    (h : 1 ≤ (n + 1 : ℝ) * (e - E)) : countCutoff E n e = 0 := by
  unfold countCutoff
  exact max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr h))

/-- A transition of the cutoff lies between two spectral groups. -/
def CutoffGap (H : PlaneOperator) (E : ℝ) (n : ℕ) : Prop :=
  ∀ e ∈ spectrum ℝ H, e ≤ E ∨ 1 ≤ (n + 1 : ℝ) * (e - E)

theorem cutoff_is_projection (H : PlaneOperator)
    (E : ℝ) (n : ℕ) (hg : CutoffGap H E n) :
    cfc (countCutoff E n) H * cfc (countCutoff E n) H = cfc (countCutoff E n) H := by
  have hc := (continuous_countCutoff E n).continuousOn (s := spectrum ℝ H)
  rw [← cfc_mul _ _ H (hf := hc) (hg := hc)]
  apply cfc_congr
  intro e he
  rcases hg e he with hl | hr
  · simp [countCutoff_eq_one_of_le hl n]
  · simp [countCutoff_eq_zero_of_mul_ge_one hr]

theorem cutoff_eq_of_gap_le (H : PlaneOperator) (E : ℝ) (n m : ℕ)
    (hg : CutoffGap H E n) (hnm : n ≤ m) :
    cfc (countCutoff E m) H = cfc (countCutoff E n) H := by
  apply cfc_congr
  intro e he
  rcases hg e he with hl | hr
  · rw [countCutoff_eq_one_of_le hl m, countCutoff_eq_one_of_le hl n]
  have he₁ : 0 < e - E := by
    by_contra! hh
    have hprod := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n + 1 : ℝ)) hh
    linarith
  have hnm' : (n : ℝ) + 1 ≤ m + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
  have hm := hr.trans (mul_le_mul_of_nonneg_right hnm' he₁.le)
  rw [countCutoff_eq_zero_of_mul_ge_one hm, countCutoff_eq_zero_of_mul_ge_one hr]

theorem integratedCount_eq_cutoff_trace (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (E : ℝ) (n : ℕ) (hg : CutoffGap H E n) :
    integratedCount H E = (originTrace (cfc (countCutoff E n) H)).re := by
  unfold integratedCount
  rw [originTrace_eq_inner]
  have hn (m : ℕ) :
      (inner ℂ origin (cfc (countCutoff E n) H origin)).re ≤
        (inner ℂ origin (cfc (countCutoff E m) H origin)).re := by
    by_cases hnm : n ≤ m
    · rw [cutoff_eq_of_gap_le H E n m hg hnm]
    · change siteMeanReal (cfc (countCutoff E n) H) ≤ siteMeanReal (cfc (countCutoff E m) H)
      rw [← integral_siteEnergyMeasure_continuous H hH _ (continuous_countCutoff E n),
        ← integral_siteEnergyMeasure_continuous H hH _ (continuous_countCutoff E m)]
      apply MeasureTheory.integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (countCutoff_nonneg E n)
      · apply (MeasureTheory.integrable_const (1 : ℝ)).mono'
          (continuous_countCutoff E m).aestronglyMeasurable
        exact Filter.Eventually.of_forall (fun e => by
          rw [Real.norm_of_nonneg (countCutoff_nonneg E m e)]
          exact countCutoff_le_one E m e)
      · exact Filter.Eventually.of_forall (fun e => countCutoff_antitone E e (le_of_not_ge hnm))
  exact le_antisymm (ciInf_le ⟨_, Set.forall_mem_range.mpr hn⟩ n) (le_ciInf hn)


local instance magneticClosed (α : ℝ) : IsClosed (magneticAlgebra α : Set PlaneOperator) :=
  (magneticPolynomials α).isClosed_topologicalClosure

theorem cutoff_trace_rigid (α : ℝ) {H K : PlaneOperator}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K)
    (hmH : H ∈ magneticAlgebra α) (hmK : K ∈ magneticAlgebra α)
    {E : ℝ} {n : ℕ} (hgH : CutoffGap H E n) (hgK : CutoffGap K E n)
    (hd : ‖cfc (countCutoff E n) H - cfc (countCutoff E n) K‖ < 1) :
    integratedCount H E = integratedCount K E := by
  let S := magneticAlgebra α
  let P : S := ⟨cfc (countCutoff E n) H, cfc_mem (countCutoff E n) hmH⟩
  let Q : S := ⟨cfc (countCutoff E n) K, cfc_mem (countCutoff E n) hmK⟩
  let : Nontrivial S := ⟨⟨0, 1, fun h => planeOperator_zero_ne_one (congrArg Subtype.val h)⟩⟩
  let τ : S → ℂ := fun x => originTrace (x : PlaneOperator)
  have hcyc (x y : S) : τ (x * y) = τ (y * x) :=
    originTrace_cyclic α x.property y.property
  have hp : P * P = P := Subtype.ext (cutoff_is_projection H E n hgH)
  have hq : Q * Q = Q := Subtype.ext (cutoff_is_projection K E n hgK)
  have hs : IsSelfAdjoint P :=
    Subtype.ext (cfc_predicate (p := IsSelfAdjoint) (countCutoff E n) H)
  have h := trace_eq_of_nearby_projections τ hcyc P Q hp hq hs hd
  rw [integratedCount_eq_cutoff_trace H hH E n hgH,
    integratedCount_eq_cutoff_trace K hK E n hgK]
  exact congrArg Complex.re h


/-- At a nonspectral energy the same cutoff separates the spectrum throughout
some operator-norm neighborhood. -/
theorem eventually_cutoffGap (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (E : ℝ) (hE : E ∉ realSpectrum H) :
    ∃ n : ℕ, ∀ᶠ K : PlaneOperator in 𝓝 H, CutoffGap K E n := by
  have hES : E ∉ spectrum ℝ H := by
    rwa [← realSpectrum_eq_real_algebraSpectrum H hH]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (spectrum.isClosed H).isOpen_compl E hES
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let d : ℝ := 1 / ((n : ℝ) + 1)
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hd : 0 < d := by positivity
  have hsub : spectrum ℝ H ⊆ (Icc E (E + d))ᶜ := by
    intro e he hei
    have hi : e ∈ Icc E (E + d) := hei
    have hm : e ∈ Metric.ball E ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.1)]
      change 1 / ((n : ℝ) + 1) < ε at hn
      dsimp [d] at hi
      linarith [hi.2]
    exact (hball hm) he
  refine ⟨n, ?_⟩
  have ho : IsOpen ((Icc E (E+d))ᶜ) := isClosed_Icc.isOpen_compl
  have hne := (upperHemicontinuous_spectrum ℝ PlaneOperator).upperHemicontinuousAt H _
    (ho.mem_nhdsSet.mpr hsub)
  filter_upwards [hne] with K hK
  intro e he
  by_cases hl : e ≤ E
  · exact Or.inl hl
  · have hr : E+d < e := lt_of_not_ge (fun hh =>
      subset_of_mem_nhdsSet hK he ⟨(lt_of_not_ge hl).le, hh⟩)
    right
    have hdle : 1 / ((n : ℝ) + 1) ≤ e-E := by
      change E + 1 / ((n : ℝ) + 1) < e at hr
      exact le_of_lt (by linarith)
    rw [div_le_iff₀ hpos, mul_comm] at hdle
    exact hdle

/-- Norm continuity of a fixed cutoff at a self-adjoint Hamiltonian,
along self-adjoint values. -/
theorem tendsto_cutoff {X : Type*} {l : Filter X} {H : X → PlaneOperator}
    {H₀ : PlaneOperator} (hH : Tendsto H l (𝓝 H₀))
    (hs : ∀ᶠ x in l, IsSelfAdjoint (H x)) (hs₀ : IsSelfAdjoint H₀) (E : ℝ) (n : ℕ) :
    Tendsto (fun x => cfc (countCutoff E n) (H x)) l (𝓝 (cfc (countCutoff E n) H₀)) := by
  let R : ℝ := (‖H₀‖ + 1) * ‖(1 : PlaneOperator)‖
  have hn : ∀ᶠ x in l, ‖H x‖ < ‖H₀‖ + 1 :=
    (continuous_norm.continuousAt.tendsto.comp hH).eventually_lt tendsto_const_nhds (by
      linarith)
  refine hH.cfc (isCompact_closedBall (0 : ℝ) R) (countCutoff E n) ?_ hs ?_ hs₀
    (continuous_countCutoff E n).continuousOn
  · filter_upwards [hn] with x hx
    exact (spectrum.subset_closedBall_norm_mul (H x)).trans
      (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)))
  · apply (spectrum.subset_closedBall_norm_mul H₀).trans (Metric.closedBall_subset_closedBall ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Exact equality of counts under small self-adjoint perturbations in the
same magnetic algebra. The formulation allows arbitrary norm-continuous paths. -/
theorem eventually_integratedCount_eq {X : Type*} {l : Filter X}
    (α : ℝ) {H : X → PlaneOperator} {H₀ : PlaneOperator} (hH : Tendsto H l (𝓝 H₀))
    (hs : ∀ᶠ x in l, IsSelfAdjoint (H x)) (hm : ∀ᶠ x in l, H x ∈ magneticAlgebra α)
    (hs₀ : IsSelfAdjoint H₀) (hm₀ : H₀ ∈ magneticAlgebra α)
    (E : ℝ) (hE : E ∉ realSpectrum H₀) :
    ∀ᶠ x in l, integratedCount (H x) E = integratedCount H₀ E := by
  obtain ⟨n, hn⟩ := eventually_cutoffGap H₀ hs₀ E hE
  let P₀ := cfc (countCutoff E n) H₀
  have hd : ∀ᶠ x in l, ‖cfc (countCutoff E n) (H x) - P₀‖ < 1 := by
    have ht := ((tendsto_cutoff hH hs hs₀ E n).sub tendsto_const_nhds (b := P₀))
    exact (continuous_norm.continuousAt.tendsto.comp ht).eventually_lt tendsto_const_nhds
      (by simp [P₀])
  filter_upwards [hH.eventually hn, hs, hm, hd] with x hnx hsx hmx hdx
  exact cutoff_trace_rigid α hsx hs₀ hmx hm₀ hnx hn.self_of_nhds hdx

#print axioms eventually_integratedCount_eq

end ExtendedHarper
