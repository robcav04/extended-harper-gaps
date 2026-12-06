import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Compact

/-! Uniform convergence of coherently chosen analytic determinant branches.
This estimate is independent of the construction of the reference branch. -/

noncomputable section
open Set Filter Topology
namespace ExtendedHarper

/-- A perturbation tending uniformly to a function bounded away from zero
stays uniformly in the logarithm chart after division by that function. -/
theorem analyticDetSquareRoot_uniform_ratio {X ι : Type*} {L : Filter ι}
    {S : Set X} {F : ι → X → ℂ} {f : X → ℂ}
    {c : ℝ} (hc : 0 < c) (hmin : ∀ x ∈ S, c ≤ ‖f x‖)
    (hF : TendstoUniformlyOn F f L S) :
    TendstoUniformlyOn (fun i x => F i x / f x) (fun _ => (1 : ℂ)) L S := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF (δ*c) (mul_pos hδ hc)] with i hi
  intro x hx
  have hf : 0 < ‖f x‖ := hc.trans_le (hmin x hx)
  have hn : f x ≠ 0 := norm_pos_iff.mp hf
  have hq : F i x / f x - 1 = (F i x-f x) / f x := by field_simp
  rw [dist_comm,dist_eq_norm,hq,norm_div]
  apply (div_lt_iff₀ hf).2
  have h := hi x hx
  rw [dist_comm,dist_eq_norm] at h
  exact h.trans_le (mul_le_mul_of_nonneg_left (hmin x hx) hδ.le)

/-- The explicit nearby branch converges uniformly on any set with a
determinant lower bound and bounded reference branch. In applications the
set may be a compact fundamental rectangle inside the zero-free strip. -/
theorem analyticDetSquareRoot_uniform_nearby {X ι : Type*} {L : Filter ι}
    {S : Set X} {F : ι → X → ℂ} {f g : X → ℂ}
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hmin : ∀ x ∈ S, c ≤ ‖f x‖) (hmax : ∀ x ∈ S, ‖g x‖ ≤ B)
    (hF : TendstoUniformlyOn F f L S) :
    TendstoUniformlyOn
      (fun i x => g x * Complex.exp (Complex.log (F i x / f x) / 2)) g L S := by
  let u : ℂ → ℂ := fun z => Complex.exp (Complex.log z / 2)
  have hu : ContinuousAt u 1 :=
    (Complex.differentiableAt_log Complex.one_mem_slitPlane |>.continuousAt.div_const 2).cexp
  have hu1 : u 1 = 1 := by simp [u]
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  have hB' : 0 < B+1 := by linarith
  obtain ⟨δ,hδ,huδ⟩ := Metric.continuousAt_iff.mp hu (ε/(B+1)) (div_pos hε hB')
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (analyticDetSquareRoot_uniform_ratio hc hmin hF) δ hδ] with i hi
  intro x hx
  let r := F i x / f x
  have h := huδ (show dist r 1 < δ from dist_comm 1 r ▸ hi x hx)
  rw [hu1,dist_comm,dist_eq_norm] at h
  change dist (g x) (g x*u r) < ε
  calc
    _ = ‖g x * (1-u r)‖ := by rw [dist_eq_norm]; congr 1; ring
    _ = ‖g x‖ * ‖1-u r‖ := norm_mul _ _
    _ ≤ (B+1) * ‖1 - u r‖ :=
      mul_le_mul_of_nonneg_right ((hmax x hx).trans (by linarith)) (norm_nonneg _)
    _ < (B+1)*(ε/(B+1)) := mul_lt_mul_of_pos_left h hB'
    _ = ε := by field_simp

/-- Eventual uniform chart membership follows from the uniform ratio
estimate, rather than being an extra hypothesis on the perturbations. -/
theorem analyticDetSquareRoot_uniform_eventually_slitPlane {X ι : Type*} {L : Filter ι}
    {S : Set X} {F : ι → X → ℂ} {f : X → ℂ}
    {c : ℝ} (hc : 0 < c) (hmin : ∀ x ∈ S, c ≤ ‖f x‖)
    (hF : TendstoUniformlyOn F f L S) :
    ∀ᶠ i in L, ∀ x ∈ S, F i x / f x ∈ Complex.slitPlane := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (analyticDetSquareRoot_uniform_ratio hc hmin hF) 1 zero_lt_one] with i hi
  intro x hx
  have h := hi x hx
  rw [dist_comm,dist_eq_norm] at h
  simpa only [add_comm (1 : ℂ),sub_add_cancel] using Complex.mem_slitPlane_of_norm_lt_one h

/-- On a nonempty compact set where the reference determinant is nonzero,
the nearby branches are eventually in the logarithm chart and converge
uniformly to the chosen reference branch. -/
theorem analyticDetSquareRoot_compact_nearby {X ι : Type*} [TopologicalSpace X]
    {L : Filter ι} {K : Set X} {F : ι → X → ℂ} {f g : X → ℂ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hfn : ∀ x ∈ K, f x ≠ 0) (hF : TendstoUniformlyOn F f L K) :
    (∀ᶠ i in L, ∀ x ∈ K, F i x / f x ∈ Complex.slitPlane) ∧
      TendstoUniformlyOn
        (fun i x => g x * Complex.exp (Complex.log (F i x / f x) / 2)) g L K := by
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hKne hf.norm
  obtain ⟨w,hw,hmax⟩ := hK.exists_isMaxOn hKne hg.norm
  have hc : 0 < ‖f z‖ := norm_pos_iff.mpr (hfn z hz)
  exact ⟨analyticDetSquareRoot_uniform_eventually_slitPlane hc (fun x hx => hmin hx) hF,
    analyticDetSquareRoot_uniform_nearby hc (norm_nonneg (g w))
      (fun x hx => hmin hx) (fun x hx => hmax hx) hF⟩

#print axioms analyticDetSquareRoot_uniform_nearby
#print axioms analyticDetSquareRoot_compact_nearby
end ExtendedHarper
