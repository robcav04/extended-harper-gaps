import ExtendedHarper.AvalancheScaleSeed

/-! Continuity of probability Haar averages with a general topological
parameter. Compactness is needed for the phase variable, not the parameter
space (which may be an infinite-dimensional analytic function space). -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem continuous_phaseIntegral_compact {P : Type*} [TopologicalSpace P]
    (f : P → 𝕋 → ℝ) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun p => ∫ θ, f p θ ∂μ₀) := by
  rw [continuous_iff_continuousAt]
  intro p
  let F (z : P) := ∫ θ, f z θ ∂μ₀
  change Tendsto F (𝓝 p) (𝓝 (F p))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S : Set (𝕋 × P) := {w | |f w.2 w.1 - f p w.1| < ε/2}
  have hcont : Continuous (fun w : 𝕋 × P => |f w.2 w.1 - f p w.1|) :=
    ((hf.comp (continuous_snd.prodMk continuous_fst)).sub
      (hf.comp (continuous_const.prodMk continuous_fst))).abs
  have hS : ∀ θ ∈ (univ : Set 𝕋), S ∈ 𝓝 θ ×ˢ 𝓝 p := by
    intro θ _
    rw [← nhds_prod_eq]
    exact (isOpen_lt hcont continuous_const).mem_nhds
      (by change |f p θ-f p θ| < ε/2; rw [sub_self,abs_zero]; positivity)
  have ht := isCompact_univ.mem_nhdsSet_prod_of_forall hS
  rw [nhdsSet_univ] at ht
  obtain ⟨u,hu,v,hv,hsub⟩ := mem_prod_iff.mp ht
  have hu' : u = univ := by simpa using hu
  have hi (z : P) : Integrable (f z) μ₀ :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  filter_upwards [hv] with z hz
  have hs (θ : 𝕋) : |f z θ-f p θ| ≤ ε/2 := by
    have h := hsub (show (θ,z) ∈ u ×ˢ v from ⟨by simp [hu'],hz⟩)
    exact (show _ < _ from h).le
  rw [Real.dist_eq]
  exact (integral_diff_bound_probability (hi z) (hi p) hs).trans_lt (by linarith)

theorem continuous_finiteGrowth_family_compact {P : Type*} [TopologicalSpace P]
    (A : P → JacobiCocycle) (ω : P → 𝕋)
    (hA : Continuous (Function.uncurry A)) (hω : Continuous ω)
    (hdet : ∀ p θ, (A p θ).det ≠ 0) (n : ℕ) :
    Continuous (fun p => finiteGrowth (A p) (ω p) n) := by
  have hprod (m : ℕ) :
      Continuous (fun w : P × 𝕋 => jacobiCocycleProduct (A w.1) (ω w.1) m w.2) := by
    induction m with
    | zero => exact continuous_const
    | succ m ih =>
      exact (hA.comp (continuous_fst.prodMk (continuous_snd.add
        ((hω.comp continuous_fst).const_smul m)))).mul ih
  have hp : Continuous (fun w : P × 𝕋 => Real.log ‖jacobiCocycleProduct (A w.1) (ω w.1) n w.2‖) := by
    apply (hprod n).norm.log
    intro w h
    exact jacobiCocycleProduct_det_ne_zero _ _ (hdet w.1) n w.2
      (by rw [norm_eq_zero.mp h,Matrix.det_zero])
  exact (continuous_phaseIntegral_compact _ hp).div_const n

#print axioms continuous_finiteGrowth_family_compact
end ExtendedHarper
