import ExtendedHarper.JacobiPhase

/-! Spectral trials and uniform resolvent bounds used in the manuscript's
direct-integral argument. -/

noncomputable section

namespace ExtendedHarper

open Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem isUnit_of_selfAdjoint_lowerBound (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (K : ℝ≥0) (h : ∀ x, ‖x‖ ≤ K * ‖A x‖) : IsUnit A := by
  have hanti : AntilipschitzWith K A :=
    AntilipschitzWith.of_le_mul_dist fun x y => by simpa only [dist_eq_norm, map_sub] using h (x-y)
  have hi := hanti.injective
  have hc := (A.isClosed_range_iff_antilipschitz_of_injective hi).2 ⟨K, hanti⟩
  have : CompleteSpace A.range := hc.completeSpace_coe
  have : A.range.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have ht : A.range = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    rw [A.orthogonal_range, (ContinuousLinearMap.isSelfAdjoint_iff'.mp hA),
      LinearMap.ker_eq_bot]
    exact hi
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi, LinearMap.range_eq_top.mp ht⟩

omit [CompleteSpace E] in
theorem norm_le_norm_unit_inverse (A : E →L[ℂ] E) (hA : IsUnit A) (x : E) :
    ‖x‖ ≤ ‖Ring.inverse A‖ * ‖A x‖ := by
  obtain ⟨u,rfl⟩ := hA
  rw [Ring.inverse_unit]
  have h := (↑u⁻¹ : E →L[ℂ] E).le_opNorm ((u : E →L[ℂ] E) x)
  have hx : (↑u⁻¹ : E →L[ℂ] E) ((u : E →L[ℂ] E) x) = x := by
    change ((↑u⁻¹ : E →L[ℂ] E) * ↑u) x = x
    simp
  rwa [hx] at h

theorem exists_small_residual (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hs : ¬ IsUnit A) (ε : ℝ) (hε : 0 < ε) :
    ∃ x, ‖x‖ = 1 ∧ ‖A x‖ < ε := by
  have hK : ¬ ∀ x, ‖x‖ ≤ (⟨ε⁻¹, inv_nonneg.mpr hε.le⟩ : ℝ≥0) * ‖A x‖ :=
    fun h => hs (isUnit_of_selfAdjoint_lowerBound A hA _ h)
  push Not at hK
  obtain ⟨x, hx⟩ := hK
  change ε⁻¹ * ‖A x‖ < ‖x‖ at hx
  have hn : 0 < ‖x‖ := (by positivity : 0 ≤ ε⁻¹ * ‖A x‖).trans_lt hx
  have hcoef : ‖((‖x‖⁻¹ : ℝ) : ℂ)‖ = ‖x‖⁻¹ := by simp
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
  · rw [norm_smul, hcoef, inv_mul_cancel₀ hn.ne']
  · rw [map_smul, norm_smul, hcoef, ← div_eq_inv_mul, div_lt_iff₀ hn]
    rwa [← div_eq_inv_mul, div_lt_iff₀ hε, mul_comm] at hx

/-- In ℓ²(ℤ), a spectral trial can be chosen with finite longitudinal support:
truncate a unit trial, use continuity of both norms, and renormalize. -/
theorem exists_finite_small_residual (A : RowOperator) (hA : IsSelfAdjoint A)
    (hs : ¬ IsUnit A) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Row, (Function.support ⇑x).Finite ∧ ‖x‖ = 1 ∧ ‖A x‖ < ε := by
  classical
  obtain ⟨x,hx,hAx⟩ := exists_small_residual A hA hs ε hε
  let w (s : Finset ℤ) : Row := ∑ j ∈ s, lp.single 2 j (x j)
  have hw : Filter.Tendsto w Filter.atTop (𝓝 x) := lp.hasSum_single (by norm_num) x
  have hp : IsOpen {z : Row | 0 < ‖z‖ ∧ ‖A z‖ < ε * ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt (continuous_norm.comp A.continuous) (continuous_const.mul continuous_norm))
  have hm : x ∈ {z : Row | 0 < ‖z‖ ∧ ‖A z‖ < ε * ‖z‖} := by
    simp only [mem_ofPred_eq, hx, mul_one, zero_lt_one, true_and]
    exact hAx
  obtain ⟨s, hpos, hres⟩ := (hw.eventually (hp.mem_nhds hm)).exists
  let c : ℂ := ((‖w s‖⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = ‖w s‖⁻¹ := by simp [c]
  refine ⟨c • w s, s.finite_toSet.subset ?_, ?_, ?_⟩
  · intro j hj
    by_contra hj'
    apply hj
    simp only [lp.coeFn_smul, Pi.smul_apply, w, lp.coeFn_sum, Finset.sum_apply]
    rw [Finset.sum_eq_zero]
    · simp
    · intro k hk
      exact lp.single_apply_ne (E := fun _ : ℤ => ℂ) _ _ _
        (fun he => hj' (he ▸ hk))
  · rw [norm_smul, hc, inv_mul_cancel₀ (ne_of_gt hpos)]
  · rw [map_smul, norm_smul, hc, ← div_eq_inv_mul, div_lt_iff₀ hpos]
    exact hres

#print axioms isUnit_of_selfAdjoint_lowerBound
#print axioms exists_small_residual
#print axioms exists_finite_small_residual

end ExtendedHarper
