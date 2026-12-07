import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import ExtendedHarper.SmoothCutoff
import ExtendedHarper.FluxSiteContinuity

/-! Lipschitz continuity of the gap edges in the Hamiltonian (Appendix A.3): at fixed
flux a positive perturbation lowers the integrated density of states, by the trace
derivative of Proposition 5.1, Step 5. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContinuousFunctionalCalculus

namespace ExtendedHarper

local instance : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator
local instance : StarModule ℝ PlaneOperator where
  star_smul r A := by
    change star ((r : ℂ) • A) = ((star r : ℝ) : ℂ) • star A
    rw [star_smul]
    simp only [RCLike.star_def, Complex.conj_ofReal, star_trivial]
local instance (α : ℝ) : IsClosed (magneticAlgebra α : Set PlaneOperator) :=
  (magneticPolynomials α).isClosed_topologicalClosure
local instance (α : ℝ) : NormedAlgebra ℝ (magneticAlgebra α) :=
  NormedAlgebra.restrictScalars ℝ ℂ (magneticAlgebra α)
local instance (α : ℝ) :
    IsometricContinuousFunctionalCalculus ℝ (magneticAlgebra α) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := magneticAlgebra α)

private theorem trace_cfc_map (α : ℝ) (A : magneticAlgebra α)
    (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (hf : Continuous f) :
    ((cfc f A : magneticAlgebra α) : PlaneOperator) = cfc f (A : PlaneOperator) :=
  (magneticAlgebra α).subtype.map_cfc f A hf.continuousOn continuous_subtype_val hA
    (hA.map (magneticAlgebra α).subtype)

private theorem trace_mul_nonpos (α : ℝ) (P B : magneticAlgebra α)
    (hP : (P : PlaneOperator) ≤ 0) (hB : 0 ≤ (B : PlaneOperator)) :
    (magneticTraceReal α (P*B)).re ≤ 0 := by
  let S : PlaneOperator := cfc Real.sqrt (B : PlaneOperator)
  have hSm : S ∈ magneticAlgebra α := cfc_mem _ B.property
  let T : magneticAlgebra α := ⟨S,hSm⟩
  have hsB := hB.isSelfAdjoint
  have hSq : T*T = B := by
    apply Subtype.ext
    change S*S = (B : PlaneOperator)
    dsimp only [S]
    rw [← cfc_mul Real.sqrt Real.sqrt (B : PlaneOperator) (hf := Real.continuous_sqrt.continuousOn)
      (hg := Real.continuous_sqrt.continuousOn)]
    conv_rhs => rw [← cfc_id ℝ (B : PlaneOperator) hsB]
    exact cfc_congr fun e he => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hB he)
  have hsS : IsSelfAdjoint S :=
    (cfc_nonneg (fun e _ => Real.sqrt_nonneg e) : 0 ≤ S).isSelfAdjoint
  have hneg : (S * (P : PlaneOperator)) * S ≤ 0 := by
    have hp : (S * (P : PlaneOperator)) * star S ≤ S * 0 * star S :=
      star_right_conjugate_le_conjugate hP S
    simpa [hsS.star_eq] using hp
  have hcyc : magneticTraceReal α (P*B) = magneticTraceReal α (T*P*T) := by
    rw [← hSq, ← mul_assoc, magneticTraceReal_cyclic α (P*T) T, ← mul_assoc]
  rw [hcyc]
  rw [magneticTraceReal_apply, originTrace_eq_inner]
  change siteMeanReal ((S*(P : PlaneOperator))*S) ≤ 0
  have h := siteMeanReal_nonneg _ (neg_nonneg.mpr hneg)
  rwa [map_neg, neg_nonneg] at h

set_option maxHeartbeats 900000 in
/-- The smooth energy test decreases for every nonnegative increment. The
sign is obtained from the cyclic trace of its square-root sandwich. -/
theorem trace_cfc_antitone (α : ℝ) (A B : magneticAlgebra α)
    (hA : IsSelfAdjoint A) (hB : 0 ≤ (B : PlaneOperator))
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hanti : Antitone f) :
    (magneticTraceReal α (cfc f (A+B))).re ≤ (magneticTraceReal α (cfc f A)).re := by
  let path : ℝ → magneticAlgebra α := fun t => A + t • B
  let F : ℝ → ℝ := fun t => (magneticTraceReal α (cfc f (path t))).re
  let I := Ioo (-1 : ℝ) 2
  let M := (‖A‖ + 2*‖B‖) * ‖(1 : magneticAlgebra α)‖
  have hBs : IsSelfAdjoint B := Subtype.ext hB.isSelfAdjoint
  have hs (t : ℝ) : IsSelfAdjoint (path t) := hA.add ((IsSelfAdjoint.all t).smul hBs)
  have hp (t : ℝ) : HasDerivAt path B t := by
    simpa [path] using ((hasDerivAt_id t).smul_const B).const_add A
  have hspec (t : ℝ) (ht : t ∈ I) : spectrum ℝ (path t) ⊆ Icc (-M) M := by
    have ht' : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    have hnorm : ‖path t‖ ≤ ‖A‖+2*‖B‖ := (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add_right (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)) _)
    intro e he
    have h := spectrum.subset_closedBall_norm_mul (path t) he
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    exact abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
  have hd (t : ℝ) (ht : t ∈ I) :
      HasDerivAt F (magneticTraceReal α (cfc (deriv f) (path t)*B)).re t := by
    have hh := hasDerivAt_magnetic_trace_cfc_integrated α isOpen_Ioo (H := path)
      (D := fun _ => B) (B := ‖B‖) (f := f) (f' := deriv f) ht (fun y _ => hs y)
      (fun y _ => hp y) continuous_const.continuousOn hspec (fun _ _ => le_rfl)
      (norm_nonneg B) (fun y _ => (hf.differentiable (by simp) y).hasDerivAt)
      hf.continuous_deriv_one.continuousOn
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hh
  have hdn (t : ℝ) (ht : t ∈ I) : deriv F t ≤ 0 := by
    rw [(hd t ht).deriv]
    apply trace_mul_nonpos α _ B _ hB
    rw [trace_cfc_map α (path t) (hs t) _ hf.continuous_deriv_one]
    exact cfc_nonpos _ _ (fun e _ => hanti.deriv_nonpos)
  have hm : AntitoneOn F (Icc (0 : ℝ) 1) := by
    have hsub : Icc (0 : ℝ) 1 ⊆ I := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt
    · exact fun t ht => hdn t (hsub (interior_subset ht))
  simpa [F,path] using hm (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) zero_le_one

private def cutoff (E : ℝ) (n : ℕ) : ℝ → ℝ :=
  smoothCountCutoff E (1/((n : ℝ)+1))

private theorem cutoff_smooth (E : ℝ) (n : ℕ) : ContDiff ℝ 1 (cutoff E n) := by
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem cutoff_anti (E : ℝ) (n : ℕ) : Antitone (cutoff E n) := by
  intro x y hxy
  exact sub_le_sub_left (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (by positivity))) 1

private theorem cutoff_bound (E : ℝ) (n : ℕ) (e : ℝ) : ‖cutoff E n e‖ ≤ 1 := by
  unfold cutoff smoothCountCutoff
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
  linarith [Real.smoothTransition.nonneg ((e-(E+(1/((n : ℝ)+1))/3))/((1/((n : ℝ)+1))/3))]

private theorem cutoff_tendsto (E e : ℝ) :
    Tendsto (fun n => cutoff E n e) atTop
      (𝓝 ((Iic E).indicator (fun _ => (1 : ℝ)) e)) := by
  by_cases he : e ≤ E
  · rw [Set.indicator_of_mem (show e ∈ Iic E from he)]
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards with n
    have hd : 0 < (1 : ℝ)/((n : ℝ)+1)/3 := by positivity
    unfold cutoff smoothCountCutoff
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hd.le), sub_zero]
  · rw [Set.indicator_of_notMem (show e ∉ Iic E from he)]
    obtain ⟨N,hN⟩ := exists_nat_gt (1/(e-E))
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hd : 0 < (1 : ℝ)/((n : ℝ)+1)/3 := by positivity
    have hlt : 1/((n : ℝ)+1) < e-E := (div_lt_iff₀ (by positivity)).mpr
      (by have h := (div_lt_iff₀ (sub_pos.mpr (lt_of_not_ge he))).mp hN
          nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)+1-N by linarith)
            (show 0 ≤ e-E by linarith [lt_of_not_ge he])])
    unfold cutoff smoothCountCutoff
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith)), sub_self]

private theorem smooth_count_tendsto (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (E : ℝ) :
    Tendsto (fun n => siteMeanReal (cfc (cutoff E n) H)) atTop (𝓝 (integratedCount H E)) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := siteEnergyMeasure H hH)
    (fun _ => (1 : ℝ)) (fun n => (cutoff_smooth E n).continuous.aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (cutoff_bound E n))
    (Eventually.of_forall (cutoff_tendsto E))
  rw [integratedCount_eq_siteCDF H hH]
  simpa only [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply_univ,
    integral_siteEnergyMeasure_continuous H hH _ (cutoff_smooth E _).continuous] using ht

/-- The closed CDF is antitone in the operator in Loewner order.
The cutoff limit allows atoms, including at the test energy. -/
theorem integratedCount_antitone (α : ℝ) {H K : PlaneOperator}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K)
    (hm : H ∈ magneticAlgebra α) (hk : K ∈ magneticAlgebra α) (hHK : H ≤ K) (E : ℝ) :
    integratedCount K E ≤ integratedCount H E := by
  let A : magneticAlgebra α := ⟨H,hm⟩
  let B : magneticAlgebra α := ⟨K-H,(magneticAlgebra α).sub_mem hk hm⟩
  have hBA : A+B = ⟨K,hk⟩ := Subtype.ext (by change H + (K-H) = K; abel)
  have hA : IsSelfAdjoint A := Subtype.ext hH
  have hAB : IsSelfAdjoint (A+B) := by
    rw [hBA]
    exact Subtype.ext hK
  apply le_of_tendsto_of_tendsto (smooth_count_tendsto K hK E)
    (smooth_count_tendsto H hH E)
  filter_upwards with n
  have h := trace_cfc_antitone α A B hA (sub_nonneg.mpr hHK)
    _ (cutoff_smooth E n) (cutoff_anti E n)
  change (originTrace ((cfc _ (A+B) : magneticAlgebra α) : PlaneOperator)).re ≤
    (originTrace ((cfc _ A : magneticAlgebra α) : PlaneOperator)).re at h
  rw [trace_cfc_map α _ hAB _ (cutoff_smooth E n).continuous,
    trace_cfc_map α _ hA _ (cutoff_smooth E n).continuous, hBA] at h
  simpa only [originTrace_eq_inner, siteMeanReal, LinearMap.coe_mk, AddHom.coe_mk, A] using h

private theorem scalar_selfAdjoint (d : ℝ) :
    IsSelfAdjoint (algebraMap ℝ PlaneOperator d) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (IsSelfAdjoint.all d).smul (by simp [isSelfAdjoint_iff] : IsSelfAdjoint (1 : PlaneOperator))

private theorem integratedCount_shift (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (d E : ℝ) :
    integratedCount (H+algebraMap ℝ PlaneOperator d) E = integratedCount H (E-d) := by
  have hs : IsSelfAdjoint (H+algebraMap ℝ PlaneOperator d) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hH,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (scalar_selfAdjoint d)]
  apply tendsto_nhds_unique (smooth_count_tendsto _ hs E)
  refine (smooth_count_tendsto H hH (E-d)).congr fun n => ?_
  congr 1
  have ha : cfc (fun e : ℝ => e+d) H = H+algebraMap ℝ PlaneOperator d := by
    have h1 := cfc_add_const d (id : ℝ → ℝ) H (hf := continuous_id.continuousOn) (ha := hH)
    rw [cfc_id ℝ H hH] at h1
    exact h1
  rw [← ha, ← cfc_comp _ _ H hH (hf := by fun_prop)
    (hg := (cutoff_smooth E n).continuous.continuousOn)]
  apply cfc_congr
  intro e _
  unfold cutoff smoothCountCutoff
  congr 3
  ring

set_option maxHeartbeats 900000 in
/-- The one-sided norm-shift inequality for the closed integrated count,
proved by the smoothed trace order and a scalar energy shift. -/
theorem count_le_norm_shift_of_trace (α : ℝ) {U V : PlaneOperator} (hU : IsSelfAdjoint U) (hV : IsSelfAdjoint V)
    (hu : U ∈ magneticAlgebra α) (hv : V ∈ magneticAlgebra α) (E : ℝ) :
    integratedCount U E ≤ integratedCount V (E+‖V-U‖) := by
  let w := ‖V-U‖
  let W := V+algebraMap ℝ PlaneOperator (-w)
  have hW : IsSelfAdjoint W := by
    change IsSelfAdjoint (V+algebraMap ℝ PlaneOperator (-w))
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hV,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (scalar_selfAdjoint (-w))]
  have hw : W ∈ magneticAlgebra α := by
    apply (magneticAlgebra α).add_mem hv
    change algebraMap ℂ PlaneOperator ((-w : ℝ) : ℂ) ∈ magneticAlgebra α
    exact (magneticAlgebra α).algebraMap_mem _
  have hle : W ≤ U := by
    have ht := (hV.sub hU).le_algebraMap_norm_self
    dsimp [W,w]
    rw [map_neg, ← sub_eq_add_neg, sub_le_iff_le_add]
    rw [sub_le_iff_le_add, add_comm] at ht
    exact ht
  have hc := integratedCount_antitone α hW hU hw hu hle E
  change integratedCount U E ≤ integratedCount (V+algebraMap ℝ PlaneOperator (-w)) E at hc
  rw [integratedCount_shift V hV (-w) E, sub_neg_eq_add] at hc
  exact hc

/-- The printed two-sided closed CDF sandwich. -/
theorem count_norm_sandwich_of_trace (α : ℝ) {H K : PlaneOperator}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K)
    (hm : H ∈ magneticAlgebra α) (hk : K ∈ magneticAlgebra α) (E : ℝ) :
    integratedCount K (E-‖K-H‖) ≤ integratedCount H E ∧
      integratedCount H E ≤ integratedCount K (E+‖K-H‖) := by
  refine ⟨?_, count_le_norm_shift_of_trace α hH hK hm hk E⟩
  have h := count_le_norm_shift_of_trace α hK hH hk hm (E-‖K-H‖)
  rwa [norm_sub_rev H K, sub_add_cancel] at h

set_option maxHeartbeats 900000 in
/-- At fixed flux, a norm perturbation shifts either closed-count quantile
by at most its size. No gap or absence of atoms is assumed. -/
theorem edges_lipschitz_of_trace (α : ℝ) {H K : PlaneOperator}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K)
    (hm : H ∈ magneticAlgebra α) (hk : K ∈ magneticAlgebra α)
    {N : ℝ} (hN₀ : 0 < N) (hN₁ : N < 1) :
    |leftEdge H N-leftEdge K N| ≤ ‖K-H‖ ∧
      |rightEdge H N-rightEdge K N| ≤ ‖K-H‖ := by
  refine edges_shift_bound_of_count_comparison hH hK hN₀ hN₁
    (fun E => (count_norm_sandwich_of_trace α hH hK hm hk E).2) ?_
  intro E
  simpa only [norm_sub_rev K H] using
    (count_norm_sandwich_of_trace α hK hH hk hm E).2

/-- Both quantiles are Lipschitz in the four hopping strengths with the
constant in the Appendix. -/
theorem hopping_edges_lipschitz (α : ℝ) (t u : Hoppings)
    {N : ℝ} (hN₀ : 0 < N) (hN₁ : N < 1) :
    let H := hamiltonian α t
    let K := hamiltonian α u
    let d := 2*(|u.east-t.east|+|u.north-t.north|+
      |u.southeast-t.southeast|+|u.northeast-t.northeast|)
    |leftEdge H N-leftEdge K N| ≤ d ∧ |rightEdge H N-rightEdge K N| ≤ d := by
  dsimp only
  let v : Hoppings := ⟨u.east-t.east,u.north-t.north,u.southeast-t.southeast,u.northeast-t.northeast⟩
  have hp (r z : ℝ) (j : Site) : pairedHop α (r-z) j =
      pairedHop α r j-pairedHop α z j := by
    unfold pairedHop
    rw [Complex.ofReal_sub]
    exact sub_smul (r : ℂ) (z : ℂ) (magneticHop α j + star (magneticHop α j) : PlaneOperator)
  have hsub : hamiltonian α u-hamiltonian α t = hamiltonian α v := by
    unfold hamiltonian
    dsimp only [v]
    simp only [hp]
    abel
  have hnorm := hamiltonian_norm_le_fluxUniform α v
  rw [← hsub] at hnorm
  have hnorm' : ‖hamiltonian α u-hamiltonian α t‖ ≤
      2*(|u.east-t.east|+|u.north-t.north|+
        |u.southeast-t.southeast|+|u.northeast-t.northeast|) := by
    simpa only [fluxUniformNormBound, v, mul_add] using hnorm
  obtain ⟨hl,hr⟩ := edges_lipschitz_of_trace α
    (hamiltonian_selfAdjoint α t) (hamiltonian_selfAdjoint α u)
    (hamiltonian_mem_magneticAlgebra α t) (hamiltonian_mem_magneticAlgebra α u) hN₀ hN₁
  exact ⟨hl.trans hnorm',hr.trans hnorm'⟩

end ExtendedHarper
