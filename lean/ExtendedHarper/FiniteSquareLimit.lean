import ExtendedHarper.FiniteSquareMoments
import ExtendedHarper.FermiProjection
import ExtendedHarper.GapEdges
import ExtendedHarper.PolynomialApprox
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Topology.Algebra.Module.Cardinality

/-! The finite-volume limit in manuscript §2.1. Pass from power moments
to continuous tests by polynomial approximation on a common interval,
then take the closed counts at continuity thresholds. -/

noncomputable section

namespace ExtendedHarper

open MeasureTheory Set Filter Topology Polynomial
open scoped BigOperators ContinuousFunctionalCalculus ENNReal

local instance limitPlaneRealAlgebra : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator

/-- Normalize the empirical measure on a positive square of side `L+1`. -/
def squareProbability (L : ℕ) {H : PlaneOperator} (hs : IsSelfAdjoint H) : ProbabilityMeasure ℝ := by
  let N := (L+1)^2
  let μ : Measure ℝ := (N : ℝ≥0∞)⁻¹ •
    ∑ i : Fin N, Measure.dirac (squareEigenvalue (L+1) hs i)
  have hN : (N : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by dsimp [N]; positivity)
  refine ⟨μ, ⟨?_⟩⟩
  simp [μ, Measure.finsetSum_apply, ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top N)]

private theorem integral_squareProbability (L : ℕ) {H : PlaneOperator}
    (hs : IsSelfAdjoint H) (f : ℝ → ℝ) :
    ∫ e, f e ∂(squareProbability L hs : Measure ℝ) =
      (∑ i : Fin ((L+1)^2), f (squareEigenvalue (L+1) hs i)) / (((L+1)^2 : ℕ) : ℝ) := by
  change ∫ e, f e ∂((((L+1)^2 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ i : Fin ((L+1)^2), Measure.dirac (squareEigenvalue (L+1) hs i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, smul_eq_mul, ENNReal.toReal_natCast]
  rw [div_eq_inv_mul]

private theorem squareEigenvalue_abs_le (L : ℕ) {H : PlaneOperator} (hs : IsSelfAdjoint H)
    (i : Fin (L^2)) : |squareEigenvalue L hs i| ≤ ‖H‖ := by
  let A := finiteSquareOperator L H
  let hA := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (finiteSquareOperator_selfAdjoint L hs)
  let v := hA.eigenvectorBasis (finrank_squareSpace L) i
  have hv : ‖v‖ = 1 := (hA.eigenvectorBasis (finrank_squareSpace L)).orthonormal.1 i
  have h := A.le_opNorm v
  rw [show A v = (squareEigenvalue L hs i : ℂ) • v from hA.apply_eigenvectorBasis _ i,
    norm_smul, hv, mul_one, mul_one, Complex.norm_real] at h
  exact h.trans (norm_finiteSquareOperator_le L H)

private def energyInterval (H : PlaneOperator) : Set ℝ :=
  let M := ‖H‖ * (1 + ‖(1 : PlaneOperator)‖)
  Icc (-M) M

private theorem squareProb_ae_energyInterval (L : ℕ) {H : PlaneOperator} (hs : IsSelfAdjoint H) :
    ∀ᵐ e ∂(squareProbability L hs : Measure ℝ), e ∈ energyInterval H := by
  rw [ae_iff]
  change (((((L+1)^2 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ i : Fin ((L+1)^2), Measure.dirac (squareEigenvalue (L+1) hs i)) (energyInterval H)ᶜ) = 0
  rw [Measure.smul_apply, Measure.finsetSum_apply _ _ (energyInterval H)ᶜ]
  simp only [smul_eq_mul]
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.dirac_apply]
  have h : squareEigenvalue (L+1) hs i ∈ energyInterval H := by
    apply abs_le.mp
    have h1 := norm_nonneg (1 : PlaneOperator)
    exact (squareEigenvalue_abs_le _ hs i).trans (by nlinarith [norm_nonneg H])
  simp [h]

private theorem site_ae_energyInterval (H : PlaneOperator) (hs : IsSelfAdjoint H) :
    ∀ᵐ e ∂siteEnergyMeasure H hs, e ∈ energyInterval H := by
  rw [siteEnergyMeasure]
  apply (ae_map_iff continuous_subtype_val.aemeasurable
    (show MeasurableSet (energyInterval H) from isClosed_Icc.measurableSet)).2
  exact Eventually.of_forall fun e => by
    apply abs_le.mp
    have h := spectrum.norm_le_norm_mul_of_mem e.property
    rw [Real.norm_eq_abs] at h
    exact h.trans (by nlinarith [norm_nonneg H])

theorem integrable_continuous_of_ae_compact {μ : Measure ℝ} [IsFiniteMeasure μ]
    {S : Set ℝ} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M, hM⟩ := (hS.image hf.norm).bddAbove
  apply (integrable_const M).mono' hf.aestronglyMeasurable
  filter_upwards [hμ] with x hx
  exact hM ⟨x,hx,rfl⟩

theorem integral_dist_le_of_ae_compact {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {S : Set ℝ} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ε : ℝ) (hε : ∀ x ∈ S, ‖f x - g x‖ ≤ ε) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε := by
  rw [dist_eq_norm, ← integral_sub (integrable_continuous_of_ae_compact hS hμ hf)
    (integrable_continuous_of_ae_compact hS hμ hg)]
  have hh : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ ε := by
    filter_upwards [hμ] with x hx
    exact hε x hx
  simpa using norm_integral_le_of_norm_le_const hh

private theorem tendsto_squareProbability_integral_pow (α : ℝ) (t : Hoppings) (k : ℕ) :
    let H := hamiltonian α t
    let hs := hamiltonian_selfAdjoint α t
    Tendsto (fun L : ℕ => ∫ e : ℝ, e^k ∂(squareProbability L hs : Measure ℝ))
      atTop (𝓝 (∫ e : ℝ, e^k ∂siteEnergyMeasure H hs)) := by
  dsimp only
  let H := hamiltonian α t
  let hs := hamiltonian_selfAdjoint α t
  have ht := (tendsto_squareEigenvalue_pow_average α t k).comp
    (tendsto_add_atTop_nat 1)
  have hz := Complex.continuous_re.continuousAt.tendsto.comp ht
  rw [show (∫ e : ℝ, e^k ∂siteEnergyMeasure H hs) = (originTrace (H^k)).re from ?_]
  swap
  · rw [integral_siteEnergyMeasure_continuous H hs (fun e : ℝ => e^k) (by fun_prop),
      cfc_pow_id (R := ℝ) H k hs, originTrace_eq_inner]
    rfl
  convert hz using 1
  ext L
  rw [integral_squareProbability]
  norm_cast

private theorem tendsto_squareProbability_integral_polynomial (α : ℝ) (t : Hoppings) (q : ℝ[X]) :
    let H := hamiltonian α t
    let hs := hamiltonian_selfAdjoint α t
    Tendsto (fun L : ℕ => ∫ e : ℝ, q.eval e ∂(squareProbability L hs : Measure ℝ))
      atTop (𝓝 (∫ e : ℝ, q.eval e ∂siteEnergyMeasure H hs)) := by
  dsimp only
  let H := hamiltonian α t
  let hs := hamiltonian_selfAdjoint α t
  have he {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ energyInterval H) :
      (∫ e, q.eval e ∂μ) = ∑ i ∈ q.support, q.coeff i * (∫ e : ℝ, e^i ∂μ) := by
    have hp : ∀ e : ℝ, q.eval e = ∑ i ∈ q.support, q.coeff i * e^i := fun e => q.eval_eq_sum
    simp_rw [hp]
    rw [integral_finsetSum]
    · simp [integral_const_mul]
    · intro i _
      exact integrable_continuous_of_ae_compact isCompact_Icc hμ
        (continuous_const.mul (continuous_id.pow i))
  change Tendsto (fun L : ℕ => ∫ e : ℝ, q.eval e ∂(squareProbability L hs : Measure ℝ))
    atTop (𝓝 (∫ e : ℝ, q.eval e ∂siteEnergyMeasure H hs))
  rw [he (site_ae_energyInterval H hs)]
  have hL (L : ℕ) := he (squareProb_ae_energyInterval L hs)
  simp_rw [hL]
  exact tendsto_finsetSum _ fun i _ =>
    (tendsto_squareProbability_integral_pow α t i).const_mul _

/-- Weierstrass approximation on a compact interval common to the square
eigenvalues and the plane spectrum gives the continuous-test limit. -/
theorem tendsto_squareProbability_integral (α : ℝ) (t : Hoppings)
    (f : ℝ → ℝ) (hf : Continuous f) :
    let H := hamiltonian α t
    let hs := hamiltonian_selfAdjoint α t
    Tendsto (fun L : ℕ => ∫ e, f e ∂(squareProbability L hs : Measure ℝ))
      atTop (𝓝 (∫ e, f e ∂siteEnergyMeasure H hs)) := by
  dsimp only
  let H := hamiltonian α t
  let hs := hamiltonian_selfAdjoint α t
  let μ := siteEnergyMeasure H hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q,hq⟩ := approximate_on_compact _ isCompact_Icc f hf.continuousOn (ε/3) (by positivity)
  have hp := Metric.tendsto_nhds.mp (tendsto_squareProbability_integral_polynomial α t q)
    (ε/3) (by positivity)
  filter_upwards [hp] with L hL
  have hb := integral_dist_le_of_ae_compact isCompact_Icc (squareProb_ae_energyInterval L hs)
    q.continuous hf (ε/3) (fun x hx => (hq x hx).le)
  have hc := integral_dist_le_of_ae_compact isCompact_Icc (site_ae_energyInterval H hs)
    q.continuous hf (ε/3) (fun x hx => (hq x hx).le)
  have hd := dist_triangle4 (∫ e, f e ∂(squareProbability L hs : Measure ℝ))
    (∫ e, q.eval e ∂(squareProbability L hs : Measure ℝ))
    (∫ e, q.eval e ∂μ) (∫ e, f e ∂μ)
  rw [dist_comm] at hb
  change dist (∫ e, f e ∂(squareProbability L hs : Measure ℝ)) (∫ e, f e ∂μ) < ε
  linarith

#print axioms tendsto_squareProbability_integral


private theorem squareProbability_cdf (L : ℕ) {H : PlaneOperator} (hs : IsSelfAdjoint H)
    (E : ℝ) : (squareProbability L hs : Measure ℝ).real (Iic E) = finiteSquareCount (L+1) hs E := by
  classical
  let N := (L+1)^2
  unfold finiteSquareCount
  change ((((N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (squareEigenvalue (L+1) hs i))
      (Iic E)).toReal) = _
  rw [Measure.smul_apply, Measure.finsetSum_apply _ _ (Iic E), smul_eq_mul]
  simp_rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]
  have hN : (N : ℝ) = ((L : ℝ) + 1)^2 := by simp [N]
  rw [hN, mul_comm]
  simp
  exact Or.inl rfl

theorem tendsto_finiteSquareCount_of_no_atom (α : ℝ) (t : Hoppings) (E : ℝ)
    (hE : siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) {E} = 0) :
    Tendsto (fun L : ℕ => finiteSquareCount (L+1) (hamiltonian_selfAdjoint α t) E)
      atTop (𝓝 (integratedCount (hamiltonian α t) E)) := by
  let H := hamiltonian α t
  let hs := hamiltonian_selfAdjoint α t
  let μ : ProbabilityMeasure ℝ := ⟨siteEnergyMeasure H hs, inferInstance⟩
  have hm : Tendsto (fun L : ℕ => squareProbability L hs) atTop (𝓝 μ) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f =>
      tendsto_squareProbability_integral α t f f.continuous
  have hb : (μ : Measure ℝ) (frontier (Iic E)) = 0 := by
    rw [frontier_Iic]
    exact hE
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hm hb
  have hz := (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure ℝ) (Iic E))).tendsto.comp ht
  change Tendsto (fun L : ℕ => (squareProbability L hs : Measure ℝ).real (Iic E))
    atTop (𝓝 ((siteEnergyMeasure H hs).real (Iic E))) at hz
  simp_rw [squareProbability_cdf] at hz
  change Tendsto (fun L : ℕ => finiteSquareCount (L+1) hs E) atTop (𝓝 (integratedCount H E))
  rw [integratedCount_eq_siteCDF H hs]
  exact hz

private theorem countable_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    {x : ℝ | 0 < μ {x}}.Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion
    (fun x => measurableSet_singleton x) (fun _ _ h => disjoint_singleton.mpr h)

private theorem integratedCount_right_continuous (H : PlaneOperator) (hs : IsSelfAdjoint H) (E : ℝ) :
    ContinuousWithinAt (integratedCount H) (Ici E) E := by
  have h : integratedCount H = ProbabilityTheory.cdf (siteEnergyMeasure H hs) := by
    funext x
    rw [integratedCount_eq_siteCDF H hs, ProbabilityTheory.cdf_eq_real]
  rw [h]
  exact (ProbabilityTheory.cdf (siteEnergyMeasure H hs)).right_continuous E

/-- Pass the shifted finite counts to the plane at atom-free thresholds
and then approach arbitrary thresholds from above, avoiding both shifted
sets of atoms. No continuity at the final threshold is assumed. -/
theorem integratedCount_le_norm_shift (α : ℝ) (t u : Hoppings) (E : ℝ) :
    integratedCount (hamiltonian α t) E ≤
      integratedCount (hamiltonian α u) (E + ‖hamiltonian α t - hamiltonian α u‖) := by
  let H := hamiltonian α t
  let K := hamiltonian α u
  let hs := hamiltonian_selfAdjoint α t
  let hk := hamiltonian_selfAdjoint α u
  let δ := ‖H-K‖
  let A := {x : ℝ | 0 < siteEnergyMeasure H hs {x}}
  let B := {x : ℝ | 0 < siteEnergyMeasure K hk {x}}
  let C := A ∪ (fun x : ℝ => x - δ) '' B
  have hc : C.Countable :=
    (countable_atoms (siteEnergyMeasure H hs)).union
      ((countable_atoms (siteEnergyMeasure K hk)).image _)
  have hd : Dense Cᶜ := hc.dense_compl ℝ
  have hschoose (n : ℕ) : ∃ x ∈ Ioo E (E + 1 / ((n : ℝ)+1)), x ∈ Cᶜ := by
    exact hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr (by
      have h : 0 < 1 / ((n : ℝ)+1) := by positivity
      linarith))
  choose x hx hxc using hschoose
  have hxlim : Tendsto x atTop (𝓝 E) := by
    have ht : Tendsto (fun n : ℕ => E + 1 / ((n : ℝ)+1)) atTop (𝓝 E) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add E
    exact tendsto_const_nhds.squeeze ht (fun n => (hx n).1.le) (fun n => (hx n).2.le)
  have hxR : Tendsto x atTop (𝓝[Ici E] E) := tendsto_nhdsWithin_iff.mpr
    ⟨hxlim, Eventually.of_forall fun n => (hx n).1.le⟩
  have hxδR : Tendsto (fun n => x n + δ) atTop (𝓝[Ici (E+δ)] (E+δ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxlim.add_const _, Eventually.of_forall fun n => by
      change E + δ ≤ x n + δ
      linarith [(hx n).1]⟩
  refine le_of_tendsto_of_tendsto'
    ((integratedCount_right_continuous H hs E).tendsto.comp hxR)
    ((integratedCount_right_continuous K hk (E+δ)).tendsto.comp hxδR) ?_
  intro n
  have hnx : siteEnergyMeasure H hs {x n} = 0 := by
    apply le_antisymm _ bot_le
    exact not_lt.mp (fun h => hxc n (Or.inl h))
  have hny : siteEnergyMeasure K hk {x n + δ} = 0 := by
    apply le_antisymm _ bot_le
    exact not_lt.mp (fun h => hxc n (Or.inr ⟨x n + δ, h, add_sub_cancel_right _ _⟩))
  exact le_of_tendsto_of_tendsto' (tendsto_finiteSquareCount_of_no_atom α t _ hnx)
    (tendsto_finiteSquareCount_of_no_atom α u _ hny)
    (fun L => finiteSquareCount_le_shift (L+1) hs hk (x n))

/-- Conclusion i. of §2.1: both nominal quantile edges are Lipschitz in
operator norm even when they meet. -/
theorem edges_norm_comparison (α : ℝ) (t u : Hoppings) {N : ℝ} (h₀ : 0 < N) (h₁ : N < 1) :
    let H := hamiltonian α t
    let K := hamiltonian α u
    |leftEdge H N - leftEdge K N| ≤ ‖H-K‖ ∧
    |rightEdge H N - rightEdge K N| ≤ ‖H-K‖ := by
  dsimp only
  exact edges_shift_bound_of_count_comparison (hamiltonian_selfAdjoint α t)
    (hamiltonian_selfAdjoint α u) h₀ h₁ (integratedCount_le_norm_shift α t u)
    (fun E => by simpa only [norm_sub_rev (hamiltonian α u) (hamiltonian α t)] using
      integratedCount_le_norm_shift α u t E)

#print axioms edges_norm_comparison


/-- Each edge moves continuously along any norm-continuous path of the
manuscript's hopping Hamiltonians at fixed field. -/
theorem edges_continuous_along_path {X : Type*} [TopologicalSpace X]
    (α : ℝ) (t : X → Hoppings) (ht : Continuous (fun x => hamiltonian α (t x)))
    {N : ℝ} (h₀ : 0 < N) (h₁ : N < 1) :
    Continuous (fun x => leftEdge (hamiltonian α (t x)) N) ∧
      Continuous (fun x => rightEdge (hamiltonian α (t x)) N) := by
  constructor <;> apply continuous_iff_continuousAt.mpr <;> intro x
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_)
      (tendsto_iff_dist_tendsto_zero.mp ht.continuousAt)
    rw [Real.dist_eq, dist_eq_norm]
    exact (edges_norm_comparison α (t y) (t x) h₀ h₁).1
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_)
      (tendsto_iff_dist_tendsto_zero.mp ht.continuousAt)
    rw [Real.dist_eq, dist_eq_norm]
    exact (edges_norm_comparison α (t y) (t x) h₀ h₁).2


/-- Continuous individual hopping strengths give a norm-continuous
Hamiltonian at fixed field. -/
theorem hamiltonian_continuous_of_hoppings {X : Type*} [TopologicalSpace X]
    (α : ℝ) (t : X → Hoppings)
    (ha : Continuous (fun x => (t x).east)) (hb : Continuous (fun x => (t x).north))
    (hc : Continuous (fun x => (t x).southeast)) (hd : Continuous (fun x => (t x).northeast)) :
    Continuous (fun x => hamiltonian α (t x)) := by
  have hpair (f : X → ℝ) (hf : Continuous f) (v : Site) :
      Continuous (fun x => pairedHop α (f x) v) :=
    (Complex.continuous_ofReal.comp hf).smul continuous_const
  exact (((hpair _ ha _).add (hpair _ hb _)).add (hpair _ hc _)).add (hpair _ hd _)

#print axioms edges_continuous_along_path

end ExtendedHarper
