import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Topology.Algebra.Module.Cardinality
import ExtendedHarper.FiniteSquareMoments
import ExtendedHarper.FermiProjection
import ExtendedHarper.GapEdges
import ExtendedHarper.PolynomialApprox

/-! The large-square limit of Appendix A.3: the normalised eigenvalue counting measures
of finite squares converge weakly to the site spectral probability. Pass from power
moments to continuous tests by polynomial approximation on a common interval, then to
the closed counts at continuity points. The power moments come from the closed-walk
comparison in `FiniteSquare`: only a walk leaving the square loses its contribution. -/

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

end ExtendedHarper
