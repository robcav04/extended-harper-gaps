import ExtendedHarper.BorelApprox
import ExtendedHarper.BorelStrong
import ExtendedHarper.IntervalSpectralProjection

/-! Strong limits of the continuous calculus along bounded approximations of a Borel
function. -/

noncomputable section

namespace ExtendedHarper

open Set Filter Topology MeasureTheory
open scoped CompactlySupported ContinuousFunctionalCalculus

theorem borel_squareDiff_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (M N : ℝ)
    (hb : ∀ x, |f x| ≤ M) (hc : ∀ x, |g x| ≤ N) :
    Integrable (fun x => (f x-g x)^2) μ := by
  apply Integrable.of_bound ((hf.sub hg).pow_const 2).aestronglyMeasurable ((M+N)^2)
  exact ae_of_all _ fun x => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (by simpa using hb x) (by simpa using hc x))) _

/-- Control of the difference of two functional-calculus origin
columns by their separate distances to the same Borel function. -/
theorem borel_mixed_column_bound (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (f : spectrum ℝ H → ℝ) (hf : Measurable f)
    (g k : C(spectrum ℝ H,ℝ)) (M N P : ℝ)
    (hfb : ∀ x, |f x| ≤ M) (hgb : ∀ x, |g x| ≤ N) (hkb : ∀ x, |k x| ≤ P) :
    ‖cfcHom hH g origin - cfcHom hH k origin‖^2 ≤
      2*(∫ x, (f x-g x)^2 ∂siteMeasure H hH)+
      2*(∫ x, (f x-k x)^2 ∂siteMeasure H hH) := by
  let μ := siteMeasure H hH
  have he : cfcHom hH g origin-cfcHom hH k origin = cfcHom hH (g-k) origin := by
    rw [map_sub]
    rfl
  rw [he, borel_cfc_origin_sq]
  have hinG := borel_squareDiff_integrable μ hf g.continuous.measurable M N hfb hgb
  have hinK := borel_squareDiff_integrable μ hf k.continuous.measurable M P hfb hkb
  have hleft := borel_squareDiff_integrable μ g.continuous.measurable
    k.continuous.measurable N P hgb hkb
  have hf' : (∫ x, ((g-k) x)^2 ∂μ) ≤ ∫ x, (2*(f x-g x)^2+2*(f x-k x)^2) ∂μ := by
    apply integral_mono hleft ((hinG.const_mul 2).add (hinK.const_mul 2))
    intro x
    change (g x-k x)^2 ≤ 2*(f x-g x)^2+2*(f x-k x)^2
    nlinarith [sq_nonneg (f x - g x + (f x - k x))]
  refine hf'.trans ?_
  rw [integral_add (hinG.const_mul 2) (hinK.const_mul 2), integral_const_mul, integral_const_mul]

/-- The bounded Borel operator is obtained as a strong operator limit
of a common-norm bounded family of continuous functions of H.
The sequence also converges to the prescribed Borel function in site L². -/
theorem borel_exists_approximation (α : ℝ) (t : Hoppings)
    (f : spectrum ℝ (hamiltonian α t) → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M) :
    ∃ (g : ℕ → C(spectrum ℝ (hamiltonian α t), ℝ)) (B : PlaneOperator),
      (∀ n x, |g n x| ≤ M) ∧
      (∀ n, (∫ x, (f x-g n x)^2 ∂siteMeasure (hamiltonian α t)
        (hamiltonian_selfAdjoint α t)) ≤ (1/2 : ℝ)^n) ∧
      ‖B‖ ≤ M ∧
      (∀ v : Plane, Tendsto (fun n => cfcHom (hamiltonian_selfAdjoint α t) (g n) v)
        atTop (𝓝 (B v))) ∧
      (∀ p : Site, Commute B (magneticHop (-α) (-p))) := by
  let H := hamiltonian α t
  let hH : IsSelfAdjoint H := hamiltonian_selfAdjoint α t
  let μ := siteMeasure H hH
  have hseq (n : ℕ) := borel_continuous_approx μ f hf M hM hfb
    ((1/2 : ℝ)^n) (by positivity)
  choose g hb hg using hseq
  let A (n : ℕ) : PlaneOperator := cfcHom hH (g n)
  have hA (n : ℕ) : ‖A n‖ ≤ M := by
    change ‖cfcHom hH (g n)‖ ≤ M
    calc
      ‖cfcHom hH (g n)‖ = ‖g n‖ := norm_cfcHom H (g n) hH
      _ ≤ M := (ContinuousMap.norm_le _ hM).2 (fun x => by simpa using hb n x)
  have hclose (n m : ℕ) : ‖A n origin-A m origin‖^2 ≤
      2*(1/2 : ℝ)^n+2*(1/2 : ℝ)^m := by
    have hh := borel_mixed_column_bound H hH f hf (g n) (g m)
      M M M hfb (hb n) (hb m)
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (hg n) (by norm_num))
      (mul_le_mul_of_nonneg_left (hg m) (by norm_num)))
  have h0 : CauchySeq (fun n => A n origin) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (ht.eventually_lt_const (show 0 < ε^2/4 by positivity))
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hnm := hclose n m
    nlinarith [hN n hn,hN m hm]
  obtain ⟨B,hB,hstrong,hcomm⟩ := borel_cfc_strong_limit α t g M hM hA h0
  exact ⟨g,B,hb,hg,hB,hstrong,hcomm⟩

end ExtendedHarper

