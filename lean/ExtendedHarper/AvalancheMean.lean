import ExtendedHarper.AvalanchePrinciple
import ExtendedHarper.JacobiCocycleEstimates

/-! Integrating the block cancellation on a good phase set yields the
Bourgain–Jitomirskaya finite-scale combination, with the bad-set measure
kept explicit. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1000000

private theorem integral_abs_bound_badSet {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Integrable f μ) {bad : Set X} (hb : MeasurableSet bad)
    {G B : ℝ} (hG : 0 ≤ G)
    (hgood : ∀ x ∉ bad, |f x| ≤ G) (hbad : ∀ x ∈ bad, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ G + μ.real bad * B := by
  have hi := (integrable_const (μ := μ) B).indicator hb
  have hupper : (∫ x, |f x| ∂μ) ≤ ∫ x, G + bad.indicator (fun _ => B) x ∂μ := by
    refine integral_mono hf.abs ((integrable_const _).add hi) ?_
    intro x
    change |f x| ≤ G + bad.indicator (fun _ => B) x
    by_cases hx : x ∈ bad
    · rw [indicator_of_mem hx]
      linarith [hbad x hx]
    · simpa [indicator_of_notMem hx] using hgood x hx
  rw [integral_add (integrable_const _) hi,integral_indicator_const B hb] at hupper
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hupper
  exact (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f :
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ).trans hupper

def avalancheCocycleDefect (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (N m : ℕ) (φ : AddCircle PhasePeriod) : ℝ :=
  Real.log ‖jacobiCocycleProduct A ω ((m+1)*N) φ‖ +
    (∑ k ∈ Finset.range (m-1), Real.log ‖jacobiCocycleProduct A ω N (φ+((k+1)*N) • ω)‖) -
    ∑ k ∈ Finset.range m, Real.log ‖jacobiCocycleProduct A ω (N+N) (φ+(k*N) • ω)‖

private theorem integral_translated_sum (S : Finset ℕ)
    (f : AddCircle PhasePeriod → ℝ) (g : ℕ → AddCircle PhasePeriod)
    (hf : Integrable f μ₀) :
    Integrable (fun φ => ∑ k ∈ S, f (φ+g k)) μ₀ ∧
      (∫ φ, ∑ k ∈ S, f (φ+g k) ∂μ₀) = (S.card : ℝ)*(∫ φ, f φ ∂μ₀) := by
  have hs (k : ℕ) : Integrable (fun φ => f (φ+g k)) μ₀ :=
    (measurePreserving_add_right μ₀ (g k)).integrable_comp_of_integrable hf
  refine ⟨integrable_finsetSum _ (fun k _ => hs k),?_⟩
  rw [integral_finsetSum _ (fun k _ => hs k)]
  calc
    _ = ∑ _k ∈ S, ∫ φ, f φ ∂μ₀ :=
      Finset.sum_congr rfl (fun k _ => integral_add_right_eq_self (μ := μ₀) f (g k))
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

theorem avalancheCocycleDefect_integral (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) (ha : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀) (N m : ℕ) :
    Integrable (avalancheCocycleDefect A ω N m) μ₀ ∧
    (∫ φ, avalancheCocycleDefect A ω N m φ ∂μ₀) =
      jacobiCocycleLogMean A ω ((m+1)*N) +
        ((m-1 : ℕ) : ℝ) * jacobiCocycleLogMean A ω N -
        (m : ℝ) * jacobiCocycleLogMean A ω (N+N) := by
  let f (l : ℕ) (φ : AddCircle PhasePeriod) := Real.log ‖jacobiCocycleProduct A ω l φ‖
  have hf (l : ℕ) : Integrable (f l) μ₀ :=
    jacobiCocycleProduct_log_norm_integrable A ω hc ha hi l
  let g₁ (k : ℕ) := ((k+1)*N) • ω
  let g₂ (k : ℕ) := (k*N) • ω
  let S₁ := Finset.range (m-1)
  let S₂ := Finset.range m
  let F₁ (φ : AddCircle PhasePeriod) := ∑ k ∈ S₁, f N (φ+g₁ k)
  let F₂ (φ : AddCircle PhasePeriod) := ∑ k ∈ S₂, f (N+N) (φ+g₂ k)
  obtain ⟨h₁,e₁⟩ := integral_translated_sum S₁ (f N) g₁ (hf N)
  obtain ⟨h₂,e₂⟩ := integral_translated_sum S₂ (f (N+N)) g₂ (hf (N+N))
  change Integrable (fun φ => f ((m+1)*N) φ + F₁ φ - F₂ φ) μ₀ ∧
    (∫ φ, f ((m+1)*N) φ + F₁ φ - F₂ φ ∂μ₀) = _
  have hF₁ : Integrable F₁ μ₀ := h₁
  have hF₂ : Integrable F₂ μ₀ := h₂
  have he₁ : (∫ φ, F₁ φ ∂μ₀) = (S₁.card : ℝ)*(∫ φ, f N φ ∂μ₀) := e₁
  have he₂ : (∫ φ, F₂ φ ∂μ₀) = (S₂.card : ℝ)*(∫ φ, f (N+N) φ ∂μ₀) := e₂
  have hF := hf ((m+1)*N)
  refine ⟨(hF.add hF₁).sub hF₂,?_⟩
  have he : (∫ φ, f ((m+1)*N) φ + F₁ φ - F₂ φ ∂μ₀) =
      (∫ φ, f ((m+1)*N) φ + F₁ φ ∂μ₀) - ∫ φ, F₂ φ ∂μ₀ := by
    simpa only [Pi.add_apply] using (integral_sub (hF.add hF₁) hF₂)
  rw [he,integral_add hF hF₁,he₁,he₂]
  simp only [S₁,S₂,Finset.card_range,f,jacobiCocycleLogMean]

theorem avalanche_cocycle_mean_estimate (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) (ha : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀)
    (N m : ℕ) {bad : Set (AddCircle PhasePeriod)} (hb : MeasurableSet bad)
    {G B : ℝ} (hG : 0 ≤ G)
    (hgood : ∀ φ ∉ bad, |avalancheCocycleDefect A ω N m φ| ≤ G)
    (hbad : ∀ φ ∈ bad, |avalancheCocycleDefect A ω N m φ| ≤ B) :
    |jacobiCocycleLogMean A ω ((m+1)*N) +
        ((m-1 : ℕ) : ℝ) * jacobiCocycleLogMean A ω N -
        (m : ℝ) * jacobiCocycleLogMean A ω (N+N)| ≤ G+(μ₀).real bad*B := by
  obtain ⟨hInt,hEq⟩ := avalancheCocycleDefect_integral A ω hc ha hi N m
  rw [← hEq]
  exact integral_abs_bound_badSet hInt hb hG hgood hbad

#print axioms avalanche_cocycle_mean_estimate
end ExtendedHarper
