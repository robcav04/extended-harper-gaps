import ExtendedHarper.ForwardResponse
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The scalar subtraction estimate used for the signed splitting in
§3.2, keeping the even and odd roots in the manuscript's order. -/

noncomputable section

namespace ExtendedHarper

/-- Subtracting the even and odd equations absorbs the small energy
slope of the common diagonal entry. The error bound retains the
signed leading term, even when either energy ordering changes. -/
theorem standingWave_signed_split_estimate (s A Ef Eg af ag bf bg K B : ℝ) (h : ℕ)
    (hs : |s| ≤ 1) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hsmall : K*|s|^2 ≤ 1/2)
    (hef : Ef = af + bf) (heg : Eg = ag - bg)
    (ha : |af-ag| ≤ K*|s|^2*|Ef-Eg|)
    (hbf : |bf-A*s^h| ≤ B*|s|^(h+2))
    (hbg : |bg-A*s^h| ≤ B*|s|^(h+2)) :
    |(Ef-Eg)-2*A*s^h| ≤ (2*K*(2*|A|+2*B)+2*B)*|s|^(h+2) := by
  let Δ := Ef-Eg
  have hp : |s|^2 ≤ 1 := by nlinarith [abs_nonneg s]
  have hr : |s|^(h+2) ≤ |s|^h := by
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) hp
  have hbf' : |bf| ≤ (|A|+B)*|s|^h := by
    have hf := abs_add_le (bf-A*s^h) (A*s^h)
    rw [sub_add_cancel, abs_mul, abs_pow] at hf
    have hc := mul_le_mul_of_nonneg_left hr hB
    rw [add_mul]
    linarith only [hf,hbf,hc]
  have hbg' : |bg| ≤ (|A|+B)*|s|^h := by
    have hf := abs_add_le (bg-A*s^h) (A*s^h)
    rw [sub_add_cancel, abs_mul, abs_pow] at hf
    have hc := mul_le_mul_of_nonneg_left hr hB
    rw [add_mul]
    linarith only [hf,hbg,hc]
  have hdiff : Δ = (af-ag)+bf+bg := by dsimp [Δ]; linarith only [hef,heg]
  have hΔ : |Δ| ≤ 2*(2*|A|+2*B)*|s|^h := by
    have ht := (abs_add_le ((af-ag)+bf) bg).trans
      (add_le_add_left (abs_add_le (af-ag) bf) _)
    rw [← hdiff] at ht
    have h' : |af-ag| ≤ (1/2)*|Δ| :=
      ha.trans (mul_le_mul_of_nonneg_right hsmall (abs_nonneg _))
    ring_nf at hbf' hbg' ⊢
    linarith only [ht,h',hbf',hbg']
  have hda : |af-ag| ≤ (2*K*(2*|A|+2*B))*|s|^(h+2) :=
    calc
      _ ≤ K*|s|^2*|Δ| := ha
      _ ≤ K*|s|^2*(2*(2*|A|+2*B)*|s|^h) :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
      _ = _ := by rw [pow_add]; ring
  change |Δ-2*A*s^h| ≤ _
  rw [show Δ-2*A*s^h = (af-ag)+(bf-A*s^h)+(bg-A*s^h) by linarith only [hdiff]]
  have ht := (abs_add_le ((af-ag)+(bf-A*s^h)) (bg-A*s^h)).trans
    (add_le_add_left (abs_add_le (af-ag) (bf-A*s^h)) _)
  rw [add_mul]
  linarith only [ht,hda,hbf,hbg]

#print axioms standingWave_signed_split_estimate


section AnalyticRoots

open Filter Topology
open scoped ContDiff

/-- The manuscript's implicit equation, with restoring parameter first
and energy second so the nonzero partial derivative is in energy. -/
def standingWaveEquation (w : ℝ) (R : ℤ) (h : ℕ) (C D x y σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 - pairDiagonal w R h C D x y p.2 p.1 -
    σ * pairCrossing w R h C D x y p.2 p.1

private theorem standingWaveEquation_analyticAt (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y σ : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    AnalyticAt ℝ (standingWaveEquation w R h C D x y σ) (0,rowFreeEnergy w R h C 0) := by
  dsimp only
  let w := Real.pi*α
  let u : ℝ × ℝ := (0,rowFreeEnergy w R h C 0)
  let sw : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have he (i j : Fin 2) : AnalyticAt ℝ
      (fun p : ℝ × ℝ => (effectiveResonantBlock w R h C D x y p.2 p.1 i j).re) u := by
    have hentry : AnalyticAt ℝ
        (fun p : ℝ × ℝ => effectiveResonantBlock w R h C D x y p.1 p.2 i j) (sw u) :=
      effectiveResonantBlock_entry_analyticAt α hα R h C D x y hC i j
    have hcomp := hentry.comp (sw.analyticAt u)
    exact (Complex.reCLM.analyticAt _).comp hcomp
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt u).sub (he 0 0) |>.sub
    (analyticAt_const.mul (he 0 1))

/-- Scalar analytic implicit function, with the derivative normalized
to one in energy. -/
private theorem analytic_scalar_implicit (f : ℝ × ℝ → ℝ) (E₀ : ℝ)
    (han : AnalyticAt ℝ f (0,E₀)) (h0 : f (0,E₀)=0)
    (hderiv : HasDerivAt (fun E => f (0,E)) 1 E₀) :
    ∃ e : ℝ → ℝ, e 0 = E₀ ∧ AnalyticAt ℝ e 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), f (s,e s) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0,E₀), f p = 0 ↔ e p.1 = p.2) := by
  have hfd : HasFDerivAt f (fderiv ℝ f (0,E₀)) (0,E₀) := han.differentiableAt.hasFDerivAt
  let r : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hpart₁ : HasFDerivAt (fun E => f (0,E)) ((fderiv ℝ f (0,E₀)).comp r) E₀ :=
    hfd.comp E₀ r.hasFDerivAt
  have hpart₂ : HasFDerivAt (fun E => f (0,E)) (ContinuousLinearMap.id ℝ ℝ) E₀ := by
    have hid : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hf := hderiv.hasFDerivAt
    rw [hid] at hf
    exact hf
  have hi : (fderiv ℝ f (0,E₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    change (fderiv ℝ f (0,E₀) ∘L r).IsInvertible
    rw [hpart₁.unique hpart₂]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  have hcd : ContDiffAt ℝ ω f (0,E₀) := han.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let e := hcd.implicitFunction hn hi
  refine ⟨e, hcd.implicitFunction_apply_self hn hi,
    (hcd.contDiffAt_implicitFunction hn hi).analyticAt, ?_, ?_⟩
  · simpa only [h0] using hcd.eventually_apply_implicitFunction hn hi
  · simpa only [h0] using hcd.eventually_apply_eq_iff_implicitFunction hn hi

/-- Real-analytic implicit-function theorem applied to the actual
paired equations. At σ=1 this gives the even energy; at σ=-1, the odd
energy. The local solution is unique near the base point. -/
theorem standingWave_tuned_energy (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y σ : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ e : ℝ → ℝ, e 0 = E₀ ∧ AnalyticAt ℝ e 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), standingWaveEquation w R h C D x y σ (s,e s) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0,E₀), standingWaveEquation w R h C D x y σ p = 0 ↔ e p.1 = p.2) := by
  dsimp only
  apply analytic_scalar_implicit _ _ (standingWaveEquation_analyticAt α hα R h C D x y σ hC)
  · simp [standingWaveEquation, pairDiagonal_at_zero _ R h hh,
      pairCrossing_at_zero _ R h hh]
  · exact pair_equation_energy_derivative_at_zero _ R h hh C D x y _ σ

#print axioms standingWave_tuned_energy

end AnalyticRoots

end ExtendedHarper
