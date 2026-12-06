import ExtendedHarper.ShiftedLargeDeviation
import ExtendedHarper.AvalancheScaleStep

/-! Applying the integrated avalanche step to the physical shifted
transfer family. The modulus normalization is used for products,
not as a replacement for the analytic transfer. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1400000

def shiftedNormalizedCocycle (C D x y s α γ : ℝ) (z : ℂ) : JacobiCocycle :=
  avalancheNormalize ∘ shiftedCircleTransfer C D x y s α γ z

theorem continuous_avalancheNormalize_comp {A : JacobiCocycle}
    (hc : Continuous A) (hn : ∀ φ, (A φ).det ≠ 0) :
    Continuous (avalancheNormalize ∘ A) := by
  have he (i j : Fin 2) : Continuous (fun φ => A φ i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc)
  have hd : Continuous (fun φ => ‖(A φ).det‖) := by
    simp only [Matrix.det_fin_two]
    exact (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).norm
  have hsq : Continuous (fun φ => Real.sqrt ‖(A φ).det‖) := Real.continuous_sqrt.comp hd
  have hi := hsq.inv₀ (fun φ => (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hn φ))).ne')
  exact (Complex.continuous_ofReal.comp hi).smul hc

private theorem norm_avalancheNormalize_le {A : TransferMatrix} {B : ℝ}
    (hB : 1 ≤ B) (hA : ‖A‖ ≤ B) (hdet : B⁻¹ ≤ ‖A.det‖) :
    ‖avalancheNormalize A‖ ≤ B^2 := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hdp : 0 < ‖A.det‖ := (inv_pos.mpr hBp).trans_le hdet
  have h₁ : (B⁻¹)^2 ≤ ‖A.det‖ := by
    have hi : 0 ≤ B⁻¹ := inv_nonneg.mpr hBp.le
    have hh : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
    rw [pow_two]
    exact ((mul_le_mul_of_nonneg_left hh hi).trans_eq (mul_one _)).trans hdet
  have h₂ : B⁻¹ ≤ Real.sqrt ‖A.det‖ :=
    Real.le_sqrt_of_sq_le h₁
  have h₃ := inv_anti₀ (inv_pos.mpr hBp) h₂
  rw [inv_inv] at h₃
  unfold avalancheNormalize
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),pow_two]
  exact mul_le_mul h₃ hA (norm_nonneg _) hBp.le

theorem shiftedOperator_eq_normalized_pointGrowth
    (C D x y s α γ : ℝ) (z : ℂ)
    (hd : ∀ φ, (shiftedCircleTransfer C D x y s α γ z φ).det ≠ 0) (N : ℕ) (φ : PhaseCircle) :
    shiftedFiniteOperatorLog C D x y s α γ z N φ =
      pointGrowth (shiftedNormalizedCocycle C D x y s α γ z) (longitudinalRotation α 1) N φ := by
  unfold shiftedFiniteOperatorLog pointGrowth shiftedNormalizedCocycle determinantNormalizedLog
  rw [← avalancheNormalize_product,
    avalancheNormalize_logNorm _ (jacobiCocycleProduct_det_ne_zero _ _ hd _ _)]

theorem integral_pointGrowth (A : JacobiCocycle) (ω : PhaseCircle) (N : ℕ) :
    (∫ φ, pointGrowth A ω N φ ∂μ₀) = finiteGrowth A ω N := by
  unfold pointGrowth finiteGrowth jacobiCocycleLogMean
  rw [integral_div]

theorem shifted_normalized_large_deviation {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < δ → ∀ {K : Set (ℝ × ℂ)}, IsCompact K →
      ∃ B ≥ 2, ∃ H ≥ 8, ∃ c > 0, ∀ p ∈ K,
        let A := shiftedNormalizedCocycle C D x y s p.1 γ p.2
        let ω := longitudinalRotation p.1 1
        Continuous A ∧ (∀ φ, ‖(A φ).det‖ = 1) ∧ (∀ φ, ‖A φ‖ ≤ B) ∧
        ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 →
        ∀ {q N : ℕ}, H ≤ (q : ℝ)*κ^2 → H*(q : ℝ) ≤ (N : ℝ)*κ^2 →
        ∀ {a : ℤ}, Int.gcd (q : ℤ) a = 1 → |p.1-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2 →
        (μ₀).real (badGrowth A ω N κ) ≤ Real.exp (-c*κ*(q : ℝ)) := by
  obtain ⟨δd,hδd,hd⟩ := undivided_noncut_of_imaginary hC D x y s
  obtain ⟨δl,hδl,hl⟩ := shifted_large_deviation hC D x y s
  refine ⟨min δd δl,lt_min hδd hδl,?_⟩
  intro γ hγ hγδ K hK
  have hγd := hγδ.trans_le (min_le_left _ _)
  have hγl := hγδ.trans_le (min_le_right _ _)
  obtain ⟨H,hH,c,hc,hdev⟩ := hl γ hγ hγl hK
  have hd' (p : ℝ × ℂ) (t : ℂ) (ht : t.im ∈ ({γ} : Set ℝ)) :
      (undividedJacobiTransfer C D x y s p.1 p.2 t).det ≠ 0 := by
    rw [Set.mem_singleton_iff] at ht
    exact hd p.1 p.2 t (by simpa only [ht] using hγ) (by simpa only [ht] using hγd)
  obtain ⟨B,hB,hb⟩ := uniform_single_transfer_bounds C D x y s hK isCompact_singleton
    (fun p _ t ht => hd' p t ht)
  refine ⟨2+B^2,by linarith [sq_nonneg B],H,hH,c,hc,?_⟩
  intro p hp
  let A := shiftedCircleTransfer C D x y s p.1 γ p.2
  have hA (φ : PhaseCircle) : (A φ).det ≠ 0 ∧ ‖A φ‖ ≤ B ∧ B⁻¹ ≤ ‖(A φ).det‖ := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
    let t := (r : ℂ)+(γ : ℂ)*Complex.I
    have ht : t.im ∈ ({γ} : Set ℝ) := by simp [t,Complex.mul_im]
    change (shiftedCircleTransfer C D x y s p.1 γ p.2 (r : PhaseCircle)).det ≠ 0 ∧
      ‖shiftedCircleTransfer C D x y s p.1 γ p.2 (r : PhaseCircle)‖ ≤ B ∧ _
    simp only [A,shiftedCircleTransfer_repr]
    exact ⟨hd' p t ht,hb p hp t ht⟩
  refine ⟨continuous_avalancheNormalize_comp
    (continuous_shiftedCircleTransfer C D x y s p.1 γ p.2) (fun φ => (hA φ).1),
    fun φ => avalancheNormalize_det_norm (A φ) (hA φ).1,
    fun φ => (norm_avalancheNormalize_le hB (hA φ).2.1 (hA φ).2.2).trans (by linarith),?_⟩
  intro κ hκ hκ1 q N hq hN a ha hap
  have hh := hdev hκ hκ1 hq hN p hp ha hap
  simp_rw [shiftedOperator_eq_normalized_pointGrowth C D x y s p.1 γ p.2
    (fun φ => (hA φ).1) N,integral_pointGrowth] at hh
  exact hh

#print axioms shifted_normalized_large_deviation
end ExtendedHarper
