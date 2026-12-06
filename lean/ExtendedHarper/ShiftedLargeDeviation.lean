import ExtendedHarper.FejerDeviationScales
import ExtendedHarper.TransferInverseBound

/-! The large-deviation estimate for the actual noncut, complexified
transfer product, with a single reduced rational approximant. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def shiftedFiniteOperatorLog (C D x y s α γ : ℝ) (z : ℂ) (N : ℕ) (φ : PhaseCircle) : ℝ :=
  determinantNormalizedLog
    (jacobiCocycleProduct (shiftedCircleTransfer C D x y s α γ z)
      (longitudinalRotation α 1) N φ) N

theorem normalizedOperatorLog_integrable {A : JacobiCocycle} {ω : PhaseCircle}
    (hA : Continuous A) (hd : ∀ φ, (A φ).det ≠ 0) (N : ℕ) :
    Integrable (fun φ => determinantNormalizedLog (jacobiCocycleProduct A ω N φ) N) μ₀ := by
  have he (i j : Fin 2) : Continuous (fun φ => A φ i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hdet : Continuous (fun φ => (A φ).det) := by
    simp only [Matrix.det_fin_two]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ :=
    (hdet.norm.log (fun φ => norm_ne_zero_iff.mpr (hd φ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let P := jacobiCocycleProduct A ω N
  have hp : Integrable (fun φ => Real.log ‖P φ‖) μ₀ :=
    jacobiCocycleProduct_log_norm_integrable _ _ hA (Eventually.of_forall hd) hi N
  have hp₁ : Integrable (fun φ => Real.log ‖(P φ).det‖) μ₀ :=
    (jacobiCocycleProduct_log_det_mean _ _ (Eventually.of_forall hd) hi N).1
  exact (hp.sub (hp₁.div_const 2)).div_const N

theorem integral_diff_bound_probability {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {e : ℝ} (h : ∀ x, |f x-g x| ≤ e) :
    |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)| ≤ e := by
  rw [← integral_sub hf hg]
  have hn := norm_integral_le_integral_norm (μ := μ) (fun x => f x-g x)
  exact (by simpa only [Real.norm_eq_abs] using hn : |∫ x, f x-g x ∂μ| ≤ ∫ x, |f x-g x| ∂μ).trans
    ((integral_mono (hf.sub hg).abs (integrable_const _) h).trans_eq
      (by simp [integral_const]))

theorem shifted_large_deviation {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < δ → ∀ {K : Set (ℝ × ℂ)}, IsCompact K →
      ∃ H ≥ 8, ∃ c > 0, ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 →
      ∀ {q N : ℕ}, H ≤ (q : ℝ)*κ^2 → H*(q : ℝ) ≤ (N : ℝ)*κ^2 →
      ∀ p ∈ K, ∀ {a : ℤ}, Int.gcd (q : ℤ) a = 1 → |p.1-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2 →
        (μ₀).real {φ | κ ≤ |shiftedFiniteOperatorLog C D x y s p.1 γ p.2 N φ -
            ∫ ψ, shiftedFiniteOperatorLog C D x y s p.1 γ p.2 N ψ ∂μ₀|} ≤
        Real.exp (-c*κ*(q : ℝ)) := by
  obtain ⟨δf,hδf,hf⟩ := shifted_transfer_circle_fourier_bound hC D x y s
  obtain ⟨δv,hδv,hv⟩ := shifted_hilbert_log_variation_uniform hC D x y s
  obtain ⟨δd,hδd,hd⟩ := undivided_noncut_of_imaginary hC D x y s
  refine ⟨min δd (min δf δv),lt_min hδd (lt_min hδf hδv),?_⟩
  intro γ hγ hγδ K hK
  have hd' := hγδ.trans_le (min_le_left _ _)
  have hf' := hγδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hv' := hγδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨F,hFp,hF⟩ := hf γ hγ hf' hK
  obtain ⟨V,hVp,hV⟩ := hv γ hγ hv' hK
  obtain ⟨H,hH,c,hc,he⟩ := finite_scale_fejer_deviation hFp.le hVp.le
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let H' := 4*H+4*Real.log 4
  have hH' : 8 ≤ H' := by dsimp [H']; linarith
  refine ⟨H',hH',c/2,half_pos hc,?_⟩
  intro κ hκ hκ1 q N hq hN p hp a ha hap
  have hq' : (8 : ℝ) ≤ q := by
    have hh : κ^2 ≤ 1 := (pow_le_pow_left₀ hκ.le hκ1 2).trans_eq (one_pow _)
    exact (hH'.trans hq).trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (mul_one _))
  have hq0 : 0 < (q : ℝ) := by linarith
  have hN' : (0 : ℝ) < N := by
    have hh : 0 < H'*(q : ℝ) := mul_pos (by linarith) hq0
    by_contra hbad
    exact (not_le.mpr (hh.trans_le hN)) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hbad) (sq_nonneg _))
  have hN0 : 0 < N := Nat.cast_pos.mp hN'
  have hhq : H ≤ (q : ℝ)*(κ/2)^2 := by dsimp [H'] at hq; nlinarith only [hq,h4]
  have hhN : H*(q : ℝ) ≤ (N : ℝ)*(κ/2)^2 := by
    dsimp [H'] at hN
    nlinarith only [hN,mul_nonneg h4.le hq0.le]
  have herr : 2*(Real.log 4/(N : ℝ)) ≤ κ/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hN']
    have hgain : 4*Real.log 4 ≤ H'*(q : ℝ) := by
      have hle : 4*Real.log 4 ≤ H' := by dsimp [H']; linarith
      exact hle.trans (le_mul_of_one_le_right (by linarith) (by linarith))
    have hk : κ^2 ≤ κ := by nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hκ1)]
    have hg := (hgain.trans hN).trans (mul_le_mul_of_nonneg_left hk hN'.le)
    linarith only [hg,show (N : ℝ)*κ = κ*N by ring]
  let A := shiftedCircleTransfer C D x y s p.1 γ p.2
  let u := shiftedFiniteOperatorLog C D x y s p.1 γ p.2 N
  let v := shiftedFiniteHilbertLog C D x y s p.1 γ p.2 N
  have hAd (φ : PhaseCircle) : (A φ).det ≠ 0 := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
    let t := (r : ℂ)+(γ : ℂ)*Complex.I
    have ht : t.im = γ := by simp [t,Complex.mul_im]
    have hh : A (r : PhaseCircle) = undividedJacobiTransfer C D x y s p.1 p.2 t :=
      shiftedCircleTransfer_repr C D x y s p.1 γ p.2 r
    rw [hh]
    exact hd p.1 p.2 t (by simpa only [ht] using hγ) (by simpa only [ht] using hd')
  have hvc : Continuous v := shiftedFiniteHilbertLog_continuous_noncut C D x y s p.1 γ p.2 N hAd
  have hui : Integrable u μ₀ := normalizedOperatorLog_integrable
    (continuous_shiftedCircleTransfer C D x y s p.1 γ p.2) hAd N
  have hvi : Integrable v μ₀ :=
    hvc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPoint (φ : PhaseCircle) : |v φ-u φ| ≤ Real.log 4/(N : ℝ) := by
    apply determinantNormalizedHilbert_error _ hN0
    intro hh
    exact jacobiCocycleProduct_det_ne_zero A _ hAd N φ (by rw [hh,Matrix.det_zero])
  have hMean := integral_diff_bound_probability hvi hui hPoint
  have hf0 :
      fourierCoeff (fun φ => (v φ : ℂ)) 0 = ((∫ ψ, v ψ ∂μ₀ : ℝ) : ℂ) := by
    simp [fourierCoeff,integral_complex_ofReal]
  have hvar (φ : PhaseCircle) (j : ℤ) :
      ‖(v (φ+j • ((2*Real.pi*p.1 : ℝ) : PhaseCircle)) : ℂ)-(v φ : ℂ)‖ ≤
        V*((j.natAbs : ℝ)+1)/(N : ℝ) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hrot : ((2*Real.pi*p.1 : ℝ) : PhaseCircle) = longitudinalRotation p.1 1 := by
      simp [longitudinalRotation]
    rw [hrot]
    simpa only [v,mul_comm V] using hV p hp N hN0 j φ
  have hfe := he (half_pos hκ) (by linarith : κ/2 ≤ 1) hhq hhN p.1 ha hap
    (fun φ => (v φ : ℂ)) (Complex.continuous_ofReal.comp hvc) (hF p hp N hN0) hvar
  rw [hf0] at hfe
  have hsub : {φ : PhaseCircle | κ ≤ |u φ-∫ ψ, u ψ ∂μ₀|} ⊆
      {φ | κ/2 ≤ ‖(v φ : ℂ)-((∫ ψ, v ψ ∂μ₀ : ℝ) : ℂ)‖} := by
    intro t ht
    change κ ≤ |u t-∫ ψ, u ψ ∂μ₀| at ht
    change κ/2 ≤ ‖(v t : ℂ)-((∫ ψ, v ψ ∂μ₀ : ℝ) : ℂ)‖
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hpoint := hPoint t
    have hh : u t-(∫ ψ, u ψ ∂μ₀) =
       (v t-(∫ ψ, v ψ ∂μ₀)) + ((∫ ψ, v ψ ∂μ₀)-(∫ ψ, u ψ ∂μ₀)) - (v t-u t) := by ring
    rw [hh] at ht
    linarith only [ht,hpoint,hMean,herr,
      abs_sub ((v t-(∫ ψ, v ψ ∂μ₀)) + ((∫ ψ, v ψ ∂μ₀)-(∫ ψ, u ψ ∂μ₀))) (v t-u t),
      abs_add_le (v t-(∫ ψ, v ψ ∂μ₀)) ((∫ ψ, v ψ ∂μ₀)-(∫ ψ, u ψ ∂μ₀))]
  exact (measureReal_mono hsub).trans (hfe.trans_eq (by congr 1; ring))

#print axioms shifted_large_deviation
end ExtendedHarper
