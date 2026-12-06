import ExtendedHarper.JacobiPhase

/-! Squared norms of the transverse Fourier rows are phase integrals
of the longitudinal squared norms. -/

noncomputable section

namespace ExtendedHarper
open MeasureTheory Filter Set
open scoped ENNReal NNReal

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem phaseFibre_sq (f : PhaseFibre) :
    ∫⁻ φ, ‖f φ‖ₑ ^ 2 ∂μ₀ = (‖f‖ₑ)^2 := by
  have h := lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := ⇑f) (μ := μ₀)
    (show (0 : ℝ) < 2 by norm_num)
  have he : eLpNorm (⇑f) 2 μ₀ = eLpNorm' (⇑f) 2 μ₀ := by
    simpa only [ENNReal.toReal_ofNat] using
      eLpNorm_eq_eLpNorm' (f := ⇑f) (μ := μ₀)
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (Lp.aestronglyMeasurable f)
  rw [← he] at h
  simpa only [Lp.enorm_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast] using h

theorem lp_sq_eq_tsum_enorm {ι F : Type*} [NormedAddCommGroup F]
    (u : lp (fun _ : ι => F) 2) : ‖u‖ₑ ^ 2 = ∑' j, ‖u j‖ₑ ^ 2 := by
  have hs : Summable (fun j => ‖u j‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have h : ‖u‖ ^ 2 = ∑' j, ‖u j‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
  have hc (v : F) : ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← show ENNReal.ofReal (‖u‖ ^ 2) = ‖u‖ₑ ^ 2 by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm], h,
    ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
  simp_rw [hc]

/-- Tonelli's version of the same norm identity, so that extension by
density is not needed when applying a uniform row estimate. -/
theorem fourierRows_sq_eq_lintegral (u : FourierRows) :
    ‖u‖ₑ ^ 2 = ∫⁻ φ, ∑' j, ‖u j φ‖ₑ ^ 2 ∂μ₀ := by
  rw [lintegral_tsum (fun j => (Lp.aestronglyMeasurable (u j)).enorm.pow_const _),
    lp_sq_eq_tsum_enorm]
  simp_rw [phaseFibre_sq]

/-- Almost every phase of a Fourier vector is itself an ℓ² row. -/
theorem fourierRows_ae_mem (u : FourierRows) :
    ∀ᵐ φ ∂μ₀, Memℓp (fun j => u j φ) 2 := by
  have hm : AEMeasurable (fun φ => ∑' j, ‖u j φ‖ₑ ^ 2) μ₀ :=
    AEMeasurable.tsum (fun j => (Lp.aestronglyMeasurable (u j)).enorm.pow_const _)
  have ht : (∫⁻ φ, ∑' j, ‖u j φ‖ₑ ^ 2 ∂μ₀) ≠ ⊤ := by
    rw [← fourierRows_sq_eq_lintegral]
    simp
  filter_upwards [ae_lt_top' hm ht] with φ hφ
  apply memℓp_gen' (C := (∑' j, ‖u j φ‖ₑ ^ 2).toReal)
  intro s
  have hsum : ∑ j ∈ s, ‖u j φ‖ₑ ^ 2 ≤ ∑' j, ‖u j φ‖ₑ ^ 2 :=
    ENNReal.sum_le_tsum s
  have he := ENNReal.toReal_mono hφ.ne hsum
  simpa [ENNReal.toReal_sum, ENNReal.toReal_pow, Real.rpow_two] using he

#print axioms fourierRows_sq_eq_lintegral

end ExtendedHarper
