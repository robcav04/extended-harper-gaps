import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Real.Sqrt
import ExtendedHarper.HarmonicSchur
import ExtendedHarper.SpectralTrial

/-! Local two-mode estimates near the free crossing. The competing errors are bounded
separately on the inner and outer momentum scales. -/

noncomputable section

namespace ExtendedHarper

open scoped Matrix

section SpectralComparison

open Set

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The continuous spectral calculus gives a lower bound on every residual
at a real energy, with the sharp attained distance to the spectrum. -/
theorem nearest_spectral_lower [Nontrivial (F →L[ℂ] F)]
    (J : F →L[ℂ] F) (hJ : IsSelfAdjoint J) (E : ℝ) :
    ∃ z ∈ spectrum ℝ J, ∀ u : F,
      |E - z| * ‖u‖ ≤ ‖J u - (E : ℂ) • u‖ := by
  have hS : IsCompact (spectrum ℝ J) := ContinuousFunctionalCalculus.isCompact_spectrum J
  have hN : (spectrum ℝ J).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty J hJ
  have hcont : Continuous (fun x : ℝ => |E-x|) := continuous_abs.comp (continuous_const.sub continuous_id)
  obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn hN hcont.continuousOn
  refine ⟨z,hz,?_⟩
  let d := |E-z|
  by_cases hd : d = 0
  · intro u
    change d*‖u‖ ≤ _
    rw [hd,zero_mul]
    exact norm_nonneg _
  have hd' : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
  let f := fun x : ℝ => E-x
  have hf : ContinuousOn f (spectrum ℝ J) := (continuous_const.sub continuous_id).continuousOn
  have hf₀ (x : ℝ) (hx : x ∈ spectrum ℝ J) : f x ≠ 0 := by
    intro hz
    have h := hmin hx
    change d ≤ |E-x| at h
    change E-x = 0 at hz
    rw [hz,abs_zero] at h
    exact (not_le_of_gt hd') h
  let B := cfcUnits f J hf₀ hf hJ
  have hB : ‖(↑B⁻¹ : (F →L[ℂ] F))‖ ≤ d⁻¹ := by
    change ‖cfc (fun x => (f x)⁻¹) J‖ ≤ _
    apply norm_cfc_le (inv_nonneg.mpr hd'.le)
    intro x hx
    rw [Real.norm_eq_abs,abs_inv]
    exact inv_anti₀ hd' (hmin hx)
  have hEq : (B : (F →L[ℂ] F)) = algebraMap ℝ (F →L[ℂ] F) E - J := by
    change cfc (fun x : ℝ => E-x) J = _
    rw [cfc_sub (fun _ : ℝ => E) (fun x : ℝ => x) J,
      cfc_const E J hJ,cfc_id' ℝ J hJ]
  intro u
  have he : (B : (F →L[ℂ] F)) u = -(J u-(E : ℂ) • u) := by
    rw [hEq]
    change (E : ℂ) • u - J u = _
    exact (neg_sub _ _).symm
  have hh : ‖u‖ ≤ d⁻¹*‖J u-(E : ℂ) • u‖ := by
    have hu := (↑B⁻¹ : (F →L[ℂ] F)).le_opNorm ((B : (F →L[ℂ] F)) u)
    have hi : (↑B⁻¹ : (F →L[ℂ] F)) ((B : (F →L[ℂ] F)) u) = u := by
      change ((↑B⁻¹ : (F →L[ℂ] F)) * ↑B) u = u
      simp
    rw [hi] at hu
    rw [← norm_neg (J u-(E : ℂ) • u),← he]
    exact hu.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  calc
    d*‖u‖ ≤ d*(d⁻¹*‖J u-(E : ℂ) • u‖) := mul_le_mul_of_nonneg_left hh hd'.le
    _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]

/-- Nearby bounded self-adjoint operators have spectra within their norm
distance. For the Fourier-arc comparison these are the reattached and
separated operators, respectively. Exchange A and B for the other direction. -/
theorem spectral_proximity_of_norm_sub [Nontrivial (F →L[ℂ] F)]
    (A B : F →L[ℂ] F) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (E : ℝ) (hE : E ∈ spectrum ℝ A) :
    ∃ z ∈ spectrum ℝ B, |E - z| ≤ ‖A - B‖ := by
  obtain ⟨z, hz, hlow⟩ := nearest_spectral_lower B hB E
  refine ⟨z, hz, ?_⟩
  by_contra! hlt
  let T : F →L[ℂ] F := algebraMap ℝ (F →L[ℂ] F) E - A
  have hT : IsSelfAdjoint T := (IsSelfAdjoint.algebraMap (F →L[ℂ] F) (show IsSelfAdjoint E from by simp [IsSelfAdjoint])).sub hA
  have hnon : ¬ IsUnit T := by simpa [T, spectrum.mem_iff] using hE
  obtain ⟨u, hu, hr⟩ := exists_small_residual T hT hnon _ (sub_pos.mpr hlt)
  have hr' : ‖A u - (E : ℂ) • u‖ < |E - z| - ‖A - B‖ := by
    change ‖(E : ℂ) • u - A u‖ < _ at hr
    simpa only [norm_sub_rev] using hr
  have hdiff : ‖B u - A u‖ ≤ ‖A - B‖ := by
    have hk := (B - A).le_opNorm u
    rwa [sub_apply, hu, mul_one, norm_sub_rev B A] at hk
  have hlo := hlow u
  rw [hu, mul_one] at hlo
  have hdecomp : B u - (E : ℂ) • u = (B u - A u) + (A u - (E : ℂ) • u) := by abel
  rw [hdecomp] at hlo
  have htri := norm_add_le (B u - A u) (A u - (E : ℂ) • u)
  linarith only [hlo, htri, hdiff, hr']

end SpectralComparison

end ExtendedHarper
