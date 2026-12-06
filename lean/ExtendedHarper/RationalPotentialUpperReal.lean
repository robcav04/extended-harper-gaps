import ExtendedHarper.RationalPrintedRealLog

/-! The rational spectral upper bound uses the actual real log determinant
mean. Zeros of the characteristic determinant are disregarded only on a
verified Haar-null set. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter

theorem rationalPlane_potential_upper_via_real_Haar (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (E : ℝ)
    (hE : (E : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) (restoringHops C D x y s))) :
    siteLogPotential (siteEnergyMeasure (hamiltonian (rationalFlux p q) (restoringHops C D x y s))
      (hamiltonian_selfAdjoint (rationalFlux p q) (restoringHops C D x y s))) E ≤
      ((Real.log C + Real.log 24/(q : ℝ) : ℝ) : EReal) := by
  obtain ⟨hi,he⟩ := rationalPlane_logPotential_real_Haar p q hq hpq hC
    (D := D) (x := x) (y := y) (s := s) E
  let B := 24*C^q
  have hb : (q : ℝ)⁻¹ * Real.log B = Real.log C + Real.log 24/(q : ℝ) := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    dsimp [B]
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hC.ne'), Real.log_pow]
    field_simp
    ring
  rw [he,← hb,EReal.coe_le_coe_iff]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlog : (∫ k, Real.log ‖((E : ℂ) • 1 -
      boundaryTorusBlock p q hq (restoringHops C D x y s) k.1 k.2).det‖ ∂blochHaar) ≤
      ∫ _ : BlochTorus, Real.log B ∂blochHaar := by
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [boundaryTorus_det_ae_ne_zero p q hq hpq hC
      (D := D) (x := x) (y := y) (s := s) E] with k hk
    exact Real.log_le_log (norm_pos_iff.mpr hk)
      (boundaryTorus_det_norm_le_on_plane p q hq hpq hC hD hx hy hs E hE k)
  simpa only [integral_const,probReal_univ,one_smul] using hlog

#print axioms rationalPlane_potential_upper_via_real_Haar
end ExtendedHarper
