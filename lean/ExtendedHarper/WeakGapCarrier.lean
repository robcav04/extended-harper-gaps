import ExtendedHarper.ResponseWaveBasis

/-! The factor `Y` of the weak-gap estimates is taken out before the perturbation
estimate, by expanding the two common carrier columns separately (Appendix A.1). -/

noncomputable section
open scoped Matrix
namespace ExtendedHarper

/-- The undamped two-column determinant vanishes linearly in the difference
of the mixing ratios; no bound on the separate errors can lose that factor. -/
theorem carrier_mix_det (a₀ a₁ b₀ b₁ rp rm : ℂ) :
    Matrix.det !![a₀+rp*b₀, a₀+rm*b₀; a₁+rp*b₁, a₁+rm*b₁] =
      (rm-rp)*(a₀*b₁-a₁*b₀) := by
  rw [Matrix.det_fin_two]
  change (a₀+rp*b₀)*(a₁+rm*b₁)-(a₀+rm*b₀)*(a₁+rp*b₁) = _
  ring

/-- Eye-level form of the exact angular factor used in the weak-edge proof. -/
theorem carrier_mix_det_norm (a₀ a₁ b₀ b₁ ε : ℂ) (X Y : ℝ)
    (hε : ‖ε‖ = 1) (hY : 0 ≤ Y) :
    let rp := ε*((X : ℂ)+Complex.I*Y)
    let rm := ε*((X : ℂ)-Complex.I*Y)
    ‖Matrix.det !![a₀+rp*b₀, a₀+rm*b₀; a₁+rp*b₁, a₁+rm*b₁]‖ =
      2*Y*‖a₀*b₁-a₁*b₀‖ := by
  dsimp only
  rw [carrier_mix_det, norm_mul]
  have hdiff : ε*((X : ℂ)-Complex.I*Y)-ε*((X : ℂ)+Complex.I*Y) =
      -(2 : ℂ)*ε*Complex.I*(Y : ℂ) := by ring
  rw [hdiff]
  simp only [norm_mul,norm_neg,hε,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hY,Complex.norm_ofNat]

end ExtendedHarper
