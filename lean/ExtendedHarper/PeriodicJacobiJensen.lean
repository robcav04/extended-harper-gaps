import ExtendedHarper.PeriodicTwistDeterminant

/-! The periodic Jacobi Thouless calculation. A spectral wrap of the
period matrix gives the two reciprocal factors of the twisted
characteristic determinant. Jensen's circle mean then measures the
log spectral radius plus the sum of logarithmic bonds. -/

noncomputable section
namespace ExtendedHarper
open Real Polynomial Metric
open scoped Matrix Matrix.Norms.L2Operator ENNReal

theorem transferMatrix_spectral_det_zero (M : TransferMatrix) {w : ℂ} (hw : w ∈ spectrum ℂ M) :
    ((w : ℂ) • 1-M).det = 0 := by
  by_contra hd
  have hnu : w ∉ spectrum ℂ M := by
    rw [spectrum.notMem_iff,Algebra.algebraMap_eq_smul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hd)
  exact hnu hw

theorem transferMatrix_spectral_mem_of_det_zero (M : TransferMatrix) {w : ℂ}
    (h : ((w : ℂ) • 1-M).det = 0) : w ∈ spectrum ℂ M := by
  intro hn
  have hu : IsUnit ((w : ℂ) • 1-M) := by
    change IsUnit ((algebraMap ℂ TransferMatrix) w-M) at hn
    rwa [Algebra.algebraMap_eq_smul_one] at hn
  have hd := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  exact hd h

theorem transferMatrix_det_characteristic (M : TransferMatrix) (w : ℂ) :
    ((w : ℂ) • 1-M).det = w^2 - (Matrix.trace M)*w+M.det := by
  simp [Matrix.det_fin_two,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  ring

theorem matrix_two_spectrum_inv (M : TransferMatrix) (hd : M.det = 1) {w : ℂ}
    (hw : w ≠ 0) (h : w ∈ spectrum ℂ M) : w⁻¹ ∈ spectrum ℂ M := by
  apply transferMatrix_spectral_mem_of_det_zero M
  have hz := transferMatrix_spectral_det_zero M h
  rw [transferMatrix_det_characteristic,hd] at hz ⊢
  field_simp
  linear_combination hz

private theorem spectral_wrap_eigenvector (M : TransferMatrix) {w : ℂ} (hw : w ∈ spectrum ℂ M) :
    ∃ f : Fin 2 → ℂ, f ≠ 0 ∧ M *ᵥ f = w • f := by
  obtain ⟨f,hf,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (transferMatrix_spectral_det_zero M hw)
  refine ⟨f,hf,?_⟩
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at hk
  exact hk.symm

theorem realJacobiTwist_factor_of_spectral_wrap (q : ℕ) (hq : 0 < q)
    (r V : ℤ → ℝ) (z w u : ℂ) (hr : ∀ j, r j ≠ 0) (hp : Function.Periodic r (q : ℤ))
    (hw : w ∈ spectrum ℂ (weightedJacobiPeriod r V z q)) (hu : u ≠ 0) :
    (((z : ℂ) • 1-realJacobiTwist q hq r V u)).det =
      realJacobiTwistCoefficient q hq r V z 1 * u⁻¹ * (u-w)*(u-w⁻¹) := by
  have hd := weightedJacobiPeriod_det r V z hr q
  have hw' : w ≠ 0 := fun he =>
    spectrum.zero_notMem ℂ ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [hd]; exact isUnit_one)) (he ▸ hw)
  obtain ⟨f,hf,he⟩ := spectral_wrap_eigenvector _ hw
  have hp' : r ((q : ℤ)-1) = r (-1) := by
    have h := hp (-1)
    simpa only [add_comm,sub_eq_add_neg] using h
  have hz := realJacobiTwist_det_zero_of_eigenwrap q hq r V z w hr hp' hw' f hf he
  rw [realJacobiTwist_det_laurent q hq r V z w hw',
    realJacobiTwistCoefficient_opposite q hq r V z hr hp] at hz
  rw [realJacobiTwist_det_laurent q hq r V z u hu,
    realJacobiTwistCoefficient_opposite q hq r V z hr hp]
  let c := realJacobiTwistCoefficient q hq r V z 1
  let b := realJacobiTwistCoefficient q hq r V z 0
  change c*w⁻¹+b+c*w = 0 at hz
  change c*u⁻¹+b+c*u = _
  have hb : b = -(c*w⁻¹+c*w) := by linear_combination hz
  rw [hb]
  field_simp
  ring

private theorem maj_root_log (w : ℂ) (hw : 1 ≤ ‖w‖) :
    log⁺ ‖w‖ + log⁺ ‖w⁻¹‖ = Real.log ‖w‖ := by
  rw [Real.posLog_eq_log (by simpa [abs_of_nonneg (norm_nonneg w)] using hw),
    Real.posLog_eq_zero_iff _ |>.mpr
      (by simpa [abs_of_nonneg (norm_nonneg w⁻¹),norm_inv] using inv_le_one_of_one_le₀ hw),
    add_zero]

/-- The periodic orbit's log-determinant mean is the stable periodic
Jacobi Thouless formula, before dividing by the number of sites. -/
theorem periodicJacobi_logdet_mean (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (z : ℂ)
    (hr : ∀ j, 0 < r j) (hp : Function.Periodic r (q : ℤ)) :
    circleAverage (fun u => Real.log ‖(((z : ℂ) • 1-realJacobiTwist q hq r V u)).det‖) 0 1 =
      (∑ j : Fin q, Real.log (r (j.val : ℤ))) +
        Real.log ((spectralRadius ℂ (weightedJacobiPeriod r V z q)).toReal) := by
  let M := weightedJacobiPeriod r V z q
  let c := realJacobiTwistCoefficient q hq r V z 1
  have hr₀ (j : ℤ) : r j ≠ 0 := (hr j).ne'
  have hdet : M.det = 1 := weightedJacobiPeriod_det r V z hr₀ q
  have ht : ‖c‖ = ∏ j : Fin q, r (j.val : ℤ) :=
    realJacobiTwistCoefficient_forward_norm q hq r V z hr
  have hc : c ≠ 0 := by
    rw [← norm_ne_zero_iff,ht]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hr₀ _
  obtain ⟨w,hw,hwρ⟩ := spectrum.exists_nnnorm_eq_spectralRadius M
  have hw' : w ≠ 0 := fun he =>
    spectrum.zero_notMem ℂ ((Matrix.isUnit_iff_isUnit_det M).2 (by rw [hdet]; exact isUnit_one)) (he ▸ hw)
  have hi := matrix_two_spectrum_inv M hdet hw' hw
  have hle : (‖w⁻¹‖₊ : ℝ≥0∞) ≤ ‖w‖₊ := by
    rw [hwρ,spectralRadius_eq_of_unital]
    exact le_iSup_of_le w⁻¹ (le_iSup_of_le hi le_rfl)
  have hge : 1 ≤ ‖w‖ := by
    have he : ‖w‖⁻¹ ≤ ‖w‖ := by
      have hl := ENNReal.coe_le_coe.mp hle
      simpa [norm_inv] using (show ‖w⁻¹‖ ≤ ‖w‖ from hl)
    have hn := norm_pos_iff.mpr hw'
    have hh : 1 ≤ ‖w‖*‖w‖ := (inv_le_iff_one_le_mul₀ hn).mp he
    nlinarith
  let Q : ℂ[X] := Polynomial.C c*((Polynomial.X-Polynomial.C w)*(Polynomial.X-Polynomial.C w⁻¹))
  have hQ : Q.logMahlerMeasure =
      (∑ j : Fin q, Real.log (r (j.val : ℤ))) + Real.log ((spectralRadius ℂ M).toReal) := by
    have hwρ' : ‖w‖ = (spectralRadius ℂ M).toReal := by
      exact (congrArg ENNReal.toReal hwρ)
    unfold Q
    rw [Polynomial.logMahlerMeasure_C_mul hc (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.logMahlerMeasure_X_sub_C,Polynomial.logMahlerMeasure_X_sub_C,
      maj_root_log w hge,hwρ',ht,Real.log_prod (fun j _ => hr₀ _)]
  rw [← hQ,Polynomial.logMahlerMeasure_def]
  apply circleAverage_congr_sphere
  intro u hu
  have hnorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hu
  have hu' : u ≠ 0 := by rw [← norm_ne_zero_iff,hnorm]; exact one_ne_zero
  change Real.log ‖(((z : ℂ) • 1-realJacobiTwist q hq r V u)).det‖ = Real.log ‖Q.eval u‖
  rw [realJacobiTwist_factor_of_spectral_wrap q hq r V z w u hr₀ hp hw hu']
  unfold Q
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,Complex.norm_mul,
    norm_inv,hnorm,inv_one,mul_one]
  rw [mul_assoc]

#print axioms periodicJacobi_logdet_mean

end ExtendedHarper
