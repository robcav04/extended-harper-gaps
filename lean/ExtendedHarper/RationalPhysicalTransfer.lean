import ExtendedHarper.PeriodicJacobiJensen

/-! Identify the physical real Jacobi orbit with the normalized
period matrix. Removing the scalar bond division contributes exactly
the period sum of log bond moduli. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Pointwise ENNReal

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def restoringOrbitModulus (C D x y s α : ℝ) (φ : AddCircle PhasePeriod) (j : ℤ) : ℝ :=
  ‖eastwardBond α (restoringHops C D x y s) φ j‖

def restoringOrbitSite (C D x y s α : ℝ) (φ : AddCircle PhasePeriod) (j : ℤ) : ℝ :=
  eastwardSiteEnergy α (restoringHops C D x y s) φ j

theorem restoringOrbitBond_rotate (C D x y s α : ℝ) (φ : AddCircle PhasePeriod) (j : ℤ) :
    restoringCircleBond C D x s α (φ+longitudinalRotation α j) =
      eastwardBond α (restoringHops C D x y s) φ j := by
  simp [restoringCircleBond,eastwardBond,eastwardWeight_rotate,restoringHops]

theorem restoringOrbit_noncut_ae {C : ℝ} (hC : 0 < C) (D x y s α : ℝ) :
    ∀ᵐ φ ∂μ₀, ∀ j : ℤ, 0 < restoringOrbitModulus C D x y s α φ j := by
  apply ae_all_iff.mpr
  intro j
  have ha : ∀ᵐ φ : AddCircle PhasePeriod ∂μ₀,
      restoringCircleBond C D x s α (φ+longitudinalRotation α j) ≠ 0 :=
    (measurePreserving_add_right μ₀ (longitudinalRotation α j)).quasiMeasurePreserving.ae
      (p := fun ψ => restoringCircleBond C D x s α ψ ≠ 0) (restoringCircleBond_ae_ne_zero hC D x s α)
  filter_upwards [ha] with φ hφ
  rw [restoringOrbitBond_rotate C D x y s α] at hφ
  exact norm_pos_iff.mpr hφ

theorem eastwardBond_at_rational_period (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (φ : AddCircle PhasePeriod) :
    Function.Periodic (eastwardBond (rationalFlux p q) t φ) (q : ℤ) := by
  intro j
  have hR := (longitudinalRotation_nat_smul (rationalFlux p q) q).symm.trans
    (rationalRotation_period p q hq)
  have h :
      eastwardBond (rationalFlux p q) t (φ+longitudinalRotation (rationalFlux p q) (q : ℤ)) j =
        eastwardBond (rationalFlux p q) t φ (j+(q : ℤ)) := by
    simp only [eastwardBond,eastwardWeight_rotate]
  rw [hR,add_zero] at h
  exact h.symm

theorem restoringOrbitModulus_periodic (p : ℤ) (q : ℕ) (hq : 0 < q)
    (C D x y s : ℝ) (φ : AddCircle PhasePeriod) :
    Function.Periodic (restoringOrbitModulus C D x y s (rationalFlux p q) φ) (q : ℤ) := by
  intro j
  exact congrArg norm (eastwardBond_at_rational_period p q hq (restoringHops C D x y s) φ j)

theorem restoringOrbitSite_periodic (p : ℤ) (q : ℕ) (hq : 0 < q)
    (C D x y s : ℝ) (φ : AddCircle PhasePeriod) :
    Function.Periodic (restoringOrbitSite C D x y s (rationalFlux p q) φ) (q : ℤ) := by
  intro j
  have hR := (longitudinalRotation_nat_smul (rationalFlux p q) q).symm.trans
    (rationalRotation_period p q hq)
  have h := eastwardSiteEnergy_rotate (rationalFlux p q) (restoringHops C D x y s) φ j (q : ℤ)
  rw [hR,add_zero] at h
  exact h.symm

theorem undividedCircleTransfer_eq_weightedStep (C D x y s α : ℝ) (z : ℂ)
    (φ : AddCircle PhasePeriod) (j : ℤ) (hr : restoringOrbitModulus C D x y s α φ j ≠ 0) :
    undividedCircleTransfer C D x y s α z (φ+longitudinalRotation α j) =
      (restoringOrbitModulus C D x y s α φ j : ℂ) •
        weightedJacobiStep (restoringOrbitModulus C D x y s α φ)
          (restoringOrbitSite C D x y s α φ) z j := by
  have hr' : (restoringOrbitModulus C D x y s α φ j : ℂ) ≠ 0 := by exact_mod_cast hr
  ext i k
  unfold undividedCircleTransfer weightedJacobiStep
  rw [eastwardSiteEnergy_rotate,restoringOrbitBond_rotate C D x y s α,zero_add]
  fin_cases i <;> fin_cases k
  · change _ = (restoringOrbitModulus C D x y s α φ j : ℂ) *
      ((z-(restoringOrbitSite C D x y s α φ j : ℂ))/(restoringOrbitModulus C D x y s α φ j : ℂ))
    change (z-(restoringOrbitSite C D x y s α φ j : ℂ)) = _
    field_simp
  · change (-1 : ℂ) = (restoringOrbitModulus C D x y s α φ j : ℂ) *
      (-(restoringOrbitModulus C D x y s α φ j : ℂ)⁻¹)
    rw [mul_neg,mul_inv_cancel₀ hr']
  · change (((restoringOrbitModulus C D x y s α φ j)^2 : ℝ) : ℂ) =
      (restoringOrbitModulus C D x y s α φ j : ℂ)*(restoringOrbitModulus C D x y s α φ j : ℂ)
    rw [Complex.ofReal_pow,pow_two]
  · change (0 : ℂ) = (restoringOrbitModulus C D x y s α φ j : ℂ)*0
    rw [mul_zero]

theorem physicalUndivided_period_product (C D x y s α : ℝ) (z : ℂ) (φ : AddCircle PhasePeriod)
    (hr : ∀ j, restoringOrbitModulus C D x y s α φ j ≠ 0) (n : ℕ) :
    jacobiCocycleProduct (undividedCircleTransfer C D x y s α z) (longitudinalRotation α 1) n φ =
      (((∏ j ∈ Finset.range n, restoringOrbitModulus C D x y s α φ (j : ℤ)) : ℝ) : ℂ) •
        weightedJacobiPeriod (restoringOrbitModulus C D x y s α φ)
          (restoringOrbitSite C D x y s α φ) z n := by
  induction n with
  | zero => simp [jacobiCocycleProduct,weightedJacobiPeriod]
  | succ n ih =>
    rw [jacobiCocycleProduct,longitudinalRotation_nat_smul,
      undividedCircleTransfer_eq_weightedStep C D x y s α z φ _ (hr _),ih,
      weightedJacobiPeriod,Finset.prod_range_succ]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul]

theorem matrix_spectralRadius_smul (a : ℂ) (M : TransferMatrix) :
    spectralRadius ℂ (a • M) = (‖a‖₊ : ℝ≥0∞)*spectralRadius ℂ M := by
  have hnorm (v : ℂ) : (‖a • v‖₊ : ℝ≥0∞) = (‖a‖₊ : ℝ≥0∞)*‖v‖₊ := by
    rw [smul_eq_mul,nnnorm_mul,ENNReal.coe_mul]
  obtain ⟨u,hu,hur⟩ := spectrum.exists_nnnorm_eq_spectralRadius (a • M)
  obtain ⟨v,hv,hvr⟩ := spectrum.exists_nnnorm_eq_spectralRadius M
  have hs := spectrum.smul_eq_smul a M (spectrum.nonempty M)
  rw [hs] at hu
  obtain ⟨w,hw,rfl⟩ := Set.mem_smul_set.mp hu
  apply le_antisymm
  · rw [← hur,hnorm]
    gcongr
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
  · rw [← hvr,← hnorm]
    have hv' : a • v ∈ spectrum ℂ (a • M) := by rw [hs]; exact Set.smul_mem_smul_set hv
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le (a • v) (le_iSup_of_le hv' le_rfl)

#print axioms physicalUndivided_period_product
#print axioms matrix_spectralRadius_smul

end ExtendedHarper
