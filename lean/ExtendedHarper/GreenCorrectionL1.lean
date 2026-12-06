import ExtendedHarper.StandingWaveResolvent

/-! The column-sum version of the same correction, on ℓ¹, used
to control the measured displacement at the centre of the row. -/

noncomputable section

namespace ExtendedHarper

open scoped ENNReal

abbrev RowOne := lp (fun _ : ℤ => ℂ) 1
abbrev RowOneOperator := RowOne →L[ℂ] RowOne

theorem rowOne_norm_eq_tsum (u : RowOne) : ‖u‖ = ∑' p : ℤ, ‖u p‖ := by
  have h := lp.norm_rpow_eq_tsum (p := 1) (by norm_num) u
  simpa only [ENNReal.toReal_one,Real.rpow_one] using h

theorem rowOne_summable_norm (u : RowOne) : Summable (fun p : ℤ => ‖u p‖) := by
  have h := (lp.memℓp u).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_one,Real.rpow_one] using h

def kernelColumnOne (K : ℤ → ℤ → ℂ) (p : ℤ) : RowOne :=
  ∑' j : ℤ, lp.single 1 j (K j p)

private theorem norm_single_one (p : ℤ) (z : ℂ) : ‖(lp.single 1 p z : RowOne)‖ = ‖z‖ :=
  lp.norm_single (p := 1) (E := fun _ : ℤ => ℂ) (by norm_num) p z

theorem kernelColumnOne_apply (K : ℤ → ℤ → ℂ) (p j : ℤ)
    (hs : Summable fun i => ‖K i p‖) : kernelColumnOne K p j = K j p := by
  have hs' : Summable (fun i : ℤ => (lp.single 1 i (K i p) : RowOne)) :=
    (show Summable (fun i : ℤ => ‖(lp.single 1 i (K i p) : RowOne)‖) by
      simpa only [norm_single_one] using hs).of_norm
  have he := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j).map_tsum hs'
  change kernelColumnOne K p j = _ at he
  rw [he,tsum_eq_single j]
  · exact lp.single_apply_self (E := fun _ : ℤ => ℂ) 1 j (K j p)
  · intro i hi
    change (lp.single 1 i (K i p) : RowOne) j = 0
    exact lp.single_apply_ne (E := fun _ : ℤ => ℂ) _ _ _ hi.symm

theorem kernelColumnOne_norm (K : ℤ → ℤ → ℂ) (p : ℤ)
    (hs : Summable fun i => ‖K i p‖) : ‖kernelColumnOne K p‖ = ∑' j, ‖K j p‖ := by
  rw [rowOne_norm_eq_tsum]
  exact tsum_congr fun j => congrArg norm (kernelColumnOne_apply K p j hs)

private theorem kernelSynthesisOne_summable (K : ℤ → ℤ → ℂ) (r : ℝ) (_hr : 0 ≤ r)
    (hs : ∀ p, Summable fun j => ‖K j p‖) (hK : ∀ p, (∑' j, ‖K j p‖) ≤ r)
    (u : RowOne) : Summable (fun p => ‖u p • kernelColumnOne K p‖) := by
  apply ((rowOne_summable_norm u).mul_right r).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  rw [norm_smul,kernelColumnOne_norm K p (hs p)]
  exact mul_le_mul_of_nonneg_left (hK p) (norm_nonneg _)

private def kernelSynthesisOne (K : ℤ → ℤ → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ p, Summable fun j => ‖K j p‖) (hK : ∀ p, (∑' j, ‖K j p‖) ≤ r) :
    RowOne →ₗ[ℂ] RowOne where
  toFun u := ∑' p : ℤ, u p • kernelColumnOne K p
  map_add' u v := by
    simp only [lp.coeFn_add,Pi.add_apply,add_smul]
    exact ((kernelSynthesisOne_summable K r hr hs hK u).of_norm.tsum_add
      (kernelSynthesisOne_summable K r hr hs hK v).of_norm)
  map_smul' z u := by
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
    exact tsum_const_smul'' _

def kernelOperatorOne (K : ℤ → ℤ → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ p, Summable fun j => ‖K j p‖) (hK : ∀ p, (∑' j, ‖K j p‖) ≤ r) : RowOneOperator :=
  (kernelSynthesisOne K r hr hs hK).mkContinuous r (fun u => by
    change ‖∑' p : ℤ, u p • kernelColumnOne K p‖ ≤ r*‖u‖
    have hb (p : ℤ) : ‖u p • kernelColumnOne K p‖ ≤ ‖u p‖*r := by
      rw [norm_smul,kernelColumnOne_norm K p (hs p)]
      exact mul_le_mul_of_nonneg_left (hK p) (norm_nonneg _)
    apply (norm_tsum_le_tsum_norm (kernelSynthesisOne_summable K r hr hs hK u)).trans
    have he := (kernelSynthesisOne_summable K r hr hs hK u).tsum_le_tsum hb
      ((rowOne_summable_norm u).mul_right r)
    rwa [tsum_mul_right,← rowOne_norm_eq_tsum,mul_comm] at he)

theorem kernelOperatorOne_norm_le (K : ℤ → ℤ → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ p, Summable fun j => ‖K j p‖) (hK : ∀ p, (∑' j, ‖K j p‖) ≤ r) :
    ‖kernelOperatorOne K r hr hs hK‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _

theorem kernelOperatorOne_single (K : ℤ → ℤ → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ p, Summable fun j => ‖K j p‖) (hK : ∀ p, (∑' j, ‖K j p‖) ≤ r)
    (p j : ℤ) (z : ℂ) :
    kernelOperatorOne K r hr hs hK (lp.single 1 p z) j = K j p*z := by
  have h : kernelOperatorOne K r hr hs hK (lp.single 1 p z) = z • kernelColumnOne K p := by
    change (∑' i : ℤ, (lp.single 1 p z : RowOne) i • kernelColumnOne K i) = _
    rw [tsum_eq_single p]
    · rw [lp.single_apply_self]
    · intro i hi
      rw [lp.single_apply_ne (E := fun _ : ℤ => ℂ) _ _ _ hi,zero_smul]
  rw [h,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,kernelColumnOne_apply K p j (hs p),mul_comm]

/-- The natural inclusion keeps the same complex values at all sites. -/
def rowOneToTwo : RowOne →L[ℂ] Row :=
  (lp.linearMapOfLE ℂ (fun _ : ℤ => ℂ) (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).mkContinuous 1
    (fun u => by
      rw [one_mul]
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      apply lp.norm_le_of_forall_sum_le hp (norm_nonneg _)
      intro S
      rw [h2,Real.rpow_two]
      simp only [lp.coe_linearMapOfLE_apply,Real.rpow_two]
      calc
        _ ≤ ∑ i ∈ S, ‖u‖*‖u i‖ := Finset.sum_le_sum (fun i _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) u i) (norm_nonneg _))
        _ ≤ ‖u‖*‖u‖ := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [rowOne_norm_eq_tsum]
          exact (rowOne_summable_norm u).sum_le_tsum S (fun _ _ => norm_nonneg _)
        _ = _ := by ring)

@[simp] theorem rowOneToTwo_apply (u : RowOne) (j : ℤ) : rowOneToTwo u j = u j := rfl

@[simp] theorem rowOneToTwo_single (p : ℤ) (z : ℂ) :
    rowOneToTwo (lp.single 1 p z) = lp.single 2 p z := by
  apply Subtype.ext
  funext j
  change (lp.single 1 p z : RowOne) j = (lp.single 2 p z : Row) j
  by_cases hj : j = p
  · subst j
    rw [lp.single_apply_self,lp.single_apply_self]
  · rw [lp.single_apply_ne (E := fun _ : ℤ => ℂ) _ _ _ hj,
      lp.single_apply_ne (E := fun _ : ℤ => ℂ) _ _ _ hj]

/-- Both completions use the very same kernel. -/
theorem kernelOperatorOne_intertwines (K : ℤ → ℤ → ℂ) (γ M r : ℝ) (hγ : 0 < γ)
    (hM : 0 ≤ M) (hExp : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p)) (hr : 0 ≤ r)
    (hs : ∀ p, Summable fun j => ‖K j p‖) (hK : ∀ p, (∑' j, ‖K j p‖) ≤ r) :
    rowOneToTwo.comp (kernelOperatorOne K r hr hs hK) =
      (exponentialKernelOperator K γ M hM hExp).comp rowOneToTwo := by
  apply lp.ext_continuousLinearMap (p := 1) (by norm_num)
  intro p
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  funext j
  change rowOneToTwo (kernelOperatorOne K r hr hs hK (lp.single 1 p z)) j =
    exponentialKernelOperator K γ M hM hExp (rowOneToTwo (lp.single 1 p z)) j
  rw [rowOneToTwo_apply,rowOneToTwo_single,kernelOperatorOne_single,
    exponentialKernelOperator_single K γ M hγ hM hExp p z j]

#print axioms kernelOperatorOne_norm_le
#print axioms kernelOperatorOne_intertwines

private theorem one_add_isUnit_of_norm_lt_one {U : Type*} [NormedRing U] [HasSummableGeomSeries U]
    (D : U) (hD : ‖D‖ < 1) : IsUnit (1+D) := by
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (x := -D)
    (by simpa only [norm_neg] using hD)

theorem rowOne_inverse_correction (D : RowOneOperator) (u : RowOne)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (hD : ‖D‖ ≤ r) :
    ‖Ring.inverse (1+D) u-u‖ ≤ (r/(1-r))*‖u‖ := by
  let z := Ring.inverse (1+D) u
  have hi := one_add_isUnit_of_norm_lt_one D (hD.trans_lt hr')
  have hEq : z+D z = u := by
    have he := congrArg (fun T : RowOneOperator => T u)
      (Ring.mul_inverse_cancel _ hi)
    exact he
  have hzu : z-u = -(D z) := by rw [← hEq,sub_add_cancel_left]
  have hz : ‖z‖ ≤ ‖u‖/(1-r) := by
    have h := norm_sub_le u (D z)
    have he : u-D z = z := by rw [← hEq,add_sub_cancel_right]
    rw [he] at h
    have hB := (D.le_opNorm z).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    apply (le_div_iff₀ (sub_pos.mpr hr')).mpr
    linarith only [h,hB]
  change ‖z-u‖ ≤ _
  rw [hzu,norm_neg]
  exact ((D.le_opNorm z).trans ((mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hz hr))).trans_eq (by ring)

theorem rowOneToTwo_inverse_intertwines (D₁ : RowOneOperator) (D₂ : RowOperator)
    (h : rowOneToTwo.comp D₁ = D₂.comp rowOneToTwo)
    (h₁ : IsUnit (1+D₁)) (h₂ : IsUnit (1+D₂)) (u : RowOne) :
    rowOneToTwo (Ring.inverse (1+D₁) u) = Ring.inverse (1+D₂) (rowOneToTwo u) := by
  let z := Ring.inverse (1+D₁) u
  have hL : (1+D₁) z = u := by
    have he := congrArg (fun T : RowOneOperator => T u) (Ring.mul_inverse_cancel _ h₁)
    exact he
  have ht (x : RowOne) : rowOneToTwo (D₁ x) = D₂ (rowOneToTwo x) :=
    congrArg (fun T : RowOne →L[ℂ] Row => T x) h
  have hZ : (1+D₂) (rowOneToTwo z) = rowOneToTwo u := by
    change rowOneToTwo z+D₂ (rowOneToTwo z) = _
    rw [← ht,← map_add]
    exact congrArg rowOneToTwo hL
  have hInv := congrArg (fun T : RowOperator => T (rowOneToTwo z))
    (Ring.inverse_mul_cancel _ h₂)
  change Ring.inverse (1+D₂) ((1+D₂) (rowOneToTwo z)) = rowOneToTwo z at hInv
  rw [hZ] at hInv
  exact hInv.symm

theorem exponentialKernel_eval_rowOne (K : ℤ → ℤ → ℂ) (γ M B : ℝ)
    (hγ : 0 < γ) (hM : 0 ≤ M) (_hB : 0 ≤ B)
    (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p)) (u : RowOne) (j : ℤ)
    (h : ∀ p, ‖K j p‖ ≤ B) :
    ‖exponentialKernelOperator K γ M hM hK (rowOneToTwo u) j‖ ≤ B*‖u‖ := by
  rw [exponentialKernelOperator_apply _ _ _ hγ]
  simp only [rowOneToTwo_apply]
  have hb (p : ℤ) : ‖K j p*u p‖ ≤ B*‖u p‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h p) (norm_nonneg _)
  have hs := (rowOne_summable_norm u).mul_left B
  have hs' := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have ht := hs'.tsum_le_tsum hb hs
  rw [tsum_mul_left,← rowOne_norm_eq_tsum] at ht
  exact (norm_tsum_le_tsum_norm hs').trans ht

#print axioms rowOne_inverse_correction
#print axioms rowOneToTwo_inverse_intertwines

/-- The exact inverse differs from the manuscript's uncorrected
displacement by at most the ℓ¹ correction strength times the uniform
bound for the measured row of the uncorrected kernel. -/
theorem measuredGreen_entry_correction (α : ℝ) (t : Hoppings) (E γ : ℝ)
    (X Y : ℤ → ℂ) (hγ : 0 < γ) (A B M : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hK : ∀ j p, ‖approximateGreen α t γ X Y j p‖ ≤ A*expDecay γ (j-p))
    (hD : ∀ j p, ‖rowGreenDefect α t E γ X Y j p‖ ≤ B*expDecay γ (j-p))
    (hsmall : B*(1+2/(Real.exp γ-1)) < 1) (j p : ℤ)
    (hKM : ∀ i, ‖approximateGreen α t γ X Y j i‖ ≤ M) :
    let r := B*(1+2/(Real.exp γ-1))
    ‖Ring.inverse (rowEnergyOperator α t E) (lp.single 2 p 1) j -
      approximateGreen α t γ X Y j p‖ ≤ M*(r/(1-r)) := by
  dsimp only
  let KOp := exponentialKernelOperator (approximateGreen α t γ X Y) γ A hA hK
  let D := rowGreenDefect α t E γ X Y
  let D₂ := exponentialKernelOperator D γ B hB hD
  let r := B*(1+2/(Real.exp γ-1))
  have hr : 0 ≤ r := by
    have h := Real.exp_lt_exp.mpr hγ
    rw [Real.exp_zero] at h
    dsimp [r]
    positivity
  have hs (p : ℤ) : Summable fun j => ‖D j p‖ :=
    (exponentialKernel_abs_sums D γ B hγ hB hD p).2.1
  have hcol (p : ℤ) : (∑' j, ‖D j p‖) ≤ r :=
    (exponentialKernel_abs_sums D γ B hγ hB hD p).2.2.2
  let D₁ := kernelOperatorOne D r hr hs hcol
  have hD₁ : ‖D₁‖ ≤ r := kernelOperatorOne_norm_le D r hr hs hcol
  have hD₂ : ‖D₂‖ ≤ r := exponentialKernelOperator_norm_bound D γ B hγ hB hD
  have h₁ := one_add_isUnit_of_norm_lt_one D₁ (hD₁.trans_lt hsmall)
  have h₂ := one_add_isUnit_of_norm_lt_one D₂ (hD₂.trans_lt hsmall)
  have ht : rowOneToTwo.comp D₁ = D₂.comp rowOneToTwo :=
    kernelOperatorOne_intertwines D γ B r hγ hB hD hr hs hcol
  let u : RowOne := lp.single 1 p 1
  have hn : ‖u‖ = 1 := (norm_single_one p 1).trans norm_one
  have hU : rowOneToTwo u = lp.single 2 p 1 := rowOneToTwo_single p 1
  have hF : Ring.inverse (rowEnergyOperator α t E) = KOp*Ring.inverse (1+D₂) :=
    approximateGreen_corrected_inverse_eq α t E γ X Y hγ A B hA hB hK hD hsmall
  have hInit : KOp (rowOneToTwo u) j = approximateGreen α t γ X Y j p := by
    rw [hU,show KOp (lp.single 2 p 1) j = _ from
      exponentialKernelOperator_single _ _ _ hγ hA hK p 1 j,mul_one]
  rw [hF,← hU,← hInit]
  change ‖KOp (Ring.inverse (1+D₂) (rowOneToTwo u)) j - KOp (rowOneToTwo u) j‖ ≤ _
  rw [← rowOneToTwo_inverse_intertwines D₁ D₂ ht h₁ h₂]
  have he :
      KOp (rowOneToTwo (Ring.inverse (1+D₁) u)) j - KOp (rowOneToTwo u) j =
        KOp (rowOneToTwo (Ring.inverse (1+D₁) u-u)) j := by simp [map_sub]
  rw [he]
  exact (exponentialKernel_eval_rowOne _ _ _ _ hγ hA hM hK _ j hKM).trans
    (mul_le_mul_of_nonneg_left (by
      simpa only [hn,mul_one] using rowOne_inverse_correction D₁ u r hr hsmall hD₁) hM)

#print axioms measuredGreen_entry_correction

end ExtendedHarper
