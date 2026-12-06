import ExtendedHarper.ExponentialSchur

/-! Constructing the true infinite-row inverse from the manuscript's
spliced approximate Green columns and a Schur-small error. -/

noncomputable section

namespace ExtendedHarper

open scoped ENNReal

def rowGreenDefect (α : ℝ) (t : Hoppings) (E γ : ℝ) (X Y : ℤ → ℂ) (j p : ℤ) : ℂ :=
  (E : ℂ)*approximateGreen α t γ X Y j p -
    diagonalRowAction α t 0 (fun i => approximateGreen α t γ X Y i p) j -
    (if j = p then 1 else 0)

def rowEnergyOperator (α : ℝ) (t : Hoppings) (E : ℝ) : RowOperator :=
  algebraMap ℝ RowOperator E - diagonalJacobiOperator α t 0

theorem rowEnergyOperator_selfAdjoint (α : ℝ) (t : Hoppings) (E : ℝ) :
    IsSelfAdjoint (rowEnergyOperator α t E) := by
  change IsSelfAdjoint (algebraMap ℂ RowOperator (E : ℂ) - diagonalJacobiOperator α t 0)
  have hE : IsSelfAdjoint (algebraMap ℂ RowOperator (E : ℂ)) :=
    IsSelfAdjoint.algebraMap RowOperator (show IsSelfAdjoint (E : ℂ) from by simp [IsSelfAdjoint])
  have hJ := diagonalJacobiOperator_selfAdjoint α t 0
  rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hE hJ ⊢
  rw [map_sub,hE,hJ]

theorem rowEnergyOperator_apply (α : ℝ) (t : Hoppings) (E : ℝ) (f : Row) (j : ℤ) :
    rowEnergyOperator α t E f j = (E : ℂ)*f j-diagonalRowAction α t 0 f j := by
  unfold rowEnergyOperator
  rw [← diagonalJacobiOperator_apply]
  rfl

theorem approximateGreen_exp_bound (α : ℝ) (t : Hoppings) (γ : ℝ) (X Y : ℤ → ℂ)
    (M w : ℝ) (hM : 0 ≤ M) (hw : 0 < w)
    (hX : ∀ j, ‖X j‖ ≤ M) (hY : ∀ j, ‖Y j‖ ≤ M)
    (hW : ∀ p, w ≤ ‖spliceForce α t γ X Y p‖) (j p : ℤ) :
    ‖approximateGreen α t γ X Y j p‖ ≤ (M*M/w)*expDecay γ (j-p) := by
  unfold approximateGreen
  rw [splicedStandingWave_eq_exp_min_max,norm_div]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
  have hp : 0 < ‖spliceForce α t γ X Y p‖ := hw.trans_le (hW p)
  have h : Real.exp (-γ*|((j-p : ℤ) : ℝ)|)*‖X (min j p)‖*‖Y (max j p)‖ ≤
      Real.exp (-γ*|((j-p : ℤ) : ℝ)|)*M*M :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hX (min j p)) (Real.exp_pos _).le) (hY (max j p))
      (norm_nonneg _) (by positivity)
  have he := div_le_div_of_nonneg_right h hp.le
  refine he.trans ?_
  dsimp only [expDecay]
  calc
    _ ≤ (Real.exp (-γ*|((j-p : ℤ) : ℝ)|)*M*M)/w :=
      div_le_div_of_nonneg_left (by positivity) hw (hW p)
    _ = _ := by ring

theorem rowGreenDefect_exp_bound (α : ℝ) (t : Hoppings) (E γ : ℝ) (X Y : ℤ → ℂ)
    (D M w : ℝ) (hD : 0 ≤ D) (hM : 0 ≤ M) (hw : 0 < w)
    (hX : ∀ j, ‖X j‖ ≤ M) (hY : ∀ j, ‖Y j‖ ≤ M)
    (hrX : ∀ j, ‖envelopeDefect α t E γ X j‖ ≤ D)
    (hrY : ∀ j, ‖envelopeDefect α t E (-γ) Y j‖ ≤ D)
    (hW : ∀ p, w ≤ ‖spliceForce α t γ X Y p‖) (j p : ℤ) :
    ‖rowGreenDefect α t E γ X Y j p‖ ≤ (D*M/w)*expDecay γ (j-p) := by
  have hp : 0 < ‖spliceForce α t γ X Y p‖ := hw.trans_le (hW p)
  have hn : spliceForce α t γ X Y p ≠ 0 := norm_pos_iff.mp hp
  apply (approximateGreen_entry_error α t E γ X Y D M hD hM hX hY hrX hrY j p hn).trans
  unfold expDecay
  rw [mul_comm (D*M/w)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hw (hW p))
    (Real.exp_pos _).le

/-- The row multiplication identity (E-J)K=1+error, verified
column by column then extended by the dense supported vectors. -/
theorem approximateGreen_operator_identity (α : ℝ) (t : Hoppings) (E γ : ℝ) (X Y : ℤ → ℂ)
    (hγ : 0 < γ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : ∀ j p, ‖approximateGreen α t γ X Y j p‖ ≤ A*expDecay γ (j-p))
    (hD : ∀ j p, ‖rowGreenDefect α t E γ X Y j p‖ ≤ B*expDecay γ (j-p)) :
    rowEnergyOperator α t E * exponentialKernelOperator _ γ A hA hK =
      1+exponentialKernelOperator _ γ B hB hD := by
  apply lp.ext_continuousLinearMap (p := 2) (by norm_num)
  intro p
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  funext j
  let KOp := exponentialKernelOperator (approximateGreen α t γ X Y) γ A hA hK
  let DOp := exponentialKernelOperator (rowGreenDefect α t E γ X Y) γ B hB hD
  change rowEnergyOperator α t E (KOp (lp.single 2 p z)) j =
    (lp.single 2 p z : Row) j + DOp (lp.single 2 p z) j
  have hEval (i : ℤ) : KOp (lp.single 2 p z) i = approximateGreen α t γ X Y i p*z :=
    exponentialKernelOperator_single _ _ _ hγ hA hK p z i
  have hD' : DOp (lp.single 2 p z) j = rowGreenDefect α t E γ X Y j p*z :=
    exponentialKernelOperator_single _ _ _ hγ hB hD p z j
  rw [rowEnergyOperator_apply,hD']
  unfold diagonalRowAction
  simp only [hEval]
  unfold rowGreenDefect diagonalRowAction
  by_cases hj : j = p
  · subst j
    rw [lp.single_apply_self,ite_eq_left rfl]
    ring
  · rw [lp.single_apply_ne (E := fun _ : ℤ => ℂ) _ _ _ hj,ite_eq_right hj]
    ring

private theorem isUnit_of_selfAdjoint_rightInverse (A G : RowOperator) (hA : IsSelfAdjoint A)
    (hG : A*G = 1) : IsUnit A := by
  have hL : star G*A = 1 := by simpa only [star_mul,hA.star_eq,star_one] using congrArg star hG
  have hGL : star G = G := by
    calc
      star G = star G*(A*G) := by rw [hG,mul_one]
      _ = G := by rw [← mul_assoc,hL,one_mul]
  exact ⟨⟨A,G,hG,hGL ▸ hL⟩,rfl⟩

/-- Schur correction of the manuscript's columns: K(1+error)⁻¹
is first a right inverse. Self-adjointness makes it a two-sided inverse. -/
theorem approximateGreen_corrected_inverse (α : ℝ) (t : Hoppings) (E γ : ℝ) (X Y : ℤ → ℂ)
    (hγ : 0 < γ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : ∀ j p, ‖approximateGreen α t γ X Y j p‖ ≤ A*expDecay γ (j-p))
    (hD : ∀ j p, ‖rowGreenDefect α t E γ X Y j p‖ ≤ B*expDecay γ (j-p))
    (hsmall : B*(1+2/(Real.exp γ-1)) < 1) :
    IsUnit (rowEnergyOperator α t E) := by
  let KOp := exponentialKernelOperator (approximateGreen α t γ X Y) γ A hA hK
  let DOp := exponentialKernelOperator (rowGreenDefect α t E γ X Y) γ B hB hD
  let R := B*(1+2/(Real.exp γ-1))
  have hR : 0 ≤ R := by
    have he : 1 < Real.exp γ := by simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr hγ : Real.exp (0:ℝ) < Real.exp γ)
    dsimp [R]
    positivity
  have hd₁ (j : ℤ) : (∑' p, ‖rowGreenDefect α t E γ X Y j p‖) ≤ R :=
    (exponentialKernel_abs_sums _ γ B hγ hB hD j).2.2.1
  have hd₂ (p : ℤ) : (∑' j, ‖rowGreenDefect α t E γ X Y j p‖) ≤ R :=
    (exponentialKernel_abs_sums _ γ B hγ hB hD p).2.2.2
  have hnorm : ‖DOp‖ < 1 := by
    have h := exponentialKernel_schur_bound _ γ B R R hγ hB hD hR hR hd₁ hd₂
    rw [← sq,Real.sqrt_sq hR] at h
    exact h.trans_lt hsmall
  have hunit : IsUnit (1+DOp) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one
      (x := -DOp) (by simpa only [norm_neg] using hnorm)
  have hRinv : rowEnergyOperator α t E * (KOp*Ring.inverse (1+DOp)) = 1 := by
    rw [← mul_assoc]
    change rowEnergyOperator α t E * KOp * Ring.inverse (1+DOp) = _
    rw [show rowEnergyOperator α t E*KOp = 1+DOp from
      approximateGreen_operator_identity α t E γ X Y hγ A B hA hB hK hD]
    exact Ring.mul_inverse_cancel _ hunit
  exact isUnit_of_selfAdjoint_rightInverse _ _ (rowEnergyOperator_selfAdjoint α t E) hRinv

#print axioms approximateGreen_operator_identity
#print axioms approximateGreen_corrected_inverse

theorem approximateGreen_corrected_inverse_eq (α : ℝ) (t : Hoppings) (E γ : ℝ) (X Y : ℤ → ℂ)
    (hγ : 0 < γ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : ∀ j p, ‖approximateGreen α t γ X Y j p‖ ≤ A*expDecay γ (j-p))
    (hD : ∀ j p, ‖rowGreenDefect α t E γ X Y j p‖ ≤ B*expDecay γ (j-p))
    (hsmall : B*(1+2/(Real.exp γ-1)) < 1) :
    Ring.inverse (rowEnergyOperator α t E) =
      exponentialKernelOperator _ γ A hA hK *
        Ring.inverse (1+exponentialKernelOperator _ γ B hB hD) := by
  let KOp := exponentialKernelOperator (approximateGreen α t γ X Y) γ A hA hK
  let DOp := exponentialKernelOperator (rowGreenDefect α t E γ X Y) γ B hB hD
  have h₁ := approximateGreen_corrected_inverse α t E γ X Y hγ A B hA hB hK hD hsmall
  have hd : ‖DOp‖ < 1 := (exponentialKernelOperator_norm_bound _ γ B hγ hB hD).trans_lt hsmall
  have hd' : IsUnit (1+DOp) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (x := -DOp)
      (by simpa only [norm_neg] using hd)
  have ht : rowEnergyOperator α t E * (KOp*Ring.inverse (1+DOp)) = 1 := by
    rw [← mul_assoc,show rowEnergyOperator α t E*KOp = 1+DOp from
      approximateGreen_operator_identity α t E γ X Y hγ A B hA hB hK hD]
    exact Ring.mul_inverse_cancel _ hd'
  change Ring.inverse (rowEnergyOperator α t E) = _
  calc
    _ = Ring.inverse (rowEnergyOperator α t E) * 1 := (mul_one _).symm
    _ = Ring.inverse (rowEnergyOperator α t E) *
        (rowEnergyOperator α t E * (KOp*Ring.inverse (1+DOp))) :=
      congrArg (fun z => Ring.inverse (rowEnergyOperator α t E)*z) ht.symm
    _ = KOp*Ring.inverse (1+DOp) := by
      rw [← mul_assoc,Ring.inverse_mul_cancel _ h₁,one_mul]

#print axioms approximateGreen_corrected_inverse_eq

end ExtendedHarper
