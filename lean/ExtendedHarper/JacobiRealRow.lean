import ExtendedHarper.JacobiBondGauge
import ExtendedHarper.UndividedTransfer
import ExtendedHarper.JacobiSiteMeasure

/-! Apply the row phase gauge to the actual restoring row. The cut
bonds remain zero and the site spectral probability at the origin
is preserved. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set
open scoped ComplexConjugate

theorem eastwardBond_eq_analyticBond (α C D x y s φ : ℝ) (j : ℤ) :
    eastwardBond α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j =
      complexBond C D x s α ((φ+2*(j : ℝ)*Real.pi*α : ℝ) : ℂ) := by
  have h₁ : eastwardWeight α j (1,-1) (φ : AddCircle PhasePeriod) =
      Reflection.phase (-(φ+2*(j : ℝ)*Real.pi*α+Real.pi*α)) := by
    rw [← show blockHopPhase α 0 φ j (1,-1) =
        eastwardWeight α j (1,-1) (φ : AddCircle PhasePeriod) by
      simpa [Reflection.phase] using blockHopPhase_eq_eastward α 0 φ j (1,-1)]
    unfold blockHopPhase
    congr 1
    push_cast
    ring
  have h₂ : eastwardWeight α j (1,1) (φ : AddCircle PhasePeriod) =
      Reflection.phase (φ+2*(j : ℝ)*Real.pi*α+Real.pi*α) := by
    rw [← show blockHopPhase α 0 φ j (1,1) =
        eastwardWeight α j (1,1) (φ : AddCircle PhasePeriod) by
      simpa [Reflection.phase] using blockHopPhase_eq_eastward α 0 φ j (1,1)]
    unfold blockHopPhase
    congr 1
    push_cast
    ring
  rw [complexBond_eq_circuit,eastwardBond,h₁,h₂]
  rfl

set_option linter.unusedSimpArgs false in
theorem eastwardSiteEnergy_eq_cosine (α C D x y s φ : ℝ) (j : ℤ) :
    eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j =
      2*(s*y)*Real.cos (φ+2*(j : ℝ)*Real.pi*α) := by
  have hw : eastwardWeight α j (0,1) (φ : AddCircle PhasePeriod) =
      Reflection.phase (φ+2*(j : ℝ)*Real.pi*α) := by
    rw [← show blockHopPhase α 0 φ j (0,1) =
        eastwardWeight α j (0,1) (φ : AddCircle PhasePeriod) by
      simpa [Reflection.phase] using blockHopPhase_eq_eastward α 0 φ j (0,1)]
    unfold blockHopPhase
    norm_num
  rw [eastwardSiteEnergy,hw]
  change 2*(s*y)*(Reflection.phase (φ+2*(j : ℝ)*Real.pi*α)).re = _
  have hr (r : ℝ) : (Reflection.phase r).re = Real.cos r := by
    unfold Reflection.phase
    rw [Complex.exp_ofReal_mul_I]
    simp [← Complex.ofReal_cos]
  rw [hr]

private def realBondBound (t : Hoppings) : ℝ := |t.east|+|t.southeast|+|t.northeast|

private theorem eastwardBond_bound' (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℤ) :
    ‖eastwardBond α t φ j‖ ≤ realBondBound t := by
  unfold eastwardBond realBondBound
  calc
    _ ≤ (‖(t.east : ℂ)‖+‖(t.southeast : ℂ)*eastwardWeight α j (1,-1) φ‖)+
        ‖(t.northeast : ℂ)*eastwardWeight α j (1,1) φ‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = _ := by simp [eastwardWeight_norm,Real.norm_eq_abs]

private theorem eastwardSite_bound' (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℤ) :
    ‖(eastwardSiteEnergy α t φ j : ℂ)‖ ≤ 2*|t.north| := by
  rw [eastwardSiteEnergy,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  have hh := Complex.abs_re_le_norm (eastwardWeight α j (0,1) φ)
  rw [eastwardWeight_norm] at hh
  nlinarith [abs_nonneg t.north, mul_nonneg (abs_nonneg t.north) (sub_nonneg.mpr hh)]

private def modulusForward (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) : RowOperator :=
  weightedRowShift 1 (fun j => (‖eastwardBond α t φ j‖ : ℂ)) (realBondBound t)
    (by unfold realBondBound; positivity) (fun j => by simpa using eastwardBond_bound' α t φ j)

private def modulusOnsite (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) : RowOperator :=
  weightedRowShift 0 (fun j => (eastwardSiteEnergy α t φ j : ℂ)) (2*|t.north|)
    (by positivity) (eastwardSite_bound' α t φ)

def eastwardModulusRow (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) : RowOperator :=
  (modulusForward α t φ).adjoint+modulusOnsite α t φ+modulusForward α t φ

theorem eastwardModulusRow_apply (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (f : Row) (j : ℤ) :
    eastwardModulusRow α t φ f j = (‖eastwardBond α t φ (j-1)‖ : ℂ)*f (j-1)+
      (eastwardSiteEnergy α t φ j : ℂ)*f j+(‖eastwardBond α t φ j‖ : ℂ)*f (j+1) := by
  simp [eastwardModulusRow,modulusForward,modulusOnsite,weightedRowShift_adjoint,sub_eq_add_neg]

theorem eastwardModulusRow_selfAdjoint (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) :
    IsSelfAdjoint (eastwardModulusRow α t φ) := by
  have hon : (modulusOnsite α t φ).adjoint = modulusOnsite α t φ := by
    unfold modulusOnsite
    rw [weightedRowShift_adjoint]
    ext f j
    simp
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp [eastwardModulusRow,hon,add_comm,add_assoc]

theorem eastward_modulus_intertwining (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) :
    bondGaugeOperator (eastwardBond α t φ) * eastwardJacobiOperator α t φ =
      eastwardModulusRow α t φ * bondGaugeOperator (eastwardBond α t φ) :=
  bondGauge_intertwines (eastwardBond α t φ) (eastwardSiteEnergy α t φ)
    (eastwardJacobiOperator_apply α t φ) (eastwardModulusRow_apply α t φ)

theorem eastward_modulusRowMeasure_eq (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) :
    eastwardRowMeasure α t φ =
      rowEnergyMeasure (eastwardModulusRow α t φ) (eastwardModulusRow_selfAdjoint α t φ) := by
  let A := eastwardJacobiOperator α t φ
  let B := eastwardModulusRow α t φ
  let hA := eastwardJacobiOperator_selfAdjoint α t φ
  let hB := eastwardModulusRow_selfAdjoint α t φ
  let M := max ‖A‖ ‖B‖ * ‖(1 : RowOperator)‖
  have hmem (J : RowOperator) (hJ : IsSelfAdjoint J) (hJb : ‖J‖ ≤ max ‖A‖ ‖B‖) :
      ∀ᵐ e ∂rowEnergyMeasure J hJ, e ∈ Set.Icc (-M) M := by
    rw [rowEnergyMeasure]
    apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).2
    exact Eventually.of_forall fun e => abs_le.mp
      ((by simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_mul_of_mem e.property :
        |e.val| ≤ ‖J‖*‖(1 : RowOperator)‖).trans (mul_le_mul_of_nonneg_right hJb (norm_nonneg _)))
  change rowEnergyMeasure A hA = rowEnergyMeasure B hB
  apply compact_probability_eq_of_moments _ _ M (hmem A hA (le_max_left _ _)) (hmem B hB (le_max_right _ _))
  intro n
  rw [integral_rowEnergyMeasure_continuous A hA _ (by fun_prop),cfc_pow_id (R := ℝ) _ n hA,
    integral_rowEnergyMeasure_continuous B hB _ (by fun_prop),cfc_pow_id (R := ℝ) _ n hB]
  change (inner ℂ rowOrigin ((A^n) rowOrigin)).re = (inner ℂ rowOrigin ((B^n) rowOrigin)).re
  rw [rowOrigin,lp.inner_single_left,lp.inner_single_left]
  exact congrArg (fun z : ℂ => (z * star (1 : ℂ)).re) (bondGauge_pow_diagonal (eastwardBond α t φ)
    (eastward_modulus_intertwining α t φ) n 0)

#print axioms eastward_modulusRowMeasure_eq

end ExtendedHarper
