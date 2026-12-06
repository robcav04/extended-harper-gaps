import ExtendedHarper.JacobiRealRow
import ExtendedHarper.DirectIntegralSpectrum

/-! The modulus-gauged Jacobi family has the common plane spectrum,
and its resolvent depends continuously on the phase even at a cut. -/

noncomputable section
open Set Filter Topology
open scoped ComplexConjugate
namespace ExtendedHarper
set_option maxHeartbeats 260000

private theorem bondGauge_adj_apply (β : ℤ → ℂ) (f : Row) (j : ℤ) :
    (bondGaugeOperator β).adjoint f j = conj (bondGauge β j)*f j := by
  unfold bondGaugeOperator
  rw [weightedRowShift_adjoint]
  simp

def bondGaugeUnit (β : ℤ → ℂ) : RowOperatorˣ where
  val := bondGaugeOperator β
  inv := (bondGaugeOperator β).adjoint
  val_inv := by
    ext f j
    change bondGaugeOperator β ((bondGaugeOperator β).adjoint f) j = f j
    rw [bondGaugeOperator_apply,bondGauge_adj_apply,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,bondGauge_norm]
    norm_num
  inv_val := by
    ext f j
    change (bondGaugeOperator β).adjoint (bondGaugeOperator β f) j = f j
    rw [bondGauge_adj_apply,bondGaugeOperator_apply,← mul_assoc,Complex.conj_mul',bondGauge_norm]
    norm_num

theorem eastwardModulusRow_spectrum (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (φ : AddCircle PhasePeriod) :
    spectrum ℂ (eastwardModulusRow α t φ) = spectrum ℂ (hamiltonian α t) := by
  let u := bondGaugeUnit (eastwardBond α t φ)
  have he : (u : RowOperator)*eastwardJacobiOperator α t φ =
      eastwardModulusRow α t φ*u := eastward_modulus_intertwining α t φ
  have hq := congrArg (fun A : RowOperator => A*(↑u⁻¹ : RowOperator)) he
  simp only [mul_assoc,Units.mul_inv,mul_one] at hq
  rw [← hq,← mul_assoc,spectrum.units_conjugate,eastwardJacobi_spectrum_eq_plane α hα]

theorem eastwardModulusRow_samples (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℤ) :
    eastwardSiteEnergy α t φ j = eastwardSiteEnergy α t (φ+longitudinalRotation α j) 0 ∧
    ‖eastwardBond α t φ j‖ = ‖eastwardBond α t (φ+longitudinalRotation α j) 0‖ := by
  simp only [eastwardBond,eastwardSiteEnergy,eastwardWeight_rotate,zero_add,and_self]

private theorem row_entry_norm_le (A : RowOperator) (j k : ℤ) :
    ‖A (lp.single 2 k (1 : ℂ)) j‖ ≤ ‖A‖ := by
  let d : Row := lp.single 2 k 1
  change ‖A d j‖ ≤ ‖A‖
  have he : ‖d‖ = 1 := by
    unfold d
    rw [lp.norm_single (show (0 : ENNReal) < 2 by norm_num),norm_one]
  have h₁ : ‖A d j‖ ≤ ‖A d‖ :=
    lp.norm_apply_le_norm (show (2 : ENNReal) ≠ 0 by norm_num) (A d) j
  have h₂ := A.le_opNorm d
  rw [he,mul_one] at h₂
  exact h₁.trans h₂

theorem eastwardModulusRow_norm_sub_le (α : ℝ) (t : Hoppings) (φ ψ : AddCircle PhasePeriod) :
    ‖eastwardModulusRow α t φ-eastwardModulusRow α t ψ‖ ≤
      3*‖eastwardJacobiOperator α t φ-eastwardJacobiOperator α t ψ‖ := by
  let A := eastwardJacobiOperator α t φ-eastwardJacobiOperator α t ψ
  let B := ‖A‖
  let a (j : ℤ) : ℂ := ((‖eastwardBond α t φ j‖-‖eastwardBond α t ψ j‖ : ℝ) : ℂ)
  let b (j : ℤ) : ℂ := ((eastwardSiteEnergy α t φ j-eastwardSiteEnergy α t ψ j : ℝ) : ℂ)
  have hb (j : ℤ) : ‖b j‖ ≤ B := by
    have he := row_entry_norm_le A j j
    change ‖(eastwardJacobiOperator α t φ-eastwardJacobiOperator α t ψ) (lp.single 2 j (1 : ℂ)) j‖ ≤ B at he
    simpa [b,sub_apply,lp.coeFn_sub,Pi.sub_apply,eastwardJacobiOperator_apply,jacobiRowAction,
      Pi.single_eq_of_ne (show j-1 ≠ j by omega),Pi.single_eq_of_ne (show j+1 ≠ j by omega)] using he
  have ha (j : ℤ) : ‖a j‖ ≤ B := by
    have he := row_entry_norm_le A j (j+1)
    change ‖(eastwardJacobiOperator α t φ-eastwardJacobiOperator α t ψ)
      (lp.single 2 (j+1) (1 : ℂ)) j‖ ≤ B at he
    have he' : ‖eastwardBond α t φ j-eastwardBond α t ψ j‖ ≤ B := by
      simpa [sub_apply,lp.coeFn_sub,Pi.sub_apply,eastwardJacobiOperator_apply,jacobiRowAction,
        Pi.single_eq_of_ne (show j-1 ≠ j+1 by omega),Pi.single_eq_of_ne (show j ≠ j+1 by omega)] using he
    change ‖((‖eastwardBond α t φ j‖-‖eastwardBond α t ψ j‖ : ℝ) : ℂ)‖ ≤ B
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans he'
  let U := weightedRowShift 1 a B (norm_nonneg _) ha
  let V := weightedRowShift 0 b B (norm_nonneg _) hb
  have hU : ‖U‖ ≤ B := weightedRowShift_norm_le .. 
  have hV : ‖V‖ ≤ B := weightedRowShift_norm_le ..
  let W := weightedRowShift (-1) (fun j => a (j-1)) B (norm_nonneg _) (fun j => ha (j-1))
  have hW : ‖W‖ ≤ B := weightedRowShift_norm_le ..
  have he : eastwardModulusRow α t φ-eastwardModulusRow α t ψ = W+V+U := by
    ext f j
    simp only [add_apply,lp.coeFn_add,Pi.add_apply,sub_apply,lp.coeFn_sub,Pi.sub_apply,
      eastwardModulusRow_apply,W,V,U,weightedRowShift_apply,add_zero,a,b,Complex.ofReal_sub]
    simp only [sub_eq_add_neg]
    ring
  rw [he]
  calc
    _ ≤ ‖W+V‖+‖U‖ := norm_add_le _ _
    _ ≤ ‖W‖+‖V‖+‖U‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by change _ ≤ 3*B; linarith

theorem eastwardModulusRow_continuous (α : ℝ) (t : Hoppings) :
    Continuous (eastwardModulusRow α t) := by
  apply continuous_iff_continuousAt.mpr
  intro φ
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he := tendsto_iff_dist_tendsto_zero.mp ((eastwardJacobiOperator_continuous α t).continuousAt (x := φ))
  have h := he.const_mul (3 : ℝ)
  rw [mul_zero] at h
  apply squeeze_zero (fun _ => dist_nonneg) _ h
  intro ψ
  rw [dist_eq_norm,dist_eq_norm]
  exact eastwardModulusRow_norm_sub_le α t ψ φ

#print axioms eastwardModulusRow_spectrum
#print axioms eastwardModulusRow_continuous
end ExtendedHarper
