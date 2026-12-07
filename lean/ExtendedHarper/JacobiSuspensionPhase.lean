import ExtendedHarper.JacobiProjective

/-! The zero-phase Green data after a phase rotation are the shifted
data of the original row, including exactly at a cut. -/

noncomputable section
open Set Filter Topology Matrix
namespace ExtendedHarper
set_option maxHeartbeats 1200000

theorem eastwardModulusRow_rotate_apply (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    (m : ℤ) (v : Row) :
    eastwardModulusRow α t (φ+longitudinalRotation α m) (longitudinalShift m v) =
      longitudinalShift m (eastwardModulusRow α t φ v) := by
  ext j
  simp only [longitudinalShift_apply,eastwardModulusRow_apply,eastwardSiteEnergy,eastwardBond,eastwardWeight_rotate]
  rw [show j-1+m = j+m-1 by omega,show j+1+m = j+m+1 by omega]

theorem rowSource_shift (k m : ℤ) :
    longitudinalShift m (rowSource (k+m)) = rowSource k := by
  ext j
  rw [longitudinalShift_apply]
  by_cases hj : j = k
  · subst j
    simp [rowSource]
  · have hh : j+m ≠ k+m := by omega
    simp [rowSource,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hh]

theorem rowGapColumn_shift {J K : RowOperator} {E : ℝ}
    (hJ : (E : ℂ) ∉ spectrum ℂ J) (hK : (E : ℂ) ∉ spectrum ℂ K)
    (m : ℤ) (h : ∀ v : Row, K (longitudinalShift m v) = longitudinalShift m (J v)) (k : ℤ) :
    rowGapColumn K E k = longitudinalShift m (rowGapColumn J E (k+m)) := by
  let S := longitudinalShift m
  let A := algebraMap ℂ RowOperator (E : ℂ)-K
  have hA (f : Row) : A f = (E : ℂ) • f-K f := by
    unfold A
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have h₁ : A (rowGapColumn K E k) = rowSource k := by
    rw [hA,rowGapColumn_source hK]
  have h₂ : A (S (rowGapColumn J E (k+m))) = rowSource k := by
    rw [hA,show K (S (rowGapColumn J E (k+m))) = S (J (rowGapColumn J E (k+m))) from h _,
      ← map_smul,← map_sub,rowGapColumn_source hJ,rowSource_shift]
  let u := (spectrum.notMem_iff.mp hK).unit
  have hu : (u : RowOperator) = A := (spectrum.notMem_iff.mp hK).unit_spec
  have hh := congrArg (fun w : Row => (↑u⁻¹ : RowOperator) w) (h₁.trans h₂.symm)
  change ((↑u⁻¹ : RowOperator)*A) (rowGapColumn K E k) =
    ((↑u⁻¹ : RowOperator)*A) (S (rowGapColumn J E (k+m))) at hh
  rwa [← hu,Units.inv_mul,one_apply_eq_self,one_apply_eq_self] at hh

theorem rowUnstableData_shift {J K : RowOperator} {E : ℝ}
    (hJ : (E : ℂ) ∉ spectrum ℂ J) (hK : (E : ℂ) ∉ spectrum ℂ K)
    (m : ℤ) (h : ∀ v : Row, K (longitudinalShift m v) = longitudinalShift m (J v)) (j : ℤ) :
    rowUnstableData K E j = rowUnstableData J E (j+m) := by
  have hh (k n : ℤ) : rowRealBoundary K E k n = rowRealBoundary J E (k+m) (n+m) := by
    rw [rowRealBoundary,rowRealBoundary,rowGapColumn_shift hJ hK m h k,
      longitudinalShift_apply,longitudinalShift_apply,show n-1+m = n+m-1 by omega]
  unfold rowUnstableData rowUnstableSource
  rw [hh j j]
  split_ifs
  · rw [hh,show j+1+m = j+m+1 by omega]
  · exact hh j j

theorem eastwardBond_continuous_phase (α : ℝ) (t : Hoppings) (j : ℤ) :
    Continuous (fun φ : AddCircle PhasePeriod => eastwardBond α t φ j) := by
  unfold eastwardBond eastwardWeight
  exact (continuous_const.add (((fourier (-1)).continuous.const_mul _).const_mul _)).add
    (((fourier 1).continuous.const_mul _).const_mul _)

theorem eastwardSite_continuous_phase (α : ℝ) (t : Hoppings) (j : ℤ) :
    Continuous (fun φ : AddCircle PhasePeriod => eastwardSiteEnergy α t φ j) := by
  unfold eastwardSiteEnergy eastwardWeight
  exact (Complex.continuous_re.comp ((fourier 1).continuous.const_mul _)).const_mul _

theorem eastwardBond_norm_uniform (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℤ) :
    ‖eastwardBond α t φ j‖ ≤ |t.east|+|t.southeast|+|t.northeast| := by
  unfold eastwardBond
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp [eastwardWeight_norm,Real.norm_eq_abs]

end ExtendedHarper
