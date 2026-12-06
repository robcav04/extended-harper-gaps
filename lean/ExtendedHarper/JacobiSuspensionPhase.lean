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

#print axioms rowUnstableData_shift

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

def eastwardDFZMatrix (α : ℝ) (t : Hoppings) (E : ℝ) (z : AddCircle PhasePeriod × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  jacobiSuspensionMatrix E (eastwardSiteEnergy α t z.1 0)
    ‖eastwardBond α t z.1 (-1)‖ ‖eastwardBond α t z.1 0‖ z.2

def eastwardDFZLocalValue (α : ℝ) (t : Hoppings) (E : ℝ) (z : AddCircle PhasePeriod × ℝ) : ℂ :=
  realProjectiveValue ((eastwardDFZMatrix α t E z).mulVec (rowUnstableData (eastwardModulusRow α t z.1) E 0))

private theorem eastwardDFZMatrix_continuous (α : ℝ) (t : Hoppings) (E : ℝ) :
    Continuous (eastwardDFZMatrix α t E) :=
  jacobiSuspensionMatrix_continuous continuous_const
    ((eastwardSite_continuous_phase α t 0).comp continuous_fst)
    ((eastwardBond_continuous_phase α t (-1)).norm.comp continuous_fst)
    ((eastwardBond_continuous_phase α t 0).norm.comp continuous_fst) continuous_snd

theorem eastwardDFZLocalValue_at_one (α : ℝ) (hα : Irrational α) (t : Hoppings) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) (φ : AddCircle PhasePeriod) :
    eastwardDFZLocalValue α t E (φ,1) =
      eastwardDFZLocalValue α t E (φ+longitudinalRotation α 1,0) := by
  let J := eastwardModulusRow α t φ
  let K := eastwardModulusRow α t (φ+longitudinalRotation α 1)
  have hJ : (E : ℂ) ∉ spectrum ℂ J := by rwa [eastwardModulusRow_spectrum α hα]
  have hK : (E : ℂ) ∉ spectrum ℂ K := by rwa [eastwardModulusRow_spectrum α hα]
  have hshift := rowUnstableData_shift hJ hK 1
    (eastwardModulusRow_rotate_apply α t φ 1) 0
  have hT := rowUnstableData_invariant hJ (eastwardModulusRow_selfAdjoint α t φ)
    (a := fun j => ‖eastwardBond α t φ j‖) (b := eastwardSiteEnergy α t φ)
    (eastwardModulusRow_apply α t φ) (|t.east|+|t.southeast|+|t.northeast|) (fun j => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact eastwardBond_norm_uniform α t φ j) 0
  obtain ⟨c,hc,he⟩ := hT
  simp only [eastwardDFZLocalValue,eastwardDFZMatrix,jacobiSuspensionMatrix_one,jacobiSuspensionMatrix_zero,
    Matrix.one_mulVec]
  change realProjectiveValue ((jacobiDFZTransfer E (eastwardSiteEnergy α t φ 0)
    ‖eastwardBond α t φ (-1)‖ ‖eastwardBond α t φ 0‖).mulVec (rowUnstableData J E 0)) =
      realProjectiveValue (rowUnstableData K E 0)
  simp only [zero_sub,zero_add] at he hshift
  rw [he,hshift,realProjectiveValue_smul _ hc]

theorem eastwardDFZLocalValue_continuous (α : ℝ) (hα : Irrational α) (t : Hoppings) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) :
    ContinuousOn (eastwardDFZLocalValue α t E) (Set.univ ×ˢ Icc (0 : ℝ) 1) := by
  let J := eastwardModulusRow α t
  let M := eastwardDFZMatrix α t E
  let U := fun φ => rowUnstableData (J φ) E 0
  let A := fun φ j => ‖eastwardBond α t φ j‖
  let B := eastwardSiteEnergy α t
  have hJ (φ) : (E : ℂ) ∉ spectrum ℂ (J φ) := by rwa [eastwardModulusRow_spectrum α hα]
  have hsa (φ) : IsSelfAdjoint (J φ) := eastwardModulusRow_selfAdjoint α t φ
  have hrow (φ) := eastwardModulusRow_apply α t φ
  have hU (φ) : U φ ≠ 0 := rowUnstableData_ne_zero (hJ φ) (hsa φ) (a := A φ) (b := B φ) (hrow φ) 0
  let C := |t.east|+|t.southeast|+|t.northeast|
  have hbound (φ) (j) : |A φ j| ≤ C := by simpa [A,C] using eastwardBond_norm_uniform α t φ j
  intro z hz
  let k := rowUnstableSource (J z.1) E 0
  let f := fun w : AddCircle PhasePeriod × ℝ => rowRealBoundary (J w.1) E k 0
  have hc : ContinuousAt f z := (rowRealBoundary_continuousAt
    ((eastwardModulusRow_continuous α t).continuousAt (x := z.1)) (hJ z.1) k 0).comp continuous_fst.continuousAt
  have he : f z = U z.1 := rfl
  have hm : M z *ᵥ f z ≠ 0 := by
    rw [he]
    by_cases h₁ : z.2 = 1
    · have hi := rowUnstableData_invariant (hJ z.1) (hsa z.1) (a := A z.1) (b := B z.1) (hrow z.1) C (hbound z.1) 0
      obtain ⟨c,hc,hw⟩ := hi
      change (jacobiSuspensionMatrix E (B z.1 0) (A z.1 (-1)) (A z.1 0) z.2).mulVec (U z.1) ≠ 0
      simp only [zero_sub,zero_add] at hw
      rw [h₁,jacobiSuspensionMatrix_one]
      unfold U
      rw [hw]
      exact smul_ne_zero hc (rowUnstableData_ne_zero (hJ z.1) (hsa z.1) (a := A z.1) (b := B z.1) (hrow z.1) 1)
    · have hd : (M z).det ≠ 0 := (jacobiSuspension_det_pos (norm_nonneg _) (norm_nonneg _)
        (lt_of_le_of_ne hz.2.2 h₁)).ne'
      intro hz₀
      have he₀ : (M z).mulVec (0 : Fin 2 → ℝ) = 0 := by simp
      exact hU z.1 (Matrix.mulVec_injective_of_det_ne_zero hd (hz₀.trans he₀.symm))
  have hMf : ContinuousAt (fun w => (M w).mulVec (f w)) z := by
    rw [continuousAt_pi]
    intro i
    have hentry (j : Fin 2) : ContinuousAt (fun w => M w i j * f w j) z :=
      (((continuous_apply j).comp ((continuous_apply i).comp
        (eastwardDFZMatrix_continuous α t E))).continuousAt).mul ((continuous_apply j).continuousAt.comp hc)
    simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.add_def] using (hentry 0).add (hentry 1)
  have hlocal₀ := (show ContinuousAt realProjectiveValue ((fun w => (M w).mulVec (f w)) z)
    from realProjectiveValue_continuousAt hm).comp (x := z) hMf
  have hlocal : ContinuousAt (fun w => realProjectiveValue ((M w).mulVec (f w))) z := hlocal₀
  apply hlocal.continuousWithinAt.congr_of_eventuallyEq _ ?_
  · have hnz : ∀ᶠ w in 𝓝 z, f w ≠ 0 := hc.eventually_ne (he.symm ▸ hU z.1)
    filter_upwards [hnz.filter_mono nhdsWithin_le_nhds] with w hw
    have hd := realBoundary_det_eq_zero (hE := hJ w.1) (a := A w.1) (b := B w.1) (hrow w.1) C (hbound w.1)
      (rowUnstableSource_ge (J w.1) E 0) (rowUnstableSource_ge (J z.1) E 0)
    obtain ⟨c,hc,he⟩ := eq_nonzero_smul_of_det_zero (hU w.1) hw hd
    change U w.1 = c • f w at he
    change realProjectiveValue ((M w).mulVec (U w.1)) = realProjectiveValue ((M w).mulVec (f w))
    rw [he,Matrix.mulVec_smul,realProjectiveValue_smul _ hc]
  · change realProjectiveValue ((M z).mulVec (U z.1)) = realProjectiveValue ((M z).mulVec (f z))
    rw [he]

#print axioms eastwardDFZLocalValue_continuous
#print axioms eastwardDFZLocalValue_at_one

theorem eastwardDFZLocalValue_norm (α : ℝ) (hα : Irrational α) (t : Hoppings) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    (φ : AddCircle PhasePeriod) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖eastwardDFZLocalValue α t E (φ,u)‖ = 1 := by
  let J := eastwardModulusRow α t
  let U := fun φ => rowUnstableData (J φ) E 0
  have hJ (φ) : (E : ℂ) ∉ spectrum ℂ (J φ) := by rwa [eastwardModulusRow_spectrum α hα]
  have hU (φ) : U φ ≠ 0 :=
    rowUnstableData_ne_zero (hJ φ) (eastwardModulusRow_selfAdjoint α t φ)
      (a := fun j => ‖eastwardBond α t φ j‖) (b := eastwardSiteEnergy α t φ)
      (eastwardModulusRow_apply α t φ) 0
  by_cases he : u = 1
  · rw [he,eastwardDFZLocalValue_at_one α hα t E hE]
    simpa only [eastwardDFZLocalValue,eastwardDFZMatrix,jacobiSuspensionMatrix_zero,Matrix.one_mulVec]
      using realProjectiveValue_norm (hU (φ+longitudinalRotation α 1))
  · have hd : (eastwardDFZMatrix α t E (φ,u)).det ≠ 0 :=
      (jacobiSuspension_det_pos (norm_nonneg _) (norm_nonneg _) (lt_of_le_of_ne hu.2 he)).ne'
    apply realProjectiveValue_norm
    intro hz
    apply hU φ
    exact Matrix.mulVec_injective_of_det_ne_zero hd (hz.trans (by simp))

#print axioms eastwardDFZLocalValue_norm
end ExtendedHarper
