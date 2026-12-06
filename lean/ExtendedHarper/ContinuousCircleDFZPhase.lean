import ExtendedHarper.ContinuousCircleJacobi

/-! The local projective DFZ suspension of an arbitrary continuous
nonnegative bond and continuous real site sampler. In particular it is
defined across cuts, where its time-one transfer can be singular. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology Matrix
local notation "𝕋" => AddCircle PhasePeriod
set_option maxHeartbeats 1200000

def continuousCircleDFZMatrix (α : ℝ) (a b : C(𝕋, ℝ)) (E : ℝ) (z : 𝕋 × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  jacobiSuspensionMatrix E (continuousCircleSample α b z.1 0)
    (continuousCircleSample α a z.1 (-1)) (continuousCircleSample α a z.1 0) z.2

def continuousCircleDFZLocalValue (α : ℝ) (a b : C(𝕋, ℝ)) (E : ℝ) (z : 𝕋 × ℝ) : ℂ :=
  realProjectiveValue ((continuousCircleDFZMatrix α a b E z).mulVec (rowUnstableData (continuousCircleJacobi α a b z.1) E 0))

private theorem continuousCircleDFZMatrix_continuous (α : ℝ) (a b : C(𝕋, ℝ)) (E : ℝ) :
    Continuous (continuousCircleDFZMatrix α a b E) :=
  jacobiSuspensionMatrix_continuous continuous_const
    ((continuous_circleSample α b 0).comp continuous_fst)
    ((continuous_circleSample α a (-1)).comp continuous_fst)
    ((continuous_circleSample α a 0).comp continuous_fst) continuous_snd

theorem continuousCircleDFZLocalValue_at_one (α : ℝ) (a b : C(𝕋, ℝ)) (E : ℝ)
    (hE : ∀ φ, (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ)) (φ : 𝕋) :
    continuousCircleDFZLocalValue α a b E (φ,1) =
      continuousCircleDFZLocalValue α a b E (φ+longitudinalRotation α 1,0) := by
  let J := continuousCircleJacobi α a b φ
  let K := continuousCircleJacobi α a b (φ+longitudinalRotation α 1)
  have hJ : (E : ℂ) ∉ spectrum ℂ J := hE _
  have hK : (E : ℂ) ∉ spectrum ℂ K := hE _
  have hshift := rowUnstableData_shift hJ hK 1
    (continuousCircleJacobi_rotate_apply α a b φ 1) 0
  have hT := rowUnstableData_invariant hJ (continuousCircleJacobi_selfAdjoint α a b φ)
    (a := continuousCircleSample α a φ) (b := continuousCircleSample α b φ)
    (continuousCircleJacobi_apply α a b φ) ‖a‖ (continuousCircleSample_abs_le α a φ) 0
  obtain ⟨c,hc,he⟩ := hT
  simp only [continuousCircleDFZLocalValue,continuousCircleDFZMatrix,jacobiSuspensionMatrix_one,jacobiSuspensionMatrix_zero,
    Matrix.one_mulVec]
  change realProjectiveValue ((jacobiDFZTransfer E (continuousCircleSample α b φ 0)
    (continuousCircleSample α a φ (-1)) (continuousCircleSample α a φ 0)).mulVec (rowUnstableData J E 0)) =
      realProjectiveValue (rowUnstableData K E 0)
  simp only [zero_sub,zero_add] at he hshift
  rw [he,hshift,realProjectiveValue_smul _ hc]

theorem continuousCircleDFZLocalValue_continuous (α : ℝ) (a b : C(𝕋, ℝ)) (E : ℝ)
    (ha : ∀ φ, 0 ≤ a φ) (hE : ∀ φ, (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ)) :
    ContinuousOn (continuousCircleDFZLocalValue α a b E) (Set.univ ×ˢ Icc (0 : ℝ) 1) := by
  let J := continuousCircleJacobi α a b
  let M := continuousCircleDFZMatrix α a b E
  let U := fun φ => rowUnstableData (J φ) E 0
  let A := continuousCircleSample α a
  let B := continuousCircleSample α b
  have hJ (φ) : (E : ℂ) ∉ spectrum ℂ (J φ) := hE _
  have hsa (φ) : IsSelfAdjoint (J φ) := continuousCircleJacobi_selfAdjoint α a b φ
  have hrow (φ) := continuousCircleJacobi_apply α a b φ
  have hU (φ) : U φ ≠ 0 := rowUnstableData_ne_zero (hJ φ) (hsa φ) (a := A φ) (b := B φ) (hrow φ) 0
  let C := ‖a‖
  have hbound (φ) (j) : |A φ j| ≤ C := continuousCircleSample_abs_le α a φ j
  intro z hz
  let k := rowUnstableSource (J z.1) E 0
  let f := fun w : AddCircle PhasePeriod × ℝ => rowRealBoundary (J w.1) E k 0
  have hc : ContinuousAt f z := (rowRealBoundary_continuousAt
    ((continuous_continuousCircleJacobi α a b).continuousAt (x := z.1)) (hJ z.1) k 0).comp continuous_fst.continuousAt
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
    · have hd : (M z).det ≠ 0 := (jacobiSuspension_det_pos (continuousCircleSample_nonneg α a ha z.1 (-1))
        (continuousCircleSample_nonneg α a ha z.1 0)
        (lt_of_le_of_ne hz.2.2 h₁)).ne'
      intro hz₀
      have he₀ : (M z).mulVec (0 : Fin 2 → ℝ) = 0 := by simp
      exact hU z.1 (Matrix.mulVec_injective_of_det_ne_zero hd (hz₀.trans he₀.symm))
  have hMf : ContinuousAt (fun w => (M w).mulVec (f w)) z := by
    rw [continuousAt_pi]
    intro i
    have hentry (j : Fin 2) : ContinuousAt (fun w => M w i j * f w j) z :=
      (((continuous_apply j).comp ((continuous_apply i).comp
        (continuousCircleDFZMatrix_continuous α a b E))).continuousAt).mul ((continuous_apply j).continuousAt.comp hc)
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

#print axioms continuousCircleDFZLocalValue_continuous
#print axioms continuousCircleDFZLocalValue_at_one

theorem continuousCircleDFZLocalValue_norm (α : ℝ) (a b : C(𝕋, ℝ)) (E : ℝ)
    (ha : ∀ φ, 0 ≤ a φ) (hE : ∀ φ, (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ))
    (φ : 𝕋) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖continuousCircleDFZLocalValue α a b E (φ,u)‖ = 1 := by
  let J := continuousCircleJacobi α a b
  let U := fun φ => rowUnstableData (J φ) E 0
  have hJ (φ) : (E : ℂ) ∉ spectrum ℂ (J φ) := hE _
  have hU (φ) : U φ ≠ 0 :=
    rowUnstableData_ne_zero (hJ φ) (continuousCircleJacobi_selfAdjoint α a b φ)
      (a := continuousCircleSample α a φ) (b := continuousCircleSample α b φ)
      (continuousCircleJacobi_apply α a b φ) 0
  by_cases he : u = 1
  · rw [he,continuousCircleDFZLocalValue_at_one α a b E hE]
    simpa only [continuousCircleDFZLocalValue,continuousCircleDFZMatrix,jacobiSuspensionMatrix_zero,Matrix.one_mulVec]
      using realProjectiveValue_norm (hU (φ+longitudinalRotation α 1))
  · have hd : (continuousCircleDFZMatrix α a b E (φ,u)).det ≠ 0 :=
      (jacobiSuspension_det_pos (continuousCircleSample_nonneg α a ha φ (-1))
      (continuousCircleSample_nonneg α a ha φ 0) (lt_of_le_of_ne hu.2 he)).ne'
    apply realProjectiveValue_norm
    intro hz
    apply hU φ
    exact Matrix.mulVec_injective_of_det_ne_zero hd (hz.trans (by simp))

/-- The local construction specializes exactly to the existing
Harper-family projective phase map. -/
theorem continuousCircleDFZLocalValue_eastward (α : ℝ) (t : Hoppings) (E : ℝ)
    (z : 𝕋 × ℝ) :
    continuousCircleDFZLocalValue α (eastwardCircleBondSample α t)
      (eastwardCircleSiteSample α t) E z = eastwardDFZLocalValue α t E z := by
  have ha (φ : 𝕋) (j : ℤ) :
      continuousCircleSample α (eastwardCircleBondSample α t) φ j =
        ‖eastwardBond α t φ j‖ :=
    (eastwardModulusRow_samples α t φ j).2.symm
  have hb (φ : 𝕋) (j : ℤ) :
      continuousCircleSample α (eastwardCircleSiteSample α t) φ j =
        eastwardSiteEnergy α t φ j :=
    (eastwardModulusRow_samples α t φ j).1.symm
  simp only [continuousCircleDFZLocalValue,continuousCircleDFZMatrix,ha,hb,
    continuousCircleJacobi_eastward,eastwardDFZLocalValue,eastwardDFZMatrix]

#print axioms continuousCircleDFZLocalValue_norm
end ExtendedHarper
