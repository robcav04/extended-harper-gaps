import ExtendedHarper.JacobiSuspensionPhase

/-! Actual bounded Jacobi operators sampled from arbitrary continuous
real functions on the phase circle. An off-diagonal sampler may vanish;
no invertibility of the bond or special trigonometric shape is used. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology
open scoped ComplexConjugate
local notation "𝕋" => AddCircle PhasePeriod

/-- Sample a continuous scalar function along the longitudinal rotation. -/
def continuousCircleSample (α : ℝ) (a : C(𝕋, ℝ)) (φ : 𝕋) (j : ℤ) : ℝ :=
  a (φ+longitudinalRotation α j)

theorem continuous_circleSample (α : ℝ) (a : C(𝕋, ℝ)) (j : ℤ) :
    Continuous (fun φ => continuousCircleSample α a φ j) :=
  a.continuous.comp (continuous_id.add continuous_const)

theorem continuousCircleSample_abs_le (α : ℝ) (a : C(𝕋, ℝ)) (φ : 𝕋) (j : ℤ) :
    |continuousCircleSample α a φ j| ≤ ‖a‖ :=
  a.norm_coe_le_norm _

private theorem continuousCircleSample_norm_le (α : ℝ) (a : C(𝕋, ℝ)) (φ : 𝕋) (j : ℤ) :
    ‖(continuousCircleSample α a φ j : ℂ)‖ ≤ ‖a‖ := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using continuousCircleSample_abs_le α a φ j

theorem continuousCircleSample_nonneg (α : ℝ) (a : C(𝕋, ℝ)) (ha : ∀ φ, 0 ≤ a φ)
    (φ : 𝕋) (j : ℤ) : 0 ≤ continuousCircleSample α a φ j := ha _

private def continuousCircleForward (α : ℝ) (a : C(𝕋, ℝ)) (φ : 𝕋) : RowOperator :=
  weightedRowShift 1 (fun j => (continuousCircleSample α a φ j : ℂ))
    ‖a‖ (norm_nonneg _) (continuousCircleSample_norm_le α a φ)

private def continuousCircleOnsite (α : ℝ) (b : C(𝕋, ℝ)) (φ : 𝕋) : RowOperator :=
  weightedRowShift 0 (fun j => (continuousCircleSample α b φ j : ℂ))
    ‖b‖ (norm_nonneg _) (continuousCircleSample_norm_le α b φ)

/-- The two-sided Jacobi operator of the continuous bond and site samplers. -/
def continuousCircleJacobi (α : ℝ) (a b : C(𝕋, ℝ)) (φ : 𝕋) : RowOperator :=
  (continuousCircleForward α a φ).adjoint + continuousCircleOnsite α b φ +
    continuousCircleForward α a φ

theorem continuousCircleJacobi_apply (α : ℝ) (a b : C(𝕋, ℝ)) (φ : 𝕋) (f : Row) (j : ℤ) :
    continuousCircleJacobi α a b φ f j =
      (continuousCircleSample α a φ (j-1) : ℂ)*f (j-1) +
      (continuousCircleSample α b φ j : ℂ)*f j +
      (continuousCircleSample α a φ j : ℂ)*f (j+1) := by
  simp [continuousCircleJacobi,continuousCircleForward,continuousCircleOnsite,
    weightedRowShift_adjoint,sub_eq_add_neg]

theorem continuousCircleJacobi_selfAdjoint (α : ℝ) (a b : C(𝕋, ℝ)) (φ : 𝕋) :
    IsSelfAdjoint (continuousCircleJacobi α a b φ) := by
  have hon : (continuousCircleOnsite α b φ).adjoint = continuousCircleOnsite α b φ := by
    unfold continuousCircleOnsite
    rw [weightedRowShift_adjoint]
    ext f j
    simp
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp [continuousCircleJacobi,hon,add_comm,add_assoc]

private theorem norm_of_row_triple_le (J : RowOperator) (a b : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ j, ‖a j‖ ≤ M) (hb : ∀ j, ‖b j‖ ≤ M)
    (hJ : ∀ (f : Row) (j : ℤ), J f j = a (j-1)*f (j-1) + b j*f j + a j*f (j+1)) :
    ‖J‖ ≤ 3*M := by
  let U := weightedRowShift 1 a M hM ha
  let V := weightedRowShift 0 b M hM hb
  let W := weightedRowShift (-1) (fun j => a (j-1)) M hM (fun j => ha (j-1))
  have hU : ‖U‖ ≤ M := weightedRowShift_norm_le ..
  have hV : ‖V‖ ≤ M := weightedRowShift_norm_le ..
  have hW : ‖W‖ ≤ M := weightedRowShift_norm_le ..
  have he : J = W+V+U := by
    ext f j
    simp only [add_apply,lp.coeFn_add,Pi.add_apply,W,V,U,weightedRowShift_apply,add_zero,hJ]
    rfl
  rw [he]
  calc
    _ ≤ ‖W+V‖+‖U‖ := norm_add_le _ _
    _ ≤ ‖W‖+‖V‖+‖U‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

theorem continuousCircleJacobi_norm_le (α : ℝ) (a b : C(𝕋, ℝ)) (φ : 𝕋) :
    ‖continuousCircleJacobi α a b φ‖ ≤ 3 * max ‖a‖ ‖b‖ :=
  norm_of_row_triple_le _ _ _ _ ((norm_nonneg a).trans (le_max_left _ _))
    (fun j => (continuousCircleSample_norm_le α a φ j).trans (le_max_left _ _))
    (fun j => (continuousCircleSample_norm_le α b φ j).trans (le_max_right _ _))
    (continuousCircleJacobi_apply α a b φ)

theorem continuousCircleJacobi_norm_sub_le (α : ℝ) (a b : C(𝕋, ℝ)) (φ ψ : 𝕋)
    {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ j, |continuousCircleSample α a φ j-continuousCircleSample α a ψ j| ≤ M)
    (hb : ∀ j, |continuousCircleSample α b φ j-continuousCircleSample α b ψ j| ≤ M) :
    ‖continuousCircleJacobi α a b φ-continuousCircleJacobi α a b ψ‖ ≤ 3*M := by
  let u (j : ℤ) : ℂ := ((continuousCircleSample α a φ j-continuousCircleSample α a ψ j : ℝ) : ℂ)
  let v (j : ℤ) : ℂ := ((continuousCircleSample α b φ j-continuousCircleSample α b ψ j : ℝ) : ℂ)
  apply norm_of_row_triple_le _ u v M hM
  · simpa only [u,Complex.norm_real,Real.norm_eq_abs] using ha
  · simpa only [v,Complex.norm_real,Real.norm_eq_abs] using hb
  · intro f j
    simp only [sub_apply,lp.coeFn_sub,Pi.sub_apply,continuousCircleJacobi_apply,
      u,v,Complex.ofReal_sub]
    ring

theorem continuous_continuousCircleJacobi (α : ℝ) (a b : C(𝕋, ℝ)) :
    Continuous (continuousCircleJacobi α a b) := by
  apply (Metric.uniformContinuous_iff.mpr ?_).continuous
  intro ε hε
  have hM : 0 < ε/4 := by positivity
  obtain ⟨δ₁,hd₁,h₁⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous a.continuous) (ε/4) hM
  obtain ⟨δ₂,hd₂,h₂⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous b.continuous) (ε/4) hM
  refine ⟨min δ₁ δ₂,lt_min hd₁ hd₂,?_⟩
  intro φ ψ hφψ
  have hsam (g : C(𝕋, ℝ)) (δ : ℝ)
      (hs : ∀ ⦃s t : 𝕋⦄, dist s t < δ → dist (g s) (g t) < ε/4)
      (hδ : dist φ ψ < δ) (j : ℤ) :
      |continuousCircleSample α g φ j-continuousCircleSample α g ψ j| ≤ ε/4 := by
    unfold continuousCircleSample
    rw [← Real.dist_eq]
    exact (hs (s := φ+longitudinalRotation α j) (t := ψ+longitudinalRotation α j) (by simpa only [dist_add_right] using hδ)).le
  rw [dist_eq_norm]
  have hh := continuousCircleJacobi_norm_sub_le α a b φ ψ hM.le
    (hsam a δ₁ h₁ (hφψ.trans_le (min_le_left _ _)))
    (hsam b δ₂ h₂ (hφψ.trans_le (min_le_right _ _)))
  linarith

theorem continuousCircleSample_rotate (α : ℝ) (a : C(𝕋, ℝ)) (φ : 𝕋) (m j : ℤ) :
    continuousCircleSample α a (φ+longitudinalRotation α m) j =
      continuousCircleSample α a φ (j+m) := by
  have hadd : longitudinalRotation α (j+m) =
      longitudinalRotation α m + longitudinalRotation α j := by
    unfold longitudinalRotation
    rw [← QuotientAddGroup.mk_add]
    congr 1
    push_cast
    ring
  simp only [continuousCircleSample,hadd,add_assoc]

theorem continuousCircleJacobi_rotate_apply (α : ℝ) (a b : C(𝕋, ℝ)) (φ : 𝕋) (m : ℤ) (f : Row) :
    continuousCircleJacobi α a b (φ+longitudinalRotation α m) (longitudinalShift m f) =
      longitudinalShift m (continuousCircleJacobi α a b φ f) := by
  ext j
  simp only [continuousCircleJacobi_apply,longitudinalShift_apply,continuousCircleSample_rotate]
  rw [show j-1+m = j+m-1 by omega,show j+1+m = j+m+1 by omega]

theorem continuousCircleJacobi_rotate (α : ℝ) (a b : C(𝕋, ℝ)) (φ : 𝕋) (m : ℤ) :
    continuousCircleJacobi α a b (φ+longitudinalRotation α m) * longitudinalShift m =
      longitudinalShift m * continuousCircleJacobi α a b φ := by
  ext f j
  exact congrArg (fun f : Row => f j) (continuousCircleJacobi_rotate_apply α a b φ m f)

theorem continuousCircleJacobi_spectrum_eq (α : ℝ) (hα : Irrational α) (a b : C(𝕋, ℝ))
    (φ ψ : 𝕋) : spectrum ℂ (continuousCircleJacobi α a b φ) =
      spectrum ℂ (continuousCircleJacobi α a b ψ) :=
  spectrum_family_eq_of_irrational α hα _ (continuous_continuousCircleJacobi α a b)
    (continuousCircleJacobi_rotate α a b) φ ψ

theorem continuousCircleJacobi_gapColumn_rotate (α : ℝ) (hα : Irrational α) (a b : C(𝕋, ℝ))
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b 0))
    (φ : 𝕋) (m k : ℤ) :
    rowGapColumn (continuousCircleJacobi α a b (φ+longitudinalRotation α m)) E k =
      longitudinalShift m (rowGapColumn (continuousCircleJacobi α a b φ) E (k+m)) := by
  refine rowGapColumn_shift ?_ ?_ m (continuousCircleJacobi_rotate_apply α a b φ m) k
  · simpa only [continuousCircleJacobi_spectrum_eq α hα a b φ 0] using hE
  · simpa only [continuousCircleJacobi_spectrum_eq α hα a b (φ+longitudinalRotation α m) 0] using hE

/-- The nonnegative continuous bond sampler for the physical eastwards row. -/
def eastwardCircleBondSample (α : ℝ) (t : Hoppings) : C(𝕋, ℝ) :=
  ⟨fun φ => ‖eastwardBond α t φ 0‖, (eastwardBond_continuous_phase α t 0).norm⟩

/-- The continuous site sampler for the physical eastwards row. -/
def eastwardCircleSiteSample (α : ℝ) (t : Hoppings) : C(𝕋, ℝ) :=
  ⟨fun φ => eastwardSiteEnergy α t φ 0, eastwardSite_continuous_phase α t 0⟩

theorem continuousCircleJacobi_eastward (α : ℝ) (t : Hoppings) (φ : 𝕋) :
    continuousCircleJacobi α (eastwardCircleBondSample α t) (eastwardCircleSiteSample α t) φ =
      eastwardModulusRow α t φ := by
  ext f j
  simp only [continuousCircleJacobi_apply,eastwardModulusRow_apply,continuousCircleSample,
    eastwardCircleBondSample,eastwardCircleSiteSample,ContinuousMap.coe_mk,
    eastwardBond,eastwardSiteEnergy,eastwardWeight_rotate,zero_add]

#print axioms continuousCircleJacobi_selfAdjoint
#print axioms continuous_continuousCircleJacobi
#print axioms continuousCircleJacobi_spectrum_eq
#print axioms continuousCircleJacobi_gapColumn_rotate
#print axioms continuousCircleJacobi_eastward
end ExtendedHarper
