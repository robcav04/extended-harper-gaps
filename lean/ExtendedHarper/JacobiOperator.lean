import ExtendedHarper.JacobiRows
import ExtendedHarper.MirrorResponse

/-! The eastward Jacobi formula defines an actual bounded self-adjoint
operator on each phase fibre. -/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate InnerProductSpace


private theorem row_twoToReal : (2 : ENNReal).toReal = 2 := by norm_num

private def weightedRowLinear (s : ℤ) (w : ℤ → ℂ) (M : ℝ) (_hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ M) : TransverseCoeffs →ₗ[ℂ] TransverseCoeffs where
  toFun f := ⟨fun j => w j * f (j+s), by
    apply (memℓp_gen_iff (by rw [row_twoToReal]; norm_num)).2
    simp only [row_twoToReal, Real.rpow_two]
    have hsum : Summable (fun j : ℤ => ‖f (j+s)‖^2) := by
      have hf := (memℓp_gen_iff (by rw [row_twoToReal]; norm_num)).1 (lp.memℓp f)
      simp only [row_twoToReal, Real.rpow_two] at hf
      exact (Equiv.addRight s).summable_iff.mpr hf
    apply Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hsum.mul_left (M^2))
    intro j
    rw [norm_mul, mul_pow]
    gcongr
    exact hw j⟩
  map_add' f g := by
    ext j
    change w j * (f (j+s) + g (j+s)) = _
    exact mul_add _ _ _
  map_smul' z f := by
    ext j
    change w j * (z * f (j+s)) = z * (w j * f (j+s))
    ring

private theorem weightedRowLinear_norm (s : ℤ) (w : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ M) (f : TransverseCoeffs) :
    ‖weightedRowLinear s w M hM hw f‖ ≤ M * ‖f‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← pow_two, ← pow_two, mul_pow, ← Real.rpow_two ‖f‖,
    ← Real.rpow_two ‖weightedRowLinear s w M hM hw f‖, ← row_twoToReal]
  have hp : 0 < (2 : ENNReal).toReal := by rw [row_twoToReal]; norm_num
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp, ← tsum_mul_left]
  simp only [row_twoToReal, Real.rpow_two]
  let a : ℤ → ℝ := fun j => ‖w j * f (j+s)‖^2
  let b : ℤ → ℝ := fun j => M^2 * ‖f j‖^2
  change (∑' j, a j) ≤ ∑' j, b j
  rw [← (Equiv.addRight s).tsum_eq b]
  have hb : Summable b := by
    have hf := (memℓp_gen_iff hp).1 (lp.memℓp f)
    simp only [row_twoToReal, Real.rpow_two] at hf
    exact hf.mul_left _
  have ha := (memℓp_gen_iff hp).1 (lp.memℓp (weightedRowLinear s w M hM hw f))
  simp only [row_twoToReal, Real.rpow_two] at ha
  refine ha.tsum_le_tsum ?_ ((Equiv.addRight s).summable_iff.mpr hb)
  intro j
  change ‖w j * f (j+s)‖^2 ≤ M^2 * ‖f (j+s)‖^2
  rw [norm_mul, mul_pow]
  gcongr
  exact hw j

/-- A uniformly bounded multiplication followed by a lattice shift. -/
def weightedRowShift (s : ℤ) (w : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ M) : RowOperator :=
  (weightedRowLinear s w M hM hw).mkContinuous M (weightedRowLinear_norm s w M hM hw)

@[simp] theorem weightedRowShift_apply (s : ℤ) (w : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ M) (f : TransverseCoeffs) (j : ℤ) :
    weightedRowShift s w M hM hw f j = w j * f (j+s) := rfl

theorem weightedRowShift_norm_le (s : ℤ) (w : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ M) : ‖weightedRowShift s w M hM hw‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (weightedRowLinear_norm s w M hM hw)

theorem weightedRowShift_adjoint (s : ℤ) (w : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ M) :
    (weightedRowShift s w M hM hw).adjoint =
      weightedRowShift (-s) (fun j => conj (w (j-s))) M hM (fun j => by simpa using hw (j-s)) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [← (Equiv.addRight s).tsum_eq (fun j => inner ℂ
    ((weightedRowShift (-s) (fun j => conj (w (j-s))) M hM (fun j => by simpa using hw (j-s))) f j) (g j))]
  apply tsum_congr
  intro j
  simp only [weightedRowShift_apply]
  change inner ℂ (conj (w (j+s-s)) * f (j+s + -s)) (g (j+s)) = _
  rw [add_sub_cancel_right, add_neg_cancel_right]
  rw [show conj (w j) * f j = conj (w j) • f j from rfl,
    show w j * g (j+s) = w j • g (j+s) from rfl, inner_smul_left, inner_smul_right]
  simp

theorem eastwardWeight_norm (α : ℝ) (j : ℤ) (v : Site) (φ : AddCircle PhasePeriod) :
    ‖eastwardWeight α j v φ‖ = 1 := by
  unfold eastwardWeight
  rw [norm_mul, intMagneticPhase_norm, show ‖fourier v.2 φ‖ = 1 from Circle.norm_coe _, mul_one]

private def bondBound (t : Hoppings) : ℝ := |t.east| + |t.southeast| + |t.northeast|

private theorem eastwardBond_norm_le (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℤ) :
    ‖eastwardBond α t φ j‖ ≤ bondBound t := by
  unfold eastwardBond bondBound
  calc
    _ ≤ ‖(t.east : ℂ) + (t.southeast : ℂ) * eastwardWeight α j (1,-1) φ‖ +
        ‖(t.northeast : ℂ) * eastwardWeight α j (1,1) φ‖ := norm_add_le _ _
    _ ≤ (‖(t.east : ℂ)‖ + ‖(t.southeast : ℂ) * eastwardWeight α j (1,-1) φ‖) +
        ‖(t.northeast : ℂ) * eastwardWeight α j (1,1) φ‖ := add_le_add_left (norm_add_le _ _) _
    _ = _ := by simp [eastwardWeight_norm, Real.norm_eq_abs]

private theorem eastwardSiteEnergy_norm_le (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j : ℤ) :
    ‖(eastwardSiteEnergy α t φ j : ℂ)‖ ≤ 2 * |t.north| := by
  unfold eastwardSiteEnergy
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hh := Complex.abs_re_le_norm (eastwardWeight α j (0,1) φ)
  rw [eastwardWeight_norm] at hh
  simpa using mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * |t.north| by positivity)

private def eastwardForward (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) : RowOperator :=
  weightedRowShift 1 (eastwardBond α t φ) (bondBound t)
    (by unfold bondBound; positivity) (eastwardBond_norm_le α t φ)

private def eastwardOnsite (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) : RowOperator :=
  weightedRowShift 0 (fun j => (eastwardSiteEnergy α t φ j : ℂ)) (2 * |t.north|)
    (by positivity) (eastwardSiteEnergy_norm_le α t φ)

/-- The bounded row (J_φ) on longitudinal square-summable sequences. -/
def eastwardJacobiOperator (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) : RowOperator :=
  (eastwardForward α t φ).adjoint + eastwardOnsite α t φ + eastwardForward α t φ

theorem eastwardJacobiOperator_apply (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    (f : TransverseCoeffs) (j : ℤ) :
    eastwardJacobiOperator α t φ f j = jacobiRowAction α t φ f j := by
  simp [eastwardJacobiOperator, eastwardForward, eastwardOnsite, weightedRowShift_adjoint,
    jacobiRowAction, sub_eq_add_neg]

theorem eastwardJacobiOperator_selfAdjoint (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) :
    IsSelfAdjoint (eastwardJacobiOperator α t φ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have hon : (eastwardOnsite α t φ).adjoint = eastwardOnsite α t φ := by
    unfold eastwardOnsite
    rw [weightedRowShift_adjoint]
    ext f j
    simp
  simp [eastwardJacobiOperator, hon, add_comm, add_assoc]

#print axioms eastwardJacobiOperator_apply
#print axioms eastwardJacobiOperator_selfAdjoint

end ExtendedHarper
