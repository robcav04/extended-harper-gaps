import ExtendedHarper.Operator

/-! Bounded weighted shifts for midpoint-weighted plane bonds. -/

noncomputable section
namespace ExtendedHarper
set_option maxHeartbeats 850000

private theorem twoToReal : (2 : ENNReal).toReal = 2 := by norm_num

private def planeWeightedShiftLinear (v : Site) (w : Site → ℂ) (M : ℝ)
    (hw : ∀ j, ‖w j‖ ≤ M) : Plane →ₗ[ℂ] Plane where
  toFun f := ⟨fun j => w j * f (j+v), by
    apply (memℓp_gen_iff (by rw [twoToReal]; norm_num)).2
    simp only [twoToReal, Real.rpow_two]
    have hsum : Summable (fun j : Site => ‖f (j+v)‖^2) := by
      have hf := (memℓp_gen_iff (by rw [twoToReal]; norm_num)).1 (lp.memℓp f)
      simp only [twoToReal, Real.rpow_two] at hf
      exact (translation v).summable_iff.mpr hf
    apply Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hsum.mul_left (M^2))
    intro j
    rw [norm_mul, mul_pow]
    gcongr
    exact hw j⟩
  map_add' f g := by
    ext j
    change w j * (f (j+v) + g (j+v)) = _
    exact mul_add _ _ _
  map_smul' z f := by
    ext j
    change w j * (z * f (j+v)) = z * (w j * f (j+v))
    ring

private theorem planeWeightedShiftLinear_norm (v : Site) (w : Site → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ M) (f : Plane) :
    ‖planeWeightedShiftLinear v w M hw f‖ ≤ M * ‖f‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← pow_two, ← pow_two, mul_pow, ← Real.rpow_two ‖f‖,
    ← Real.rpow_two ‖planeWeightedShiftLinear v w M hw f‖, ← twoToReal]
  have hp : 0 < (2 : ENNReal).toReal := by rw [twoToReal]; norm_num
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp, ← tsum_mul_left]
  simp only [twoToReal, Real.rpow_two]
  let a : Site → ℝ := fun j => ‖w j * f (j+v)‖^2
  let b : Site → ℝ := fun j => M^2 * ‖f j‖^2
  change (∑' j, a j) ≤ ∑' j, b j
  rw [← (translation v).tsum_eq b]
  have hb : Summable b := by
    have hf := (memℓp_gen_iff hp).1 (lp.memℓp f)
    simp only [twoToReal, Real.rpow_two] at hf
    exact hf.mul_left _
  have ha := (memℓp_gen_iff hp).1 (lp.memℓp (planeWeightedShiftLinear v w M hw f))
  simp only [twoToReal, Real.rpow_two] at ha
  refine ha.tsum_le_tsum ?_ ((translation v).summable_iff.mpr hb)
  intro j
  change ‖w j * f (j+v)‖^2 ≤ M^2 * ‖f (j+v)‖^2
  rw [norm_mul, mul_pow]
  gcongr
  exact hw j

def planeWeightedShift (v : Site) (w : Site → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ M) : PlaneOperator :=
  (planeWeightedShiftLinear v w M hw).mkContinuous M (planeWeightedShiftLinear_norm v w M hM hw)

@[simp] theorem planeWeightedShift_apply (v : Site) (w : Site → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ M) (f : Plane) (j : Site) :
    planeWeightedShift v w M hM hw f j = w j * f (j+v) := rfl

theorem planeWeightedShift_norm_le (v : Site) (w : Site → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ j, ‖w j‖ ≤ M) : ‖planeWeightedShift v w M hM hw‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (planeWeightedShiftLinear_norm v w M hM hw)

#print axioms planeWeightedShift_norm_le

theorem planeWeightedShift_adjoint (v : Site) (w : Site → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ j, ‖w j‖ ≤ M) :
    (planeWeightedShift v w M hM hw).adjoint =
      planeWeightedShift (-v) (fun j => star (w (j-v))) M hM
        (fun j => (norm_star _).trans_le (hw (j-v))) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff ..).mpr
  intro f g
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  conv_lhs => rw [← (translation v).tsum_eq]
  apply tsum_congr
  intro p
  simp only [planeWeightedShift_apply,translation,Equiv.coe_fn_mk,add_sub_cancel_right,
    add_neg_cancel_right]
  rw [RCLike.inner_apply', RCLike.inner_apply']
  change star (star (w p)*f p)*g (p+v) = star (f p)*(w p*g (p+v))
  rw [star_mul,star_star,mul_assoc]

#print axioms planeWeightedShift_adjoint
end ExtendedHarper
