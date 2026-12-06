import ExtendedHarper.JacobiProjective
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The projective angle measured in half-turns. This branch lies in
[0,1), is continuous off the horizontal line, and records the crossing
in DFZ's quarter-turn stage by its integer part. -/

noncomputable section
open Set Filter Topology
open scoped ComplexConjugate
namespace ExtendedHarper
set_option maxHeartbeats 1550000

def projectiveUpperRep (v : Fin 2 → ℝ) : ℂ :=
  if v 1 < 0 then -realPairComplex v else realPairComplex v

def principalProjectiveAngle (v : Fin 2 → ℝ) : ℝ :=
  if v 1 = 0 then 0 else (projectiveUpperRep v).arg / Real.pi

@[simp] theorem realPairComplex_re (v : Fin 2 → ℝ) : (realPairComplex v).re = v 0 := by
  simp [realPairComplex,Complex.mul_re]

@[simp] theorem realPairComplex_im (v : Fin 2 → ℝ) : (realPairComplex v).im = v 1 := by
  simp [realPairComplex,Complex.mul_im]

private theorem projectiveUpperRep_im (v : Fin 2 → ℝ) : (projectiveUpperRep v).im = |v 1| := by
  unfold projectiveUpperRep
  split_ifs with h
  · simp [abs_of_neg h]
  · simp [abs_of_nonneg (le_of_not_gt h)]

private theorem projectiveUpperRep_re_pos {v : Fin 2 → ℝ} (hv : v 1 ≠ 0) :
    0 < (projectiveUpperRep v).re ↔ 0 < v 0*v 1 := by
  unfold projectiveUpperRep
  split_ifs with h
  · simp only [Complex.neg_re,realPairComplex_re,neg_pos]
    exact ⟨fun h' => mul_pos_of_neg_of_neg h' h,fun h' => neg_of_mul_pos_left h' h.le⟩
  · have hp : 0 < v 1 := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hv)
    simp only [realPairComplex_re]
    exact ⟨fun h' => mul_pos h' hp,fun h' => pos_of_mul_pos_left h' hp.le⟩

private theorem projectiveUpperRep_re_neg {v : Fin 2 → ℝ} (hv : v 1 ≠ 0) :
    (projectiveUpperRep v).re < 0 ↔ v 0*v 1 < 0 := by
  unfold projectiveUpperRep
  split_ifs with h
  · simp only [Complex.neg_re,realPairComplex_re,neg_lt_zero]
    exact ⟨fun h' => mul_neg_of_pos_of_neg h' h,fun h' => pos_of_mul_neg_left h' h.le⟩
  · have hp : 0 < v 1 := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hv)
    simp only [realPairComplex_re]
    exact ⟨fun h' => mul_neg_of_neg_of_pos h' hp,fun h' => neg_of_mul_neg_left h' hp.le⟩

theorem principalProjectiveAngle_mem (v : Fin 2 → ℝ) : principalProjectiveAngle v ∈ Ico (0 : ℝ) 1 := by
  unfold principalProjectiveAngle
  split_ifs with h
  · exact ⟨le_rfl,zero_lt_one⟩
  · let w := projectiveUpperRep v
    have hw : 0 < w.im := by rw [projectiveUpperRep_im]; exact abs_pos.mpr h
    have hl := Complex.arg_nonneg_iff.mpr hw.le
    have hr := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
    exact ⟨div_nonneg hl Real.pi_pos.le,(div_lt_iff₀ Real.pi_pos).mpr (by simpa using hr)⟩

theorem principalProjectiveAngle_half_floor {v : Fin 2 → ℝ} (h₀ : v 0 ≠ 0) :
    ⌊principalProjectiveAngle v + 1/2⌋ = if v 0*v 1 < 0 then 1 else 0 := by
  have hr := principalProjectiveAngle_mem v
  by_cases hv : v 1 = 0
  · norm_num [principalProjectiveAngle,hv]
  · have him : 0 < (projectiveUpperRep v).im := by rw [projectiveUpperRep_im]; exact abs_pos.mpr hv
    by_cases hs : v 0*v 1 < 0
    · have hn := (projectiveUpperRep_re_neg hv).mpr hs
      have ha : Real.pi/2 < (projectiveUpperRep v).arg :=
        lt_of_not_ge (fun h => ((Complex.arg_le_pi_div_two_iff.mp h).elim hn.not_ge him.not_gt))
      have hx : 1/2 < principalProjectiveAngle v := by
        rw [principalProjectiveAngle,ite_eq_right hv,lt_div_iff₀ Real.pi_pos]
        linarith
      rw [ite_eq_left hs]
      exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith,by norm_num; linarith [hr.2]⟩
    · have hp : 0 < v 0*v 1 := lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm (mul_ne_zero h₀ hv))
      have hpos := (projectiveUpperRep_re_pos hv).mpr hp
      have ha : (projectiveUpperRep v).arg < Real.pi/2 :=
        lt_of_le_of_ne (Complex.arg_le_pi_div_two_iff.mpr (Or.inl hpos.le))
          (fun h => hpos.ne' (Complex.arg_eq_pi_div_two_iff.mp h).1)
      have hx : principalProjectiveAngle v < 1/2 := by
        rw [principalProjectiveAngle,ite_eq_right hv,div_lt_iff₀ Real.pi_pos]
        linarith
      rw [ite_eq_right hs]
      exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hr.1],by norm_num; linarith⟩

theorem principalProjectiveAngle_continuousAt {v : Fin 2 → ℝ} (hv : v 1 ≠ 0) :
    ContinuousAt principalProjectiveAngle v := by
  have hq : ContinuousAt projectiveUpperRep v := by
    have h : Continuous realPairComplex := (Complex.continuous_ofReal.comp (continuous_apply 0)).add
      ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)
    by_cases hh : v 1 < 0
    · apply h.neg.continuousAt.congr_of_eventuallyEq
      filter_upwards [(continuous_apply 1).continuousAt.eventually_lt continuousAt_const hh] with z hz
      simp [projectiveUpperRep,hz]
    · have hpos : 0 < v 1 := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm hv)
      apply h.continuousAt.congr_of_eventuallyEq
      filter_upwards [continuousAt_const.eventually_lt (continuous_apply 1).continuousAt hpos] with z hz
      simp [projectiveUpperRep,hz.not_gt]
  have hz : projectiveUpperRep v ∈ Complex.slitPlane := by
    right
    rw [projectiveUpperRep_im]
    exact abs_ne_zero.mpr hv
  have hc : ContinuousAt (fun z => (projectiveUpperRep z).arg / Real.pi) v :=
    ((Complex.continuousAt_arg hz).comp (x := v) hq).div_const _
  apply hc.congr_of_eventuallyEq
  filter_upwards [(continuous_apply 1).continuousAt.eventually_ne hv] with z hz
  simp [principalProjectiveAngle,hz]

private theorem complex_projective_of_arg (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (((2*z.arg : ℝ) : ℂ)*Complex.I) = z/conj z := by
  apply (eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr hz)).mpr
  have h₁ := Complex.norm_mul_exp_arg_mul_I z
  have h₂ :
      conj z = (‖z‖ : ℂ)*Complex.exp (-(z.arg : ℂ)*Complex.I) := by
    have hh := congrArg (starRingEnd ℂ) h₁
    rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,
      Complex.conj_ofReal,Complex.conj_I,mul_neg] at hh
    simpa only [neg_mul] using hh.symm
  rw [h₂,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_left_comm,← Complex.exp_add]
  have he : (2 : ℂ)*(z.arg : ℂ)*Complex.I + (-(z.arg : ℂ))*Complex.I = (z.arg : ℂ)*Complex.I := by ring
  rw [he]
  exact h₁

/-- Exponentiating the chosen angle gives the normalized projective value. -/
theorem fourier_principalProjectiveAngle {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    fourier 1 (principalProjectiveAngle v : AddCircle (1 : ℝ)) = realProjectiveValue v := by
  by_cases h : v 1 = 0
  · rw [principalProjectiveAngle,ite_eq_left h,AddCircle.coe_zero,fourier_eval_zero]
    have hz : realPairComplex v ≠ 0 := realPairComplex_ne_zero hv
    rw [realProjectiveValue,show conj (realPairComplex v) = realPairComplex v by
      simp [realPairComplex,h],div_self hz]
  · have hz : projectiveUpperRep v ≠ 0 := by
      intro hn
      have h' := congrArg Complex.im hn
      rw [projectiveUpperRep_im,Complex.zero_im] at h'
      exact h (abs_eq_zero.mp h')
    rw [principalProjectiveAngle,ite_eq_right h,fourier_coe_apply]
    have he :
        (2 : ℂ)*Real.pi*Complex.I*(1 : ℤ)*((projectiveUpperRep v).arg/Real.pi : ℝ)/(1 : ℝ) =
          ((2*(projectiveUpperRep v).arg : ℝ) : ℂ)*Complex.I := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [he,complex_projective_of_arg _ hz,realProjectiveValue,projectiveUpperRep]
    split_ifs <;> simp

#print axioms principalProjectiveAngle_half_floor
#print axioms fourier_principalProjectiveAngle
end ExtendedHarper
