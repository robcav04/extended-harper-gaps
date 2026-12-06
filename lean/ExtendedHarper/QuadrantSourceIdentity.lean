import ExtendedHarper.PlaneGreenDerivative

/-! Pair the differentiated weighted equation with the vacancy state.
This is the algebra at the source in the quadrant identity. -/

noncomputable section
namespace ExtendedHarper
open scoped InnerProductSpace
set_option maxHeartbeats 850000

theorem quadrantSource_pair_identity (F Q : PlaneOperator) (hF : IsSelfAdjoint F)
    {v dv : Plane} {b db : ℂ} (hv : inner ℂ origin v = 0)
    (hb : F v = b • origin) (hd : F dv-Q v = db • origin) :
    inner ℂ (Q v) v = b*inner ℂ dv origin := by
  have hs := congrArg (fun z : Plane => inner ℂ z v) hd
  change inner ℂ (F dv-Q v) v = inner ℂ (db • origin) v at hs
  rw [inner_sub_left,inner_smul_left,hv,mul_zero,sub_eq_zero] at hs
  have hF' : ContinuousLinearMap.adjoint F = F := ContinuousLinearMap.isSelfAdjoint_iff'.mp hF
  calc
    _ = inner ℂ (F dv) v := hs.symm
    _ = inner ℂ dv (F v) := by
      have h := ContinuousLinearMap.adjoint_inner_left F v dv
      rwa [hF'] at h
    _ = _ := by rw [hb,inner_smul_right]

theorem quadrantSource_real_force (F Q : PlaneOperator) (hF : IsSelfAdjoint F)
    {v dv : Plane} {b db : ℂ} (hv : inner ℂ origin v = 0)
    (hb : F v = b • origin) (hd : F dv-Q v = db • origin)
    (hgreen : inner ℂ dv origin = -((‖v‖^2 : ℝ) : ℂ)) (hv₀ : v ≠ 0) :
    b.re = -(inner ℂ (Q v) v).re/‖v‖^2 := by
  have he := quadrantSource_pair_identity F Q hF hv hb hd
  rw [hgreen] at he
  have hr := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
    Complex.ofReal_im,neg_zero,mul_zero,sub_zero] at hr
  apply (eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀))).mpr
  linarith only [hr]

#print axioms quadrantSource_real_force
end ExtendedHarper
