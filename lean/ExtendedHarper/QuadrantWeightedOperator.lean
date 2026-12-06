import ExtendedHarper.QuadrantWeights
import ExtendedHarper.PlaneWeightedShift

/-! The midpoint-weighted, real, self-adjoint hopping operator in the
quadrant identity. -/

noncomputable section
namespace ExtendedHarper
set_option maxHeartbeats 1100000

def quadrantSiteOperator : PlaneOperator :=
  planeWeightedShift 0 (fun p => (quadrantWeight p : ℂ)) 1 (by norm_num) (fun p => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (quadrantWeight_bounds p).1]
    exact (quadrantWeight_bounds p).2)

@[simp] theorem quadrantSiteOperator_apply (f : Plane) (p : Site) :
    quadrantSiteOperator f p = (quadrantWeight p : ℂ)*f p := by simp [quadrantSiteOperator]

def midpointCoefficient (α : ℝ) (v p : Site) : ℂ :=
  (midpointWeight p v*(straightPhase α v p).re : ℝ)

theorem midpointCoefficient_norm_le (α : ℝ) (v p : Site) : ‖midpointCoefficient α v p‖ ≤ 1 := by
  have h : |(straightPhase α v p).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (norm_straightPhase α v p)
  rw [midpointCoefficient,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0 ≤ midpointWeight p v from (quadrantWeight_bounds (p+p+v)).1)]
  exact (mul_le_mul (quadrantWeight_bounds _).2 h (abs_nonneg _) zero_le_one).trans_eq (by norm_num)

theorem midpointCoefficient_reverse (α : ℝ) (v p : Site) :
    star (midpointCoefficient α v (p-v)) = midpointCoefficient α (-v) p := by
  have h := midpointWeight_reverse (p-v) v
  rw [sub_add_cancel] at h
  have he : (straightPhase α v (p-v)).re = (straightPhase α (-v) p).re := by
    have hd : determinant (p-v) v = determinant p v := by
      simp only [determinant,Prod.fst_sub,Prod.snd_sub]
      ring
    have hn : determinant p (-v) = -determinant p v := by
      simp only [determinant,Prod.fst_neg,Prod.snd_neg]
      ring
    unfold straightPhase
    rw [hd,hn,Int.cast_neg]
    have h₁ : (Real.pi : ℂ)*(α : ℂ)*(determinant p v : ℂ) =
        ((Real.pi*α*(determinant p v : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h₁,show (Real.pi : ℂ)*(α : ℂ)*(-(determinant p v : ℂ)) =
        -((Real.pi*α*(determinant p v : ℝ) : ℝ) : ℂ) by rw [mul_neg,h₁],
      ← Complex.ofReal_neg,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
  simp only [midpointCoefficient,Complex.star_def,Complex.conj_ofReal,← h,he]

def midpointForward (α : ℝ) (v : Site) : PlaneOperator :=
  planeWeightedShift v (midpointCoefficient α v) 1 (by norm_num) (midpointCoefficient_norm_le α v)

theorem midpointForward_adjoint (α : ℝ) (v : Site) :
    (midpointForward α v).adjoint = midpointForward α (-v) := by
  unfold midpointForward
  rw [planeWeightedShift_adjoint]
  ext f p
  simp only [planeWeightedShift_apply,midpointCoefficient_reverse]

def midpointWeightedPair (α a : ℝ) (v : Site) : PlaneOperator :=
  (a : ℂ) • (midpointForward α v + star (midpointForward α v))

theorem midpointWeightedPair_apply (α a : ℝ) (v : Site) (f : Plane) (p : Site) :
    midpointWeightedPair α a v f p =
      (a : ℂ)*(midpointCoefficient α v p*f (p+v) +
        midpointCoefficient α (-v) p*f (p-v)) := by
  have hstar : star (midpointForward α v) = midpointForward α (-v) := midpointForward_adjoint α v
  rw [midpointWeightedPair,hstar]
  simp only [ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,
    midpointForward,planeWeightedShift_apply,sub_eq_add_neg]

def quadrantBondOperator (α : ℝ) (t : Hoppings) : PlaneOperator :=
  midpointWeightedPair α t.east (1,0) + midpointWeightedPair α t.north (0,1) +
  midpointWeightedPair α t.southeast (1,-1) + midpointWeightedPair α t.northeast (1,1)

theorem quadrantBondOperator_selfAdjoint (α : ℝ) (t : Hoppings) :
    IsSelfAdjoint (quadrantBondOperator α t) := by
  have h (a : ℝ) (v : Site) : IsSelfAdjoint (midpointWeightedPair α a v) := by
    unfold midpointWeightedPair
    have ha : IsSelfAdjoint (a : ℂ) := by simp [isSelfAdjoint_iff]
    have hf : IsSelfAdjoint (midpointForward α v + star (midpointForward α v)) :=
      IsSelfAdjoint.add_star_self (midpointForward α v)
    exact ha.smul hf
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [quadrantBondOperator,map_add,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (h t.east (1,0)),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (h t.north (0,1)),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (h t.southeast (1,-1)),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (h t.northeast (1,1))]

#print axioms midpointForward_adjoint
#print axioms quadrantBondOperator_selfAdjoint
end ExtendedHarper
