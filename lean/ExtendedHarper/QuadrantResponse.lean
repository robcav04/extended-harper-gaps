import ExtendedHarper.QuadrantAxisBalance
import ExtendedHarper.QuadrantWeightedOperator
import ExtendedHarper.QuadrantSourceIdentity
import ExtendedHarper.PlaneVacancy
import ExtendedHarper.RestoringParameters

/-! Nonorigin part of the manuscript's midpoint-weighted real response equation. -/

noncomputable section
namespace ExtendedHarper
set_option maxHeartbeats 2400000

theorem straightPhase_re_average (α : ℝ) (v p : Site) :
    ((straightPhase α v p).re : ℂ) =
      (straightPhase α v p+straightPhase (-α) v p)/2 := by
  have hc : star (straightPhase α v p) = straightPhase (-α) v p := by
    simp only [straightPhase,Complex.star_def,← Complex.exp_conj,map_mul,
      Complex.conj_ofReal,map_intCast,Complex.conj_I,Complex.ofReal_neg]
    congr 1
    ring
  rw [← hc]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im]

private theorem quadrantBond_apply (α : ℝ) (t : Hoppings) (f : Plane) (p : Site) :
    quadrantBondOperator α t f p =
      (t.east : ℂ) *
        (midpointCoefficient α (1,0) p * f (p+(1,0)) +
          midpointCoefficient α (-(1,0)) p * f (p-(1,0))) +
      (t.north : ℂ) *
        (midpointCoefficient α (0,1) p * f (p+(0,1)) +
          midpointCoefficient α (-(0,1)) p * f (p-(0,1))) +
      (t.southeast : ℂ) *
        (midpointCoefficient α (1,-1) p * f (p+(1,-1)) +
          midpointCoefficient α (-(1,-1)) p * f (p-(1,-1))) +
      (t.northeast : ℂ) *
        (midpointCoefficient α (1,1) p * f (p+(1,1)) +
          midpointCoefficient α (-(1,1)) p * f (p-(1,1))) := by
  simp only [quadrantBondOperator,add_apply,lp.coeFn_add,Pi.add_apply,
    midpointWeightedPair_apply]

private theorem quadrantBond_offAxes (α : ℝ) (t : Hoppings) (f : Plane) (p : Site)
    (hx : p.1 ≠ 0) (hy : p.2 ≠ 0) :
    quadrantBondOperator α t f p = (quadrantWeight p : ℂ) *
      ((hamiltonian α t f p+hamiltonian (-α) t f p)/2) := by
  have hm (v : Site) (h₁ : |v.1| ≤ 1) (h₂ : |v.2| ≤ 1) :
      midpointCoefficient α v p = (quadrantWeight p : ℂ) *
        ((straightPhase α v p+straightPhase (-α) v p)/2) := by
    rw [midpointCoefficient,Complex.ofReal_mul,midpointWeight_offAxes p v hx hy h₁ h₂,
      straightPhase_re_average]
  rw [quadrantBond_apply,hamiltonian_apply,hamiltonian_apply]
  rw [hm (1,0) (by decide) (by decide),hm (-(1,0)) (by decide) (by decide),
    hm (0,1) (by decide) (by decide),hm (-(0,1)) (by decide) (by decide),
    hm (1,-1) (by decide) (by decide),hm (-(1,-1)) (by decide) (by decide),
    hm (1,1) (by decide) (by decide),hm (-(1,1)) (by decide) (by decide)]
  ring

private theorem axis_average (α : ℝ) (k : ℤ) :
    (axisMagneticPhase α k+axisMagneticPhase (-α) k)/2 =
      (Real.cos (Real.pi*α*(k : ℝ)) : ℂ) := by
  have hv (β : ℝ) : straightPhase β (0,1) (k,0) = axisMagneticPhase β k := by
    simp [straightPhase,determinant,axisMagneticPhase]
  rw [← hv α,← hv (-α),← straightPhase_re_average,hv α]
  exact congrArg Complex.ofReal (Complex.exp_ofReal_mul_I_re _)

private theorem phase_re (α : ℝ) (v p : Site) :
    (straightPhase α v p).re = Real.cos (Real.pi*α*(determinant p v : ℝ)) := by
  unfold straightPhase
  rw [show (Real.pi : ℂ)*(α : ℂ)*(determinant p v : ℂ) =
    ((Real.pi*α*(determinant p v : ℝ) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

private theorem cos_axis_neg (α : ℝ) (k : ℤ) :
    Real.cos (Real.pi*α*(-(k : ℝ))) = Real.cos (Real.pi*α*(k : ℝ)) := by
  rw [mul_neg,Real.cos_neg]


private theorem quadrantBond_horizontal (α : ℝ) (t : Hoppings) (f : Plane)
    (k : ℤ) (hk : k ≠ 0) (hb : aboveAxisForce t f k = belowAxisForce t f k) :
    quadrantBondOperator α t f (k,0) =
      (quadrantWeight (k,0) : ℂ) *
        ((hamiltonian α t f (k,0)+hamiltonian (-α) t f (k,0))/2) := by
  have hw : quadrantWeight (k,0) = 1/2 := by
    simp [quadrantWeight,hk]
  have hm (v : Site) (hv : |v.1| ≤ 1) :
      midpointWeight (k,0) v =
        if v.2 = 0 then 1/2 else if (0 < k ↔ 0 < v.2) then 1 else 0 :=
    midpointWeight_horizontal_axis k hk v hv
  rw [quadrantBond_apply,hamiltonian_horizontal_axis,hamiltonian_horizontal_axis,neg_neg,hw]
  simp only [midpointCoefficient,phase_re]
  rw [hm (1,0) (by decide),hm (-(1,0)) (by decide),
    hm (0,1) (by decide),hm (-(0,1)) (by decide),
    hm (1,-1) (by decide),hm (-(1,-1)) (by decide),
    hm (1,1) (by decide),hm (-(1,1)) (by decide)]
  have hθ := axis_average α k
  have hr :
      ((1/2 : ℝ) : ℂ) *
        ((t.east*(f (k+1,0)+f (k-1,0)) +
          axisMagneticPhase α k*aboveAxisForce t f k + axisMagneticPhase (-α) k*belowAxisForce t f k +
          (t.east*(f (k+1,0)+f (k-1,0)) +
          axisMagneticPhase (-α) k*aboveAxisForce t f k + axisMagneticPhase α k*belowAxisForce t f k))/2) =
        (1/2 : ℂ) * (t.east*(f (k+1,0)+f (k-1,0))) +
          (Real.cos (Real.pi*α*(k : ℝ)) : ℂ)*aboveAxisForce t f k := by
    rw [← hb,← hθ]
    push_cast
    ring
  rw [hr]
  by_cases hs : 0 < k <;> (first | (have _ : ¬0 < k := hs; rw [hb]) | skip)
  all_goals
    simp only [aboveAxisForce,belowAxisForce]
    norm_num [hs,determinant,cos_axis_neg,sub_eq_add_neg]
    simp only [show k + 1 = 1 + k by omega, show k + -1 = -1 + k by omega]
    ring


private theorem quadrantBond_vertical (α : ℝ) (t : Hoppings) (f : Plane)
    (k : ℤ) (hk : k ≠ 0) (hb : leftAxisForce t f k = rightAxisForce t f k) :
    quadrantBondOperator α t f (0,k) =
      (quadrantWeight (0,k) : ℂ) *
        ((hamiltonian α t f (0,k)+hamiltonian (-α) t f (0,k))/2) := by
  have hw : quadrantWeight (0,k) = 1/2 := by
    simp [quadrantWeight,hk]
  have hm (v : Site) (hv : |v.2| ≤ 1) :
      midpointWeight (0,k) v =
        if v.1 = 0 then 1/2 else if (0 < k ↔ 0 < v.1) then 1 else 0 :=
    midpointWeight_vertical_axis k hk v hv
  rw [quadrantBond_apply,hamiltonian_vertical_axis,hamiltonian_vertical_axis,neg_neg,hw]
  simp only [midpointCoefficient,phase_re]
  rw [hm (1,0) (by decide),hm (-(1,0)) (by decide),
    hm (0,1) (by decide),hm (-(0,1)) (by decide),
    hm (1,-1) (by decide),hm (-(1,-1)) (by decide),
    hm (1,1) (by decide),hm (-(1,1)) (by decide)]
  have hθ := axis_average α k
  have hr :
      ((1/2 : ℝ) : ℂ) *
        ((t.north*(f (0,k+1)+f (0,k-1)) +
          axisMagneticPhase α k*leftAxisForce t f k + axisMagneticPhase (-α) k*rightAxisForce t f k +
          (t.north*(f (0,k+1)+f (0,k-1)) +
          axisMagneticPhase (-α) k*leftAxisForce t f k + axisMagneticPhase α k*rightAxisForce t f k))/2) =
        (1/2 : ℂ) * (t.north*(f (0,k+1)+f (0,k-1))) +
          (Real.cos (Real.pi*α*(k : ℝ)) : ℂ)*leftAxisForce t f k := by
    rw [← hb,← hθ]
    push_cast
    ring
  rw [hr]
  by_cases hs : 0 < k <;> (first | (have _ : 0 < k := hs; rw [hb]) | skip)
  all_goals
    simp only [leftAxisForce,rightAxisForce]
    norm_num [hs,determinant,cos_axis_neg,sub_eq_add_neg]
    simp only [show k + 1 = 1 + k by omega, show k + -1 = -1 + k by omega]
    ring


/-- At all nonorigin sites, the real midpoint-weighted hopping is the
site weight times the original driven hopping. -/
theorem quadrantBond_resolvent_nonorigin {α : ℝ} (hα : Irrational α) (t : Hoppings) {E : ℂ}
    (hE : E ∉ spectrum ℂ (hamiltonian α t)) {p : Site} (hp : p ≠ (0,0)) :
    let f := resolvent (hamiltonian α t) E origin
    quadrantBondOperator α t f p = (quadrantWeight p : ℂ)*hamiltonian α t f p := by
  intro f
  have havg : quadrantBondOperator α t f p = (quadrantWeight p : ℂ) *
        ((hamiltonian α t f p+hamiltonian (-α) t f p)/2) := by
    obtain ⟨x,y⟩ := p
    by_cases hx : x = 0
    · subst x
      have hy : y ≠ 0 := fun h => hp (by rw [h])
      exact quadrantBond_vertical α t f y hy (vertical_axis_balance hα t hE hy)
    · by_cases hy : y = 0
      · subst y
        exact quadrantBond_horizontal α t f x hx (horizontal_axis_balance hα t hE hx)
      · exact quadrantBond_offAxes α t f (x,y) hx hy
  rw [havg,congrArg (fun v : Plane => v p) (reverseField_resolvent_response α t hE)]
  ring

def quadrantForce (α : ℝ) (t : Hoppings) (E : ℂ) : ℂ :=
  originTrace (quadrantBondOperator α t * resolvent (hamiltonian α t) E)

theorem quadrantResponse_eq_force {α : ℝ} (hα : Irrational α) (t : Hoppings) {E : ℂ}
    (hE : E ∉ spectrum ℂ (hamiltonian α t)) :
    let f := resolvent (hamiltonian α t) E origin
    quadrantBondOperator α t f - E • quadrantSiteOperator f = quadrantForce α t E • origin := by
  intro f
  have h := (planeGapEquiv (hamiltonian α t) E hE).apply_symm_apply origin
  rw [planeGapEquiv_symm_apply,planeGapEquiv_apply] at h
  change E • f - hamiltonian α t f = origin at h
  let u : Plane := quadrantBondOperator α t f - E • quadrantSiteOperator f
  change u = _
  have hu : ∀ p : Site, p ≠ (0,0) → u p = 0 := by
    intro p hp
    have he := congrArg (fun v : Plane => v p) h
    change (E • f - hamiltonian α t f : Plane) p = origin p at he
    simp only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      origin,lp.single_apply_ne 2 (0,0) 1 hp,sub_eq_zero] at he
    change (quadrantBondOperator α t f - E • quadrantSiteOperator f : Plane) p = 0
    simp only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      quadrantSiteOperator_apply]
    have hw := quadrantBond_resolvent_nonorigin hα t hE hp
    change quadrantBondOperator α t f p = _ at hw
    rw [hw, ← he]
    ring
  rw [residual_eq_smul_origin hu]
  have h0 : u (0,0) = quadrantForce α t E := by
    change (quadrantBondOperator α t f - E • quadrantSiteOperator f : Plane) (0,0) = _
    simp only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      quadrantSiteOperator_apply]
    have hz : quadrantWeight (0,0) = 0 := by simp [quadrantWeight]
    rw [hz,Complex.ofReal_zero,zero_mul,mul_zero,sub_zero]
    rfl
  rw [h0]

#print axioms quadrantResponse_eq_force

open scoped InnerProductSpace

theorem quadrantForce_at_vacancy {α : ℝ} (hα : Irrational α) (t : Hoppings) {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    (hv : originTrace (resolvent (hamiltonian α t) (E : ℂ)) = 0) :
    let v := resolvent (hamiltonian α t) (E : ℂ) origin
    quadrantForce α t (E : ℂ) = -((inner ℂ (quadrantSiteOperator v) v) / (‖v‖^2 : ℝ)) := by
  intro v
  let H := hamiltonian α t
  let K := quadrantBondOperator α t
  let Q := quadrantSiteOperator
  let R := resolvent H (E : ℂ)
  let dv : Plane := (-(R^2)) origin
  let F : PlaneOperator := K - (E : ℂ) • Q
  have hR := spectrum.hasDerivAt_resolvent_const_left (spectrum.notMem_iff.mp hE)
  have hvD : HasDerivAt (fun z : ℂ => resolvent H z origin) dv (E : ℂ) :=
    (ContinuousLinearMap.apply ℂ Plane origin).hasFDerivAt.comp_hasDerivAt _ hR
  have hFD : HasDerivAt (fun z : ℂ => K - z • Q) (-Q) (E : ℂ) := by
    simpa [Pi.sub_def] using (hasDerivAt_const (E : ℂ) K).sub ((hasDerivAt_id (E : ℂ)).smul_const Q)
  have hleft : HasDerivAt (fun z : ℂ => (K-z • Q) (resolvent H z origin))
      (F dv-Q v) (E : ℂ) := by
    simpa [F,v,sub_eq_add_neg,add_comm] using hFD.clm_apply hvD
  let traceK : PlaneOperator →L[ℂ] ℂ := originTrace.comp (ContinuousLinearMap.mul ℂ PlaneOperator K)
  have hbD : HasDerivAt (quadrantForce α t) (traceK (-R^2)) (E : ℂ) :=
    traceK.hasFDerivAt.comp_hasDerivAt _ hR
  have heq : (fun z : ℂ => (K-z • Q) (resolvent H z origin)) =ᶠ[nhds (E : ℂ)]
      (fun z : ℂ => quadrantForce α t z • origin) := by
    filter_upwards [(spectrum.isClosed H).isOpen_compl.eventually_mem hE] with z hz
    exact quadrantResponse_eq_force hα t hz
  have hdiff := hleft.unique ((hbD.smul_const origin).congr_of_eventuallyEq heq)
  have hQ : IsSelfAdjoint Q := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    unfold Q quadrantSiteOperator
    rw [planeWeightedShift_adjoint]
    ext w p
    simp [planeWeightedShift_apply]
  have hF : IsSelfAdjoint F := by
    have hEQ : IsSelfAdjoint ((E : ℂ) • Q) :=
      (show IsSelfAdjoint (E : ℂ) by simp [isSelfAdjoint_iff]).smul hQ
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    change (K-(E : ℂ) • Q).adjoint = _
    rw [map_sub,ContinuousLinearMap.isSelfAdjoint_iff'.mp hEQ,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (quadrantBondOperator_selfAdjoint α t)]
  have hpair := quadrantSource_pair_identity F Q hF ((originTrace_eq_inner _).symm.trans hv)
    (quadrantResponse_eq_force hα t hE) hdiff
  change inner ℂ (Q v) v = quadrantForce α t (E : ℂ) * inner ℂ dv origin at hpair
  have hgreen : inner ℂ dv origin = -((‖v‖^2 : ℝ) : ℂ) := by
    have ha := ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (planeResolvent_selfAdjoint_real H (hamiltonian_selfAdjoint α t) E)
    change R.adjoint = R at ha
    have he := ContinuousLinearMap.adjoint_inner_left R origin (R origin)
    rw [ha] at he
    change inner ℂ (-(R (R origin))) origin = _
    rw [inner_neg_left,he,inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    rfl
  rw [hgreen, mul_neg] at hpair
  have hn : (↑(‖v‖^2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (planeResolvent_origin_ne_zero hE)))
  rw [← neg_div, eq_div_iff hn, hpair,neg_neg]

#print axioms quadrantForce_at_vacancy

/-- The logarithmic restoring-path velocity has factors 1, 1, 0 and 2. -/
def restoringVelocity (_C D x y s : ℝ) : Hoppings := ⟨s*x,s*y,0,2*s^2*D⟩

theorem restoringVelocity_origin_eval (α C D x y s : ℝ) (f : Plane) :
    hamiltonian α (restoringVelocity C D x y s) f (0,0) =
      2*quadrantBondOperator α (restoringHops C D x y s) f (0,0) := by
  rw [hamiltonian_apply,quadrantBond_apply]
  norm_num [restoringVelocity,restoringHops,midpointCoefficient,
    show ((0,0) : Site) = 0 by rfl,midpointWeight_atOrigin,quadrantWeight,phase_re,
    straightPhase,determinant]
  ring

theorem restoringVelocity_source (α C D x y s : ℝ) :
    hamiltonian α (restoringVelocity C D x y s) origin =
      (2 : ℂ) • quadrantBondOperator α (restoringHops C D x y s) origin := by
  let A := hamiltonian α (restoringVelocity C D x y s)
  let B := (2 : ℂ) • quadrantBondOperator α (restoringHops C D x y s)
  change A origin = B origin
  have hA := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (hamiltonian_selfAdjoint α (restoringVelocity C D x y s))
  have hB := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    ((show IsSelfAdjoint (2 : ℂ) by simp).smul
      (quadrantBondOperator_selfAdjoint α (restoringHops C D x y s)))
  apply ext_inner_left ℂ
  intro f
  have hAA := ContinuousLinearMap.adjoint_inner_right A f origin
  have hBB := ContinuousLinearMap.adjoint_inner_right B f origin
  change A.adjoint = A at hA
  change B.adjoint = B at hB
  rw [hA] at hAA
  rw [hB] at hBB
  rw [hAA,hBB]
  have he : inner ℂ origin (A f) = inner ℂ origin (B f) := by
    have h := restoringVelocity_origin_eval α C D x y s f
    change A f (0,0) = B f (0,0) at h
    simpa [origin,lp.inner_single_left] using h
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he

theorem restoringVelocity_trace_force (α C D x y s : ℝ) (E : ℂ) :
    originTrace (hamiltonian α (restoringVelocity C D x y s) *
      resolvent (hamiltonian α (restoringHops C D x y s)) E) =
      2*quadrantForce α (restoringHops C D x y s) E :=
  restoringVelocity_origin_eval α C D x y s _

#print axioms restoringVelocity_source
#print axioms restoringVelocity_trace_force

theorem restoringVelocity_hasDerivAt (α C D x y ℓ : ℝ) :
    HasDerivAt (fun u : ℝ => hamiltonian α (restoringHops C D x y (Real.exp u)))
      (hamiltonian α (restoringVelocity C D x y (Real.exp ℓ))) ℓ := by
  let bond (v : Site) := magneticHop α v + star (magneticHop α v)
  have hx := ((Real.hasDerivAt_exp ℓ).mul_const x).ofReal_comp.smul_const (bond (1,0))
  have hy := ((Real.hasDerivAt_exp ℓ).mul_const y).ofReal_comp.smul_const (bond (0,1))
  have hC := (hasDerivAt_const ℓ (C : ℂ)).smul_const (bond (1,-1))
  have hD' : HasDerivAt (fun u : ℝ => (Real.exp u)^2*D)
      (2*(Real.exp ℓ)^2*D) ℓ := by
    convert ((Real.hasDerivAt_exp ℓ).pow 2).mul_const D using 1; ring
  have hD := hD'.ofReal_comp.smul_const (bond (1,1))
  simpa [hamiltonian,restoringHops,restoringVelocity,pairedHop,bond,Pi.add_def] using
    ((hx.add hy).add hC).add hD

#print axioms restoringVelocity_hasDerivAt
end ExtendedHarper
