import ExtendedHarper.QuadrantPairing

/-! The weighted source equation and two-energy pairing for driven
responses at every real flux. Axis balance at rational flux comes from
finite power responses and approximation at that fixed field. -/

noncomputable section
open Filter Set Topology
open scoped InnerProductSpace
namespace ExtendedHarper

/-- Away from the origin, the midpoint-weighted real hopping gives the
site weight times the original driven hopping. -/
theorem quadrantBond_resolvent_nonorigin_all_flux (α : ℝ) (t : Hoppings) {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) {p : Site} (hp : p ≠ (0,0)) :
    let f := resolvent (hamiltonian α t) (E : ℂ) origin
    quadrantBondOperator α t f p = (quadrantWeight p : ℂ) * hamiltonian α t f p := by
  intro f
  have havg : quadrantBondOperator α t f p = (quadrantWeight p : ℂ) *
      ((hamiltonian α t f p + hamiltonian (-α) t f p) / 2) := by
    obtain ⟨x,y⟩ := p
    by_cases hx : x = 0
    · subst x
      have hy : y ≠ 0 := fun h => hp (by rw [h])
      exact quadrantBond_vertical α t f y hy (vertical_axis_balance_resolvent_all_flux α t hE hy)
    · by_cases hy : y = 0
      · subst y
        exact quadrantBond_horizontal α t f x hx
          (horizontal_axis_balance_resolvent_all_flux α t hE hx)
      · exact quadrantBond_offAxes α t f (x,y) hx hy
  rw [havg, congrArg (fun v : Plane => v p) (reverseField_resolvent_response α t hE)]
  ring

/-- The source equation of Proposition 5.1, Step 4, at every flux, rational or
irrational. No continuity of the resolvent in the flux is used. -/
theorem quadrantResponse_eq_force_all_flux (α : ℝ) (t : Hoppings) {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) :
    let f := resolvent (hamiltonian α t) (E : ℂ) origin
    quadrantBondOperator α t f - (E : ℂ) • quadrantSiteOperator f =
      quadrantForce α t (E : ℂ) • origin := by
  intro f
  have h := (planeGapEquiv (hamiltonian α t) (E : ℂ) hE).apply_symm_apply origin
  rw [planeGapEquiv_symm_apply, planeGapEquiv_apply] at h
  change (E : ℂ) • f - hamiltonian α t f = origin at h
  let u : Plane := quadrantBondOperator α t f - (E : ℂ) • quadrantSiteOperator f
  change u = _
  have hu (p : Site) (hp : p ≠ (0,0)) : u p = 0 := by
    have he := congrArg (fun v : Plane => v p) h
    change ((E : ℂ) • f - hamiltonian α t f : Plane) p = origin p at he
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      origin, lp.single_apply_ne 2 (0,0) 1 hp, sub_eq_zero] at he
    change (quadrantBondOperator α t f - (E : ℂ) • quadrantSiteOperator f : Plane) p = 0
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      quadrantSiteOperator_apply]
    have hw := quadrantBond_resolvent_nonorigin_all_flux α t hE hp
    change quadrantBondOperator α t f p = _ at hw
    rw [hw, ← he]
    ring
  rw [residual_eq_smul_origin hu]
  have h0 : u (0,0) = quadrantForce α t (E : ℂ) := by
    change (quadrantBondOperator α t f - (E : ℂ) • quadrantSiteOperator f : Plane) (0,0) = _
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      quadrantSiteOperator_apply]
    have hz : quadrantWeight (0,0) = 0 := by simp [quadrantWeight]
    rw [hz, Complex.ofReal_zero, zero_mul, mul_zero, sub_zero]
    rfl
  rw [h0]

/-- At a real stationary energy, compare the responses at two
energies. In particular this applies to any interior stationary point of
a rational-field gap. -/
theorem quadrantForce_twoEnergy_pair_all_flux (α : ℝ) (t : Hoppings)
    {E e : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    (he : (e : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    (hv : planeRealGreen (hamiltonian α t) e = 0) :
    let H := hamiltonian α t
    let u := resolvent H (E : ℂ) origin
    let v := resolvent H (e : ℂ) origin
    quadrantForce α t (e : ℂ) * originTrace (resolvent H (E : ℂ)) =
      (↑(E-e) : ℂ) * inner ℂ (quadrantSiteOperator u) v := by
  intro H u v
  have hQ : IsSelfAdjoint quadrantSiteOperator := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    unfold quadrantSiteOperator
    rw [planeWeightedShift_adjoint]
    ext w p
    simp [planeWeightedShift_apply]
  have hinner : inner ℂ u origin = originTrace (resolvent H (E : ℂ)) := by
    rw [originTrace_eq_inner]
    have hR := ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (planeResolvent_selfAdjoint_real H (hamiltonian_selfAdjoint α t) E)
    have h := ContinuousLinearMap.adjoint_inner_left (resolvent H (E : ℂ)) origin origin
    rw [hR] at h
    exact h
  have hv0 : originTrace (resolvent H (e : ℂ)) = 0 :=
    Complex.ext hv (originTrace_resolvent_im_zero H (hamiltonian_selfAdjoint α t) e)
  rw [← hinner]
  exact quadrantSource_twoEnergy_pair (quadrantBondOperator α t) quadrantSiteOperator
    (quadrantBondOperator_selfAdjoint α t) hQ E e
    (quadrantResponse_eq_force_all_flux α t hE) (quadrantResponse_eq_force_all_flux α t he)
    ((originTrace_eq_inner _).symm.trans hv0)

private theorem hasDerivAt_restrict_real {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {f : ℂ → V} {df : V} {x : ℝ}
    (h : HasDerivAt f df (x : ℂ)) : HasDerivAt (fun t : ℝ => f (t : ℂ)) df x := by
  have hF := (h.hasFDerivAt.restrictScalars ℝ).comp x Complex.ofRealCLM.hasFDerivAt
  change HasDerivAt (f ∘ Complex.ofReal) df x
  have hd : ((ContinuousLinearMap.toSpanSingleton ℂ df).restrictScalars ℝ
      ∘L Complex.ofRealCLM) 1 = df := by
    change (1 : ℂ) • df = df
    simp
  exact hd ▸ hF.hasDerivAt

set_option maxHeartbeats 1500000 in
/-- Differentiate the exact midpoint-weighted equation along the real
resolvent and pair with the vacancy mode. This works at every flux. -/
theorem quadrantForce_at_stationary_differentiated (α : ℝ) (t : Hoppings)
    {E : ℝ} (he : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    (hgreen0 : planeRealGreen (hamiltonian α t) E = 0) :
    let v := resolvent (hamiltonian α t) (E : ℂ) origin
    quadrantForce α t (E : ℂ) = -(inner ℂ (quadrantSiteOperator v) v) / (‖v‖^2 : ℝ) := by
  intro v
  have hv : originTrace (resolvent (hamiltonian α t) (E : ℂ)) = 0 :=
    Complex.ext hgreen0 (originTrace_resolvent_im_zero _ (hamiltonian_selfAdjoint α t) E)
  let H := hamiltonian α t
  let K := quadrantBondOperator α t
  let Q := quadrantSiteOperator
  let R := resolvent H (E : ℂ)
  let dv : Plane := (-(R^2)) origin
  let F : PlaneOperator := K - (E : ℂ) • Q
  have hR := spectrum.hasDerivAt_resolvent_const_left (spectrum.notMem_iff.mp he)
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
  have heq : (fun z : ℝ => (K-(z : ℂ) • Q) (resolvent H (z : ℂ) origin)) =ᶠ[nhds E]
      (fun z : ℝ => quadrantForce α t (z : ℂ) • origin) := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
      ((spectrum.isClosed H).isOpen_compl.eventually_mem he)] with z hz
    exact quadrantResponse_eq_force_all_flux α t hz
  have hdiff := (hasDerivAt_restrict_real hleft).unique
    ((hasDerivAt_restrict_real (hbD.smul_const origin)).congr_of_eventuallyEq heq)
  have hQ : IsSelfAdjoint Q := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    unfold Q quadrantSiteOperator
    rw [planeWeightedShift_adjoint]
    ext w p
    simp [planeWeightedShift_apply]
  have hF : IsSelfAdjoint F := by
    have heQ : IsSelfAdjoint ((E : ℂ) • Q) :=
      (show IsSelfAdjoint (E : ℂ) by simp [isSelfAdjoint_iff]).smul hQ
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    change (K-(E : ℂ) • Q).adjoint = _
    rw [map_sub,ContinuousLinearMap.isSelfAdjoint_iff'.mp heQ,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (quadrantBondOperator_selfAdjoint α t)]
  have hpair := quadrantSource_pair_identity F Q hF ((originTrace_eq_inner _).symm.trans hv)
    (quadrantResponse_eq_force_all_flux α t he) hdiff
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
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (planeResolvent_origin_ne_zero he)))
  apply (eq_div_iff hn).mpr
  change quadrantForce α t (E : ℂ) * (↑(‖v‖^2) : ℂ) = - inner ℂ (Q v) v
  rw [hpair, neg_neg]

end ExtendedHarper
