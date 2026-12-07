import ExtendedHarper.QuadrantAxisBalance
import ExtendedHarper.QuadrantWeightedOperator
import ExtendedHarper.QuadrantSourceIdentity
import ExtendedHarper.PlaneVacancy
import ExtendedHarper.RestoringParameters

/-! The part away from the origin of the midpoint-weighted real response equation (5.3).
-/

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

theorem quadrantBond_offAxes (α : ℝ) (t : Hoppings) (f : Plane) (p : Site)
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

theorem quadrantBond_horizontal (α : ℝ) (t : Hoppings) (f : Plane)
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

theorem quadrantBond_vertical (α : ℝ) (t : Hoppings) (f : Plane)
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

def quadrantForce (α : ℝ) (t : Hoppings) (E : ℂ) : ℂ :=
  originTrace (quadrantBondOperator α t * resolvent (hamiltonian α t) E)

open scoped InnerProductSpace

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
      2*quadrantForce α (restoringHops C D x y s) E := by
  let A := hamiltonian α (restoringVelocity C D x y s)
  let K := quadrantBondOperator α (restoringHops C D x y s)
  let v := resolvent (hamiltonian α (restoringHops C D x y s)) E origin
  rw [originTrace_eq_inner, quadrantForce, originTrace_eq_inner]
  change inner ℂ origin (A v) = 2*inner ℂ origin (K v)
  have hA := ContinuousLinearMap.adjoint_inner_right A v origin
  have hK := ContinuousLinearMap.adjoint_inner_right K v origin
  rw [show A.adjoint = A from ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (hamiltonian_selfAdjoint α (restoringVelocity C D x y s))] at hA
  rw [show K.adjoint = K from ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (quadrantBondOperator_selfAdjoint α (restoringHops C D x y s))] at hK
  have hAo : inner ℂ origin (A v) = inner ℂ (A origin) v := by
    simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) hA).symm
  have hKo : inner ℂ origin (K v) = inner ℂ (K origin) v := by
    simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) hK).symm
  rw [hAo, hKo, show A origin = (2 : ℂ) • K origin from
    restoringVelocity_source α C D x y s]
  simp only [inner_smul_left, map_ofNat]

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

end ExtendedHarper
