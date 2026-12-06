import ExtendedHarper.VacancyRankOne
import ExtendedHarper.MagneticTrace

/-! The rank-one vacancy condition for the actual plane operator: a mode
on the punctured lattice has exactly one possibly nonzero residual
coordinate in its extension by zero. -/

noncomputable section
namespace ExtendedHarper

def planeOriginEval : Plane →ₗ[ℂ] ℂ where
  toFun v := v (0,0)
  map_add' u v := by rw [lp.coeFn_add]; rfl
  map_smul' a v := by rw [lp.coeFn_smul]; rfl

@[simp] theorem planeOriginEval_origin : planeOriginEval origin = 1 := by
  change origin (0,0) = 1
  unfold origin
  exact
    lp.single_apply_self 2 (0,0) 1

def planeGapEquiv (H : PlaneOperator) (E : ℂ) (hE : E ∉ spectrum ℂ H) : Plane ≃L[ℂ] Plane :=
  ContinuousLinearEquiv.ofUnit (spectrum.notMem_iff.mp hE).unit

theorem planeGapEquiv_apply (H : PlaneOperator) (E : ℂ) (hE : E ∉ spectrum ℂ H) (v : Plane) :
    planeGapEquiv H E hE v = E • v-H v := by
  change (↑(spectrum.notMem_iff.mp hE).unit : PlaneOperator) v = _
  rw [IsUnit.unit_spec,Algebra.algebraMap_eq_smul_one]
  rfl

theorem planeGapEquiv_symm_apply (H : PlaneOperator) (E : ℂ) (hE : E ∉ spectrum ℂ H) (v : Plane) :
    (planeGapEquiv H E hE).symm v = resolvent H E v := by
  rw [spectrum.resolvent_eq (spectrum.notMem_iff.mp hE)]
  rfl

def PlaneVacancyMode (H : PlaneOperator) (E : ℂ) (v : Plane) : Prop :=
  v ≠ 0 ∧ v (0,0) = 0 ∧ ∀ p : Site, p ≠ (0,0) → (E • v-H v : Plane) p = 0

theorem residual_eq_smul_origin {u : Plane}
    (hu : ∀ p : Site, p ≠ (0,0) → u p = 0) :
    u = u (0,0) • origin := by
  ext p
  rw [lp.coeFn_smul]
  change u p = u (0,0)*origin p
  by_cases h : p = (0,0)
  · subst p
    simp [origin]
  · rw [hu p h,origin,lp.single_apply_ne 2 (0,0) 1 h,mul_zero]

theorem planeVacancyMode_iff_rankOne {H : PlaneOperator} {E : ℂ} (hE : E ∉ spectrum ℂ H) (v : Plane) :
    PlaneVacancyMode H E v ↔ VacancyMode (planeGapEquiv H E hE).toLinearEquiv planeOriginEval origin v := by
  constructor
  · rintro ⟨hn,h0,hp⟩
    refine ⟨hn,h0,(E • v-H v : Plane) (0,0),?_⟩
    change planeGapEquiv H E hE v = _
    rw [planeGapEquiv_apply]
    exact residual_eq_smul_origin hp
  · rintro ⟨hn,h0,a,hp⟩
    refine ⟨hn,h0,fun p hp' => ?_⟩
    change planeGapEquiv H E hE v = _ at hp
    rw [planeGapEquiv_apply] at hp
    rw [hp,lp.coeFn_smul]
    change a*origin p = 0
    rw [origin,lp.single_apply_ne 2 (0,0) 1 hp',mul_zero]

theorem planeVacancy_iff_resolvent_origin_zero {H : PlaneOperator} {E : ℂ} (hE : E ∉ spectrum ℂ H) :
    (∃ v, PlaneVacancyMode H E v) ↔ originTrace (resolvent H E) = 0 := by
  simp only [planeVacancyMode_iff_rankOne hE]
  rw [vacancyMode_unitForce_iff planeOriginEval_origin]
  change planeOriginEval ((planeGapEquiv H E hE).symm origin) = 0 ↔ _
  rw [planeGapEquiv_symm_apply]
  rfl

theorem planeVacancyMode_eq_smul_resolvent_origin {H : PlaneOperator} {E : ℂ} (hE : E ∉ spectrum ℂ H)
    {v : Plane} (hv : PlaneVacancyMode H E v) :
    ∃ a : ℂ, a ≠ 0 ∧ v = a • resolvent H E origin := by
  obtain ⟨_,a,ha,he⟩ := vacancyMode_rankOne planeOriginEval_origin ((planeVacancyMode_iff_rankOne hE v).mp hv)
  change v = a • (planeGapEquiv H E hE).symm origin at he
  rw [planeGapEquiv_symm_apply] at he
  exact ⟨a,ha,he⟩

#print axioms planeVacancy_iff_resolvent_origin_zero
#print axioms planeVacancyMode_eq_smul_resolvent_origin
end ExtendedHarper
