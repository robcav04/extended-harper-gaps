import ExtendedHarper.Operator
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.Algebra.StarSubalgebra

/-! The vector state at the origin is a trace on the magnetic algebra.
Prove it on Weyl monomials, extend bilinearly and then by norm closure. -/

noncomputable section

namespace ExtendedHarper

def originTraceLinear : PlaneOperator →ₗ[ℂ] ℂ where
  toFun A := A origin (0,0)
  map_add' A B := by simp
  map_smul' a A := by simp [smul_eq_mul]

def originTrace : PlaneOperator →L[ℂ] ℂ :=
  originTraceLinear.mkContinuous 1 (by
    intro A
    have h0 : ‖origin‖ = 1 := by
      simp only [origin, lp.norm_single (show (0 : ENNReal) < 2 by norm_num), norm_one]
    calc
      ‖originTraceLinear A‖ ≤ ‖A origin‖ :=
        lp.norm_apply_le_norm (show (2 : ENNReal) ≠ 0 by norm_num) _ _
      _ ≤ ‖A‖ * ‖origin‖ := A.le_opNorm _
      _ = 1 * ‖A‖ := by rw [h0, mul_one, one_mul])

@[simp] theorem originTrace_apply (A : PlaneOperator) : originTrace A = A origin (0,0) := rfl

theorem originTrace_hop (α : ℝ) (v : Site) :
    originTrace (magneticHop α v) = if v = 0 then 1 else 0 := by
  classical
  simp only [originTrace_apply, magneticHop_apply, origin, straightPhase, determinant,
    zero_mul, sub_self, Int.cast_zero, mul_zero, Complex.exp_zero,
    one_mul, lp.coeFn_single]
  by_cases h : v = (0 : Site)
  · subst v; simp
  · simp [h]

theorem originTrace_hop_mul_cyclic (α : ℝ) (v u : Site) :
    originTrace (magneticHop α v * magneticHop α u) =
      originTrace (magneticHop α u * magneticHop α v) := by
  simp only [magneticHop_mul, map_smul, originTrace_hop, smul_eq_mul]
  rw [add_comm u v]
  by_cases h : v+u = 0
  · have hu : u = -v := by
      exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)
    subst u
    have hd1 : determinant v (-v) = 0 := by
      simp only [determinant, Prod.fst_neg, Prod.snd_neg]
      ring
    have hd2 : determinant (-v) v = 0 := by
      simp only [determinant, Prod.fst_neg, Prod.snd_neg]
      ring
    simp [straightPhase, hd1, hd2]
  · simp [h]

def hopSpan (α : ℝ) : Submodule ℂ PlaneOperator :=
  Submodule.span ℂ (Set.range (magneticHop α))

theorem mem_hopSpan (α : ℝ) (v : Site) : magneticHop α v ∈ hopSpan α :=
  Submodule.subset_span ⟨v,rfl⟩

theorem hopSpan_mul (α : ℝ) {A B : PlaneOperator}
    (hA : A ∈ hopSpan α) (hB : B ∈ hopSpan α) : A * B ∈ hopSpan α := by
  refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ hopSpan α)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA hB
  · rintro _ _ ⟨v,rfl⟩ ⟨u,rfl⟩
    rw [magneticHop_mul]
    exact (hopSpan α).smul_mem _ (mem_hopSpan α _)
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact (hopSpan α).add_mem hx hy
  · intro x y z _ _ _ hx hy
    rw [mul_add]
    exact (hopSpan α).add_mem hx hy
  · intro r x y _ _ hxy
    rw [smul_mul_assoc]
    exact (hopSpan α).smul_mem _ hxy
  · intro r x y _ _ hxy
    rw [mul_smul_comm]
    exact (hopSpan α).smul_mem _ hxy

theorem hopSpan_star (α : ℝ) {A : PlaneOperator} (hA : A ∈ hopSpan α) :
    star A ∈ hopSpan α := by
  refine Submodule.span_induction (p := fun x _ => star x ∈ hopSpan α) ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨v,rfl⟩
    rw [magneticHop_adjoint]
    exact mem_hopSpan α _
  · rw [show star (0 : PlaneOperator) = 0 from map_zero ContinuousLinearMap.adjoint]
    exact (hopSpan α).zero_mem
  · intro x y _ _ hx hy
    have h : star (x+y) = star x + star y := map_add ContinuousLinearMap.adjoint x y
    rw [h]
    exact (hopSpan α).add_mem hx hy
  · intro r x _ hx
    rw [star_smul]
    exact (hopSpan α).smul_mem _ hx

/-- The algebra of finite linear combinations of magnetic translations. -/
def magneticPolynomials (α : ℝ) : StarSubalgebra ℂ PlaneOperator where
  carrier := hopSpan α
  zero_mem' := (hopSpan α).zero_mem
  one_mem' := by rw [← magneticHop_zero α]; exact mem_hopSpan α _
  add_mem' := (hopSpan α).add_mem
  mul_mem' := hopSpan_mul α
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← magneticHop_zero α]
    exact (hopSpan α).smul_mem _ (mem_hopSpan α _)
  star_mem' := hopSpan_star α

theorem originTrace_hopSpan_cyclic (α : ℝ) {A B : PlaneOperator}
    (hA : A ∈ hopSpan α) (hB : B ∈ hopSpan α) :
    originTrace (A * B) = originTrace (B * A) := by
  refine Submodule.span_induction₂
    (p := fun a b _ _ => originTrace (a * b) = originTrace (b * a))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA hB
  · rintro _ _ ⟨v,rfl⟩ ⟨u,rfl⟩
    exact originTrace_hop_mul_cyclic α v u
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ hx hy
    simp only [add_mul, mul_add, map_add, hx, hy]
  · intro x y z _ _ _ hx hy
    simp only [add_mul, mul_add, map_add, hx, hy]
  · intro r x y _ _ hxy
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, hxy]
  · intro r x y _ _ hxy
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, hxy]

def magneticAlgebra (α : ℝ) : StarSubalgebra ℂ PlaneOperator :=
  (magneticPolynomials α).topologicalClosure

theorem originTrace_cyclic (α : ℝ) {A B : PlaneOperator}
    (hA : A ∈ magneticAlgebra α) (hB : B ∈ magneticAlgebra α) :
    originTrace (A*B) = originTrace (B*A) := by
  have hA' : A ∈ closure (hopSpan α : Set PlaneOperator) := hA
  have hB' : B ∈ closure (hopSpan α : Set PlaneOperator) := hB
  have hfirst (b : PlaneOperator) (hb : b ∈ hopSpan α) :
      originTrace (A*b) = originTrace (b*A) := by
    apply closure_minimal
      (s := (hopSpan α : Set PlaneOperator))
      (t := {a | originTrace (a*b) = originTrace (b*a)})
      (fun a ha => originTrace_hopSpan_cyclic α ha hb) _ hA'
    exact isClosed_eq (originTrace.continuous.comp (continuous_id.mul continuous_const))
      (originTrace.continuous.comp (continuous_const.mul continuous_id))
  exact closure_minimal (s := (hopSpan α : Set PlaneOperator))
    (t := {b | originTrace (A*b) = originTrace (b*A)}) hfirst
    (isClosed_eq (originTrace.continuous.comp (continuous_const.mul continuous_id))
      (originTrace.continuous.comp (continuous_id.mul continuous_const))) hB'

theorem hamiltonian_mem_magneticPolynomials (α : ℝ) (t : Hoppings) :
    hamiltonian α t ∈ magneticPolynomials α := by
  have hp (r : ℝ) (v : Site) : pairedHop α r v ∈ magneticPolynomials α :=
    (hopSpan α).smul_mem _
      ((hopSpan α).add_mem (mem_hopSpan α v) (hopSpan_star α (mem_hopSpan α v)))
  unfold hamiltonian
  exact (magneticPolynomials α).add_mem
    ((magneticPolynomials α).add_mem
      ((magneticPolynomials α).add_mem (hp _ _) (hp _ _)) (hp _ _)) (hp _ _)

theorem hamiltonian_mem_magneticAlgebra (α : ℝ) (t : Hoppings) :
    hamiltonian α t ∈ magneticAlgebra α :=
  subset_closure (hamiltonian_mem_magneticPolynomials α t)

#print axioms originTrace_cyclic

end ExtendedHarper
