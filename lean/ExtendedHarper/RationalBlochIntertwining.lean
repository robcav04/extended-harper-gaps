import ExtendedHarper.RationalCellHops

/-! The actual periodic Jacobi row is intertwined with multiplication
by the boundary-wrap Bloch matrix. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter
open scoped Matrix

def boundaryCircleHop (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (v : Site)
    (ψ : AddCircle PhasePeriod) : Matrix (Fin q) (Fin q) ℂ :=
  fun j l => if blockIndex q hq ((j.val : ℤ)+v.1) = l then
    fourier (longitudinalCell q ((j.val : ℤ)+v.1)) ψ *
      eastwardWeight (rationalFlux p q) (j.val : ℤ) v (φ : AddCircle PhasePeriod) else 0

theorem boundaryCircleHop_mulVec (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (v : Site)
    (ψ : AddCircle PhasePeriod) (f : Fin q → ℂ) (j : Fin q) :
    (boundaryCircleHop p q hq φ v ψ *ᵥ f) j =
    fourier (longitudinalCell q ((j.val : ℤ)+v.1)) ψ *
      eastwardWeight (rationalFlux p q) (j.val : ℤ) v (φ : AddCircle PhasePeriod) *
      f (blockIndex q hq ((j.val : ℤ)+v.1)) := by
  simp only [Matrix.mulVec,dotProduct,boundaryCircleHop,ite_mul,zero_mul]
  rw [Finset.sum_eq_single_of_mem (blockIndex q hq ((j.val : ℤ)+v.1)) (Finset.mem_univ _)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]

theorem phase_fourier_real (d : ℤ) (r : ℝ) :
    fourier d (r : AddCircle PhasePeriod) = Reflection.phase ((d : ℝ)*r) := by
  rw [fourier_coe_apply]
  unfold Reflection.phase
  congr 1
  simp only [PhasePeriod,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
  field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]

theorem boundaryCircleHop_real (p : ℤ) (q : ℕ) (hq : 0 < q) (ψ φ : ℝ) (v : Site) :
    boundaryCircleHop p q hq φ v (ψ : AddCircle PhasePeriod) =
      rationalBoundaryHop p q hq ψ φ v := by
  ext j l
  have he : blockHopPhase (rationalFlux p q) 0 φ (j.val : ℤ) v =
      eastwardWeight (rationalFlux p q) (j.val : ℤ) v (φ : AddCircle PhasePeriod) := by
    simpa [Reflection.phase] using blockHopPhase_eq_eastward (rationalFlux p q) 0 φ (j.val : ℤ) v
  simp only [boundaryCircleHop,rationalBoundaryHop,phase_fourier_real,he]

def BlochIntertwines {q : ℕ} (hq : 0 < q) (A : RowOperator)
    (M : AddCircle PhasePeriod → Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ (f : Row) (j : Fin q), ⇑(longitudinalBloch hq (A f) j) =ᵐ[AddCircle.haarAddCircle]
    fun ψ => (M ψ *ᵥ (fun l => longitudinalBloch hq f l ψ)) j

theorem rationalRowHop_BlochIntertwines (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (v : Site) :
    BlochIntertwines hq (rationalRowHop p q hq φ v) (boundaryCircleHop p q hq φ v) := by
  intro f j
  let m := longitudinalCell q ((j.val : ℤ)+v.1)
  let F := longitudinalBloch hq f (blockIndex q hq ((j.val : ℤ)+v.1))
  let c := eastwardWeight (rationalFlux p q) (j.val : ℤ) v (φ : AddCircle PhasePeriod)
  rw [longitudinalBloch_hop]
  change ⇑(c • characterMul m F) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul c (characterMul m F),characterMul_coe m F] with ψ h₁ h₂
  rw [boundaryCircleHop_mulVec]
  simp only [Pi.smul_apply,smul_eq_mul] at h₁
  rw [h₁,h₂]
  unfold c
  ring

theorem BlochIntertwines.add {q : ℕ} {hq : 0 < q} {A B : RowOperator}
    {M N : AddCircle PhasePeriod → Matrix (Fin q) (Fin q) ℂ}
    (hA : BlochIntertwines hq A M) (hB : BlochIntertwines hq B N) :
    BlochIntertwines hq (A+B) (fun ψ => M ψ+N ψ) := by
  intro f j
  simp only [add_apply,map_add,lp.coeFn_add,Pi.add_apply]
  filter_upwards [Lp.coeFn_add (longitudinalBloch hq (A f) j)
    (longitudinalBloch hq (B f) j),hA f j,hB f j] with ψ hh ha hb
  simp only [Pi.add_apply] at hh
  rw [hh,ha,hb,Matrix.add_mulVec,Pi.add_apply]

theorem BlochIntertwines.smul {q : ℕ} {hq : 0 < q} {A : RowOperator}
    {M : AddCircle PhasePeriod → Matrix (Fin q) (Fin q) ℂ}
    (hA : BlochIntertwines hq A M) (c : ℂ) :
    BlochIntertwines hq (c • A) (fun ψ => c • M ψ) := by
  intro f j
  simp only [smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply]
  filter_upwards [Lp.coeFn_smul c (longitudinalBloch hq (A f) j),hA f j] with ψ hh ha
  simp only [Pi.smul_apply] at hh
  rw [hh,ha,Matrix.smul_mulVec,Pi.smul_apply]

def rationalBoundaryPair (p : ℤ) (q : ℕ) (hq : 0 < q) (ψ φ t : ℝ) (v : Site) :
    Matrix (Fin q) (Fin q) ℂ :=
  (t : ℂ) • (rationalBoundaryHop p q hq ψ φ v+rationalBoundaryHop p q hq ψ φ (-v))

def rationalBoundaryBlock (p : ℤ) (q : ℕ) (hq : 0 < q) (ψ φ : ℝ) (t : Hoppings) :
    Matrix (Fin q) (Fin q) ℂ :=
  rationalBoundaryPair p q hq ψ φ t.east (1,0) +
    rationalBoundaryPair p q hq ψ φ t.north (0,1) +
    rationalBoundaryPair p q hq ψ φ t.southeast (1,-1) +
    rationalBoundaryPair p q hq ψ φ t.northeast (1,1)

def boundaryCirclePair (p : ℤ) (q : ℕ) (hq : 0 < q) (ψ : AddCircle PhasePeriod)
    (φ t : ℝ) (v : Site) : Matrix (Fin q) (Fin q) ℂ :=
  (t : ℂ) • (boundaryCircleHop p q hq φ v ψ+boundaryCircleHop p q hq φ (-v) ψ)

def boundaryCircleBlock (p : ℤ) (q : ℕ) (hq : 0 < q) (ψ : AddCircle PhasePeriod)
    (φ : ℝ) (t : Hoppings) : Matrix (Fin q) (Fin q) ℂ :=
  boundaryCirclePair p q hq ψ φ t.east (1,0) +
    boundaryCirclePair p q hq ψ φ t.north (0,1) +
    boundaryCirclePair p q hq ψ φ t.southeast (1,-1) +
    boundaryCirclePair p q hq ψ φ t.northeast (1,1)

private def rationalRowPair (p : ℤ) (q : ℕ) (hq : 0 < q) (φ r : ℝ) (v : Site) : RowOperator :=
  (r : ℂ) • (rationalRowHop p q hq φ v+rationalRowHop p q hq φ (-v))

theorem rationalRow_eq_pairs (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (t : Hoppings) :
    eastwardJacobiOperator (rationalFlux p q) t (φ : AddCircle PhasePeriod) =
      rationalRowPair p q hq φ t.east (1,0) +
        rationalRowPair p q hq φ t.north (0,1) +
        rationalRowPair p q hq φ t.southeast (1,-1) +
        rationalRowPair p q hq φ t.northeast (1,1) := by
  ext f j
  rw [eastwardJacobiOperator_apply]
  simp only [rationalRowPair,rationalRowHop,smul_apply,
    add_apply,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,weightedRowShift_apply]
  simp only [eastwardWeight_neg,add_zero,eastwardWeight_east, map_one,one_mul,
    jacobiRowAction,eastwardBond,eastwardSiteEnergy,map_add,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Prod.fst_neg,sub_eq_add_neg]
  have hreal (z : ℂ) : z+(starRingEnd ℂ) z = 2*(z.re : ℂ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.add_conj z
  simp only [neg_zero,add_zero]
  linear_combination -((t.north : ℂ)*f j) * hreal (eastwardWeight (rationalFlux p q) j (0,1) (φ : AddCircle PhasePeriod))

theorem rationalRow_BlochIntertwines (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (t : Hoppings) :
    BlochIntertwines hq (eastwardJacobiOperator (rationalFlux p q) t (φ : AddCircle PhasePeriod))
      (fun ψ => boundaryCircleBlock p q hq ψ φ t) := by
  have h (r : ℝ) (v : Site) :
      BlochIntertwines hq (rationalRowPair p q hq φ r v) (fun ψ => boundaryCirclePair p q hq ψ φ r v) :=
    ((rationalRowHop_BlochIntertwines p q hq φ v).add
      (rationalRowHop_BlochIntertwines p q hq φ (-v))).smul (r : ℂ)
  rw [rationalRow_eq_pairs p q hq]
  exact (((h _ _).add (h _ _)).add (h _ _)).add (h _ _)

theorem boundaryCircleBlock_real (p : ℤ) (q : ℕ) (hq : 0 < q) (ψ φ : ℝ) (t : Hoppings) :
    boundaryCircleBlock p q hq (ψ : AddCircle PhasePeriod) φ t =
      rationalBoundaryBlock p q hq ψ φ t := by
  simp only [boundaryCircleBlock,boundaryCirclePair,boundaryCircleHop_real,
    rationalBoundaryBlock,rationalBoundaryPair]

#print axioms rationalRow_BlochIntertwines

end ExtendedHarper
