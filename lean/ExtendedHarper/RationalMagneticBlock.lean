import ExtendedHarper.DiagonalSpectrum
import ExtendedHarper.IrrationalReflection

/-! The q-site block at rational flux with the east Bloch wrap
distributed over the individual steps, as in §4.1. -/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate

def rationalFlux (p : ℤ) (q : ℕ) : ℝ := (p : ℝ)/(q : ℝ)

def blockHopPhase (α θ φ : ℝ) (j : ℤ) (v : Site) : ℂ :=
  Reflection.phase ((v.1 : ℝ)*θ+(v.2 : ℝ)*(φ+(2*(j : ℝ)+(v.1 : ℝ))*Real.pi*α))

theorem blockHopPhase_eq_eastward (α θ φ : ℝ) (j : ℤ) (v : Site) :
    blockHopPhase α θ φ j v = Reflection.phase ((v.1 : ℝ)*θ) *
      eastwardWeight α j v (φ : AddCircle PhasePeriod) := by
  rw [blockHopPhase,Reflection.phase_add,eastwardWeight,transverse_hop_phase]
  congr 1
  unfold Reflection.phase
  congr 1
  push_cast
  ring

/-- Exactly q-periodic in the longitudinal site, including unreduced
fluxes. Reducedness is only needed later for the transverse symmetry. -/
theorem blockHopPhase_periodic (p : ℤ) (q : ℕ) (hq : q ≠ 0) (θ φ : ℝ) (j : ℤ) (v : Site) :
    blockHopPhase (rationalFlux p q) θ φ (j+(q : ℤ)) v =
      blockHopPhase (rationalFlux p q) θ φ j v := by
  unfold blockHopPhase
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [show (v.1 : ℝ)*θ+(v.2 : ℝ)*(φ+(2*((j+(q:ℤ) : ℤ) : ℝ)+(v.1 : ℝ))*Real.pi*rationalFlux p q) =
    ((v.1 : ℝ)*θ+(v.2 : ℝ)*(φ+(2*(j : ℝ)+(v.1 : ℝ))*Real.pi*rationalFlux p q)) +
      ((v.2*p : ℤ) : ℝ)*(2*Real.pi) by
    unfold rationalFlux
    push_cast
    field_simp
    ring]
  rw [Reflection.phase_add,Reflection.phase_int_twopi,mul_one]

def blockIndex (q : ℕ) (hq : 0 < q) (j : ℤ) : Fin q :=
  ⟨(j % (q : ℤ)).toNat,by
    have h₁ : 0 ≤ j % (q : ℤ) := Int.emod_nonneg _ (by omega)
    have h₂ : j % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega⟩

theorem blockIndex_val (q : ℕ) (hq : 0 < q) (j : ℤ) :
    ((blockIndex q hq j).val : ℤ) = j % (q : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem blockIndex_cast (q : ℕ) (hq : 0 < q) (j : Fin q) :
    blockIndex q hq (j.val : ℤ) = j := by
  apply Fin.ext
  change (((j.val : ℤ) % (q : ℤ)).toNat) = j.val
  rw [Int.emod_eq_of_lt (by positivity) (by omega)]
  simp

theorem blockIndex_add_period (q : ℕ) (hq : 0 < q) (j d : ℤ) :
    blockIndex q hq (j+d*(q : ℤ)) = blockIndex q hq j := by
  apply Fin.ext
  simp [blockIndex,Int.add_emod]

def rationalBlockHop (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (v : Site) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun j l =>
    if blockIndex q hq ((j.val : ℤ)+v.1) = l then
      blockHopPhase (rationalFlux p q) θ φ (j.val : ℤ) v
    else 0

def rationalBlockPair (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ t : ℝ) (v : Site) :
    Matrix (Fin q) (Fin q) ℂ :=
  (t : ℂ) • (rationalBlockHop p q hq θ φ v + rationalBlockHop p q hq θ φ (-v))

def rationalMagneticBlock (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (t : Hoppings) :
    Matrix (Fin q) (Fin q) ℂ :=
  rationalBlockPair p q hq θ φ t.east (1,0) +
    rationalBlockPair p q hq θ φ t.north (0,1) +
    rationalBlockPair p q hq θ φ t.southeast (1,-1) +
    rationalBlockPair p q hq θ φ t.northeast (1,1)

open scoped Matrix

/-- A labelled step acts at its wrapped site even when several steps
land on one entry (in particular for q=1 and q=2). -/
theorem rationalBlockHop_apply (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (v : Site)
    (z : Fin q → ℂ) (j : Fin q) :
    (rationalBlockHop p q hq θ φ v *ᵥ z) j =
      blockHopPhase (rationalFlux p q) θ φ (j.val : ℤ) v *
        z (blockIndex q hq ((j.val : ℤ)+v.1)) := by
  simp only [rationalBlockHop,Matrix.mulVec,dotProduct,ite_mul]
  rw [Finset.sum_eq_single_of_mem (blockIndex q hq ((j.val : ℤ)+v.1)) (Finset.mem_univ _)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]

#print axioms blockHopPhase_periodic
#print axioms rationalBlockHop_apply

end ExtendedHarper
