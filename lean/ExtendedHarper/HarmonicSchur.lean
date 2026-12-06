import ExtendedHarper.HarmonicRows
import ExtendedHarper.ReflectionPairs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Analytic.Constructions

/-! The finite guarded harmonic matrix and the nonresonant inverse in
§3.1. Its indices and matrix entries are the ones from the row waves. -/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate

def rowFreeEnergy (w : ℝ) (R : ℤ) (h : ℕ) (C : ℝ) (ν : ℤ) : ℝ :=
  2*C*Real.cos (harmonicMomentum w R h ν)

theorem harmonicMomentum_reflect (w : ℝ) (R : ℤ) (h : ℕ) (ν : ℤ) :
    harmonicMomentum w R h ((h : ℤ)-ν) =
      -harmonicMomentum w R h ν + (R : ℝ)*(2*Real.pi) := by
  unfold harmonicMomentum
  push_cast
  ring

theorem rowFreeEnergy_reflect (w : ℝ) (R : ℤ) (h : ℕ) (C : ℝ) (ν : ℤ) :
    rowFreeEnergy w R h C ((h : ℤ)-ν) = rowFreeEnergy w R h C ν := by
  rw [rowFreeEnergy, harmonicMomentum_reflect, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  rfl

/-- Irrationality excludes all other resonances, including the
negative and extra positive indices of the guarded interval. -/
theorem rowFreeEnergy_eq_at_resonance_iff (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C : ℝ) (hC : C ≠ 0) (ν : ℤ) :
    rowFreeEnergy (Real.pi*α) R h C ν = rowFreeEnergy (Real.pi*α) R h C 0 ↔
      ν = 0 ∨ ν = (h : ℤ) := by
  constructor
  · intro he
    unfold rowFreeEnergy at he
    have hc := mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hC) he
    rcases Real.cos_eq_cos_iff.mp hc.symm with ⟨k,hk|hk⟩
    · left
      by_contra hn
      have hir := irrational_intCast_mul_iff.mpr ⟨hn,hα⟩
      have hp : (ν : ℝ)*α = k := by
        unfold harmonicMomentum at hk
        push_cast at hk
        have hh : 2*Real.pi * ((ν : ℝ)*α-(k : ℝ)) = 0 := by linear_combination hk
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))
      exact (hir.ne_int k) hp
    · right
      by_contra hn
      have hir : Irrational (((ν-(h : ℤ) : ℤ) : ℝ)*α) :=
        irrational_intCast_mul_iff.mpr ⟨sub_ne_zero.mpr hn,hα⟩
      have hp : (((ν-(h : ℤ) : ℤ) : ℝ)*α) = (k-R : ℤ) := by
        unfold harmonicMomentum at hk
        push_cast at hk ⊢
        have hh : 2*Real.pi * (((ν : ℝ)-(h : ℝ))*α-((k : ℝ)-(R : ℝ))) = 0 := by
          linear_combination hk
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))
      exact (hir.ne_int (k-R)) hp
  · rintro (rfl|rfl)
    · rfl
    · simpa only [sub_zero] using rowFreeEnergy_reflect (Real.pi*α) R h C 0

def harmonicSingle (w : ℝ) (R : ℤ) (h : ℕ) (x y s : ℝ) (ν : ℤ) : ℂ :=
  (s : ℂ)*((y : ℂ)+(x : ℂ)*Reflection.phase (harmonicMomentum w R h ν+w))

def harmonicDouble (w : ℝ) (R : ℤ) (h : ℕ) (D s : ℝ) (ν : ℤ) : ℂ :=
  ((s^2*D : ℝ) : ℂ)*Reflection.phase (harmonicMomentum w R h ν+2*w)

/-- The row is the destination harmonic and the column the source harmonic. -/
def harmonicEntry (w : ℝ) (R : ℤ) (h : ℕ) (C D x y s : ℝ) (i j : ℤ) : ℂ :=
  if i = j then (rowFreeEnergy w R h C j : ℂ)
  else if i = j+1 then harmonicSingle w R h x y s j
  else if i = j+2 then harmonicDouble w R h D s j
  else if j = i+1 then conj (harmonicSingle w R h x y s i)
  else if j = i+2 then conj (harmonicDouble w R h D s i)
  else 0

theorem harmonicEntry_at_zero (w : ℝ) (R : ℤ) (h : ℕ) (C D x y : ℝ) (i j : ℤ) :
    harmonicEntry w R h C D x y 0 i j = if i = j then (rowFreeEnergy w R h C j : ℂ) else 0 := by
  by_cases he : i = j
  · simp [harmonicEntry,he]
  · simp only [harmonicEntry, he, ite_false]
    split_ifs <;> simp [harmonicSingle, harmonicDouble]

theorem harmonicEntry_hermitian (w : ℝ) (R : ℤ) (h : ℕ) (C D x y s : ℝ) (i j : ℤ) :
    conj (harmonicEntry w R h C D x y s j i) = harmonicEntry w R h C D x y s i j := by
  unfold harmonicEntry
  split_ifs <;> try omega
  all_goals
    first
    | rfl
    | exact star_star _
    | exact map_zero _
    | subst j; exact Complex.conj_ofReal _

private theorem harmonic_phase_reflect_step (w : ℝ) (R : ℤ) (h : ℕ) (j v : ℤ) :
    Reflection.phase (harmonicMomentum w R h ((h : ℤ)-(j+v)) + (v : ℝ)*w) =
      conj (Reflection.phase (harmonicMomentum w R h j + (v : ℝ)*w)) := by
  rw [harmonicMomentum_reflect, harmonicMomentum_add]
  have he : -(harmonicMomentum w R h j + 2*(v : ℝ)*w) +
        (R : ℝ)*(2*Real.pi) + (v : ℝ)*w =
      -(harmonicMomentum w R h j + (v : ℝ)*w) + (R : ℝ)*(2*Real.pi) := by ring
  rw [he, Reflection.phase_add, Reflection.phase_int_twopi, mul_one, ← Reflection.phase_inv]
  rw [Reflection.phase_inv]
  unfold Reflection.phase
  rw [← Complex.exp_conj]
  push_cast
  simp
  congr 1
  ring

theorem harmonicEntry_reflect (w : ℝ) (R : ℤ) (h : ℕ) (C D x y s : ℝ) (i j : ℤ) :
    harmonicEntry w R h C D x y s ((h : ℤ)-i) ((h : ℤ)-j) =
      harmonicEntry w R h C D x y s i j := by
  have hs (k : ℤ) : harmonicSingle w R h x y s ((h : ℤ)-(k+1)) =
      conj (harmonicSingle w R h x y s k) := by
    unfold harmonicSingle
    have hh := harmonic_phase_reflect_step w R h k 1
    push_cast at hh
    rw [one_mul] at hh
    simp only [hh, map_mul, map_add, Complex.conj_ofReal]
  have hd (k : ℤ) : harmonicDouble w R h D s ((h : ℤ)-(k+2)) =
      conj (harmonicDouble w R h D s k) := by
    unfold harmonicDouble
    have hh := harmonic_phase_reflect_step w R h k 2
    norm_num at hh
    simp only [hh, map_mul, Complex.conj_ofReal]
  unfold harmonicEntry
  split_ifs <;> try omega
  · rw [rowFreeEnergy_reflect]
  · rename_i h
    rw [h, hs]
  · rename_i h
    rw [h, hd]
  · rename_i h
    rw [h, hs]
    exact star_star _
  · rename_i h
    rw [h, hd]
    exact star_star _
  · rfl

def guardedIndices (h : ℕ) : Finset ℤ := Finset.Icc (-(h : ℤ)-1) (2*(h : ℤ)+1)

abbrev HarmonicInterior (h : ℕ) :=
  ↥((guardedIndices h).filter (fun i => i ≠ (0 : ℤ) ∧ i ≠ (h : ℤ)))

def interiorHarmonicMatrix (w : ℝ) (R : ℤ) (h : ℕ) (C D x y s : ℝ) :
    Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ :=
  fun i j => harmonicEntry w R h C D x y s i.val j.val

def interiorDetuning (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) :
    Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ :=
  (E : ℂ) • 1 - interiorHarmonicMatrix w R h C D x y s

theorem interiorDetuning_at_zero (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) :
    interiorDetuning w R h C D x y E 0 =
      Matrix.diagonal (fun j => ((E-rowFreeEnergy w R h C j.val : ℝ) : ℂ)) := by
  ext i j
  by_cases he : i = j
  · subst i
    simp [interiorDetuning, interiorHarmonicMatrix, harmonicEntry_at_zero]
  · have hv : i.val ≠ j.val := fun hh => he (Subtype.ext hh)
    simp [interiorDetuning, interiorHarmonicMatrix, harmonicEntry_at_zero,
      Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he, hv]

theorem interiorDetuning_isUnit_at_resonance (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    IsUnit (interiorDetuning (Real.pi*α) R h C D x y (rowFreeEnergy (Real.pi*α) R h C 0) 0) := by
  rw [interiorDetuning_at_zero]
  apply (Matrix.isUnit_diagonal).mpr
  apply Pi.isUnit_iff.mpr
  intro j
  apply isUnit_iff_ne_zero.mpr
  have hj := (Finset.mem_filter.mp j.property).2
  exact_mod_cast sub_ne_zero.mpr (fun he =>
    ((rowFreeEnergy_eq_at_resonance_iff α hα R h C hC j.val).mp he.symm).elim hj.1 hj.2)

#print axioms rowFreeEnergy_eq_at_resonance_iff
#print axioms harmonicEntry_reflect
#print axioms harmonicEntry_hermitian
#print axioms interiorDetuning_isUnit_at_resonance

section Neumann

open Filter Topology
open scoped Matrix.Norms.Operator

theorem harmonicEntry_continuous (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y : ℝ) (i j : ℤ) :
    Continuous (fun s => harmonicEntry w R h C D x y s i j) := by
  unfold harmonicEntry
  split_ifs <;> (try simp only [harmonicSingle, harmonicDouble]) <;> fun_prop

theorem interiorDetuning_continuous (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y : ℝ) :
    Continuous (fun p : ℝ × ℝ => interiorDetuning w R h C D x y p.1 p.2) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) *
    (1 : Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ) i j -
    harmonicEntry w R h C D x y p.2 i.val j.val)
  exact (Complex.continuous_ofReal.comp continuous_fst |>.mul continuous_const).sub
    ((harmonicEntry_continuous w R h C D x y i.val j.val).comp continuous_snd)

private theorem inverse_sub_neumann {A : Type*} [NormedRing A] [HasSummableGeomSeries A]
    (D P : A) (hD : IsUnit D) (hq : ‖Ring.inverse D * P‖ < 1) :
    Ring.inverse (D-P) = (∑' n : ℕ, (Ring.inverse D * P)^n) * Ring.inverse D := by
  obtain ⟨u, rfl⟩ := hD
  let q := Ring.inverse (u : A) * P
  let v := Units.oneSub q hq
  have he : (u : A) - P = (↑(u*v) : A) := by
    change (u : A) - P = (u : A) * (1-q)
    rw [mul_sub, mul_one, show (u : A) * q = P by
      simp only [q, Ring.inverse_unit, ← mul_assoc, Units.mul_inv, one_mul]]
  rw [he, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
  change (∑' n : ℕ, q^n) * (↑u⁻¹ : A) = _
  rw [Ring.inverse_unit]
  simp only [q, Ring.inverse_unit]

/-- The nonresonant inverse has a convergent geometric expansion with
the actual diagonal energy detunings left in the unperturbed matrix.
The expansion is valid on one neighborhood of (E₀,0), with the
scaled perturbation bounded in the absolute row-sum norm by 1/2. -/
theorem interior_detuning_neumann (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀, (0 : ℝ)),
      let T0 := interiorDetuning w R h C D x y p.1 0
      let L := interiorHarmonicMatrix w R h C D x y p.2 - interiorHarmonicMatrix w R h C D x y 0
      let q := Ring.inverse T0 * L
      IsUnit T0 ∧ ‖q‖ < (1:ℝ)/2 ∧
        Ring.inverse (interiorDetuning w R h C D x y p.1 p.2) =
          (∑' n : ℕ, q^n) * Ring.inverse T0 := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let T0 (p : ℝ × ℝ) := interiorDetuning w R h C D x y p.1 0
  let L (p : ℝ × ℝ) :=
    interiorHarmonicMatrix w R h C D x y p.2 - interiorHarmonicMatrix w R h C D x y 0
  have hT0 : Continuous T0 :=
    (interiorDetuning_continuous w R h C D x y).comp (continuous_fst.prodMk continuous_const)
  have hL : Continuous L := by
    apply continuous_matrix
    intro i j
    exact ((harmonicEntry_continuous w R h C D x y i.val j.val).comp continuous_snd).sub
      continuous_const
  have hbase : IsUnit (T0 (E₀,0)) :=
    interiorDetuning_isUnit_at_resonance α hα R h C D x y hC
  have hunit : ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,0), IsUnit (T0 p) :=
    hT0.continuousAt.eventually (Units.isOpen.mem_nhds hbase)
  have hinv : ContinuousAt Ring.inverse (T0 (E₀,0)) := by
    obtain ⟨u, hu⟩ := hbase
    exact hu ▸ NormedRing.inverse_continuousAt u
  have hq : ContinuousAt (fun p => Ring.inverse (T0 p) * L p) (E₀,0) :=
    (hinv.comp hT0.continuousAt).mul hL.continuousAt
  have hz : L (E₀,0) = 0 := sub_self _
  have hlt : ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,0), ‖Ring.inverse (T0 p) * L p‖ < (1:ℝ)/2 := by
    refine hq.norm.eventually (p := fun t : ℝ => t < 1/2) ?_
    apply isOpen_Iio.mem_nhds
    change ‖Ring.inverse (T0 (E₀,0)) * L (E₀,0)‖ < _
    rw [hz, mul_zero, norm_zero]
    norm_num
  filter_upwards [hunit,hlt] with p hu hl
  refine ⟨hu,hl,?_⟩
  have he : interiorDetuning w R h C D x y p.1 p.2 = T0 p - L p := by
    dsimp [interiorDetuning,T0,L]
    abel
  rw [he]
  exact inverse_sub_neumann _ _ hu (hl.trans (by norm_num))

#print axioms interior_detuning_neumann

end Neumann

open scoped Matrix

def resonantHarmonic (h : ℕ) (i : Fin 2) : ℤ :=
  if i = 0 then 0 else (h : ℤ)

def resonantBlock (w : ℝ) (R : ℤ) (h : ℕ) (C D x y s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => harmonicEntry w R h C D x y s (resonantHarmonic h i) (resonantHarmonic h j)

def resonantToInterior (w : ℝ) (R : ℤ) (h : ℕ) (C D x y s : ℝ) :
    Matrix (HarmonicInterior h) (Fin 2) ℂ :=
  fun i j => harmonicEntry w R h C D x y s i.val (resonantHarmonic h j)

def interiorToResonant (w : ℝ) (R : ℤ) (h : ℕ) (C D x y s : ℝ) :
    Matrix (Fin 2) (HarmonicInterior h) ℂ :=
  fun i j => harmonicEntry w R h C D x y s (resonantHarmonic h i) j.val

def effectiveResonantBlock (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  resonantBlock w R h C D x y s +
    interiorToResonant w R h C D x y s *
      (interiorDetuning w R h C D x y E s)⁻¹ *
        resonantToInterior w R h C D x y s

/-- Solving the interior equations by inversion is equivalent to
prescribing the resonant amplitudes and reconstructing the interior
amplitudes by the first equation in (3.4). -/
theorem interior_equation_iff (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ)
    (a : Fin 2 → ℂ) (b : HarmonicInterior h → ℂ)
    (hI : IsUnit (interiorDetuning w R h C D x y E s)) :
    (interiorDetuning w R h C D x y E s) *ᵥ b = resonantToInterior w R h C D x y s *ᵥ a ↔
      b = (interiorDetuning w R h C D x y E s)⁻¹ *ᵥ
        (resonantToInterior w R h C D x y s *ᵥ a) := by
  have hD := (Matrix.isUnit_iff_isUnit_det _).mp hI
  constructor
  · intro he
    have hv := congrArg (fun v => (interiorDetuning w R h C D x y E s)⁻¹ *ᵥ v) he
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD, Matrix.one_mulVec] at hv
  · intro he
    rw [he, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD, Matrix.one_mulVec]

/-- Substituting the determined interior amplitudes makes the
remaining equation exactly the printed effective two-by-two equation. -/
theorem eliminate_interior (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ)
    (a : Fin 2 → ℂ) (b : HarmonicInterior h → ℂ)
    (hI : IsUnit (interiorDetuning w R h C D x y E s))
    (he : (interiorDetuning w R h C D x y E s) *ᵥ b =
      resonantToInterior w R h C D x y s *ᵥ a) :
    resonantBlock w R h C D x y s *ᵥ a + interiorToResonant w R h C D x y s *ᵥ b =
      effectiveResonantBlock w R h C D x y E s *ᵥ a := by
  rw [(interior_equation_iff w R h C D x y E s a b hI).mp he, effectiveResonantBlock,
    Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem effectiveResonantBlock_hermitian (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) :
    (effectiveResonantBlock w R h C D x y E s).IsHermitian := by
  have hT : (resonantBlock w R h C D x y s).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    exact harmonicEntry_hermitian w R h C D x y s _ _
  have hI : (interiorHarmonicMatrix w R h C D x y s).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    exact harmonicEntry_hermitian w R h C D x y s _ _
  have hD : (interiorDetuning w R h C D x y E s).IsHermitian :=
    (Matrix.isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E)).sub hI
  have hB : (resonantToInterior w R h C D x y s)ᴴ = interiorToResonant w R h C D x y s := by
    ext i j
    exact harmonicEntry_hermitian w R h C D x y s _ _
  rw [effectiveResonantBlock, ← hB]
  exact hT.add (Matrix.isHermitian_conjTranspose_mul_mul _ hD.inv)

#print axioms eliminate_interior
#print axioms effectiveResonantBlock_hermitian

def reflectInterior (h : ℕ) : Equiv.Perm (HarmonicInterior h) := by
  have hf (i : HarmonicInterior h) :
      (h : ℤ)-i.val ∈ (guardedIndices h).filter (fun j => j ≠ (0:ℤ) ∧ j ≠ (h:ℤ)) := by
    have hi := Finset.mem_filter.mp i.property
    have hb := Finset.mem_Icc.mp hi.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega⟩
  exact ⟨fun i => ⟨(h : ℤ)-i.val,hf i⟩, fun i => ⟨(h : ℤ)-i.val,hf i⟩,
    fun i => Subtype.ext (by dsimp; ring), fun i => Subtype.ext (by dsimp; ring)⟩

@[simp] theorem reflectInterior_val (h : ℕ) (i : HarmonicInterior h) :
    (reflectInterior h i).val = (h : ℤ)-i.val := rfl

theorem resonantHarmonic_reflect (h : ℕ) (i : Fin 2) :
    resonantHarmonic h (Fin.revPerm i) = (h : ℤ)-resonantHarmonic h i := by
  fin_cases i <;> simp [resonantHarmonic,Fin.revPerm,Fin.rev]

theorem effectiveResonantBlock_reflect (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) :
    (effectiveResonantBlock w R h C D x y E s).submatrix Fin.revPerm Fin.revPerm =
      effectiveResonantBlock w R h C D x y E s := by
  let v : Equiv.Perm (Fin 2) := Fin.revPerm
  let u := reflectInterior h
  let A := resonantBlock w R h C D x y s
  let B := interiorToResonant w R h C D x y s
  let F := interiorDetuning w R h C D x y E s
  let G := resonantToInterior w R h C D x y s
  have hA : A.submatrix v v = A := by
    ext i j
    simp only [A,v,Matrix.submatrix_apply,resonantBlock,resonantHarmonic_reflect,harmonicEntry_reflect]
  have hB : B.submatrix v u = B := by
    ext i j
    simp only [B,v,u,Matrix.submatrix_apply,interiorToResonant,resonantHarmonic_reflect,
      reflectInterior_val,harmonicEntry_reflect]
  have hG : G.submatrix u v = G := by
    ext i j
    simp only [G,v,u,Matrix.submatrix_apply,resonantToInterior,resonantHarmonic_reflect,
      reflectInterior_val,harmonicEntry_reflect]
  have hF : F.submatrix u u = F := by
    have hi : (interiorHarmonicMatrix w R h C D x y s).submatrix u u =
        interiorHarmonicMatrix w R h C D x y s := by
      ext i j
      simp only [u,Matrix.submatrix_apply,interiorHarmonicMatrix,reflectInterior_val,harmonicEntry_reflect]
    ext i j
    change (E : ℂ) * (1 : Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ) (u i) (u j) -
      interiorHarmonicMatrix w R h C D x y s (u i) (u j) =
      (E : ℂ) * (1 : Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ) i j -
      interiorHarmonicMatrix w R h C D x y s i j
    rw [show interiorHarmonicMatrix w R h C D x y s (u i) (u j) =
        interiorHarmonicMatrix w R h C D x y s i j from congrFun (congrFun hi i) j]
    simp only [Matrix.one_apply, u.injective.eq_iff]
  have hFi : F⁻¹.submatrix u u = F⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv, hF]
  change (A+B*F⁻¹*G).submatrix v v = A+B*F⁻¹*G
  rw [Matrix.submatrix_add]
  change A.submatrix v v + (B*F⁻¹*G).submatrix v v = A+B*F⁻¹*G
  rw [← Matrix.submatrix_mul_equiv _ _ v u v,
    ← Matrix.submatrix_mul_equiv _ _ v u u, hA, hB, hFi, hG]

/-- Reflection and Hermiticity give a real equal-diagonal effective
pair, with distinct even and odd equations when the off-diagonal is nonzero. -/
theorem effectiveResonantBlock_real_pair (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) :
    ∃ a b : ℝ, effectiveResonantBlock w R h C D x y E s =
      !![(a : ℂ), (b : ℂ); (b : ℂ), (a : ℂ)] := by
  let M := effectiveResonantBlock w R h C D x y E s
  have hr := effectiveResonantBlock_reflect w R h C D x y E s
  have hh := effectiveResonantBlock_hermitian w R h C D x y E s
  have hdiag : M 1 1 = M 0 0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hr
  have hoff : M 1 0 = M 0 1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hr
  have ha : ((M 0 0).re : ℂ) = M 0 0 := Complex.conj_eq_iff_re.mp (hh.apply 0 0)
  have hb : ((M 0 1).re : ℂ) = M 0 1 := Complex.conj_eq_iff_re.mp (by
    have hm := hh.apply 0 1
    change conj (M 1 0) = M 0 1 at hm
    rwa [hoff] at hm)
  refine ⟨(M 0 0).re,(M 0 1).re,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact ha.symm | exact hb.symm | exact hdiag.trans ha.symm | exact hoff.trans hb.symm

#print axioms effectiveResonantBlock_real_pair

/-- Every nonzero entry carries the power of s equal to its step
length, and entries beyond distance two vanish. -/
theorem harmonicEntry_grading (w : ℝ) (R : ℤ) (h : ℕ) (C D x y s : ℝ) (i j : ℤ) :
    harmonicEntry w R h C D x y s i j =
      (s : ℂ) ^ (i-j).natAbs * harmonicEntry w R h C D x y 1 i j := by
  unfold harmonicEntry
  split_ifs
  · subst i
    simp
  · rename_i h₁ h₂
    rw [h₂, show (j+1-j : ℤ) = 1 by ring]
    simp [harmonicSingle]
  · rename_i h₁ h₂ h₃
    rw [h₃, show (j+2-j : ℤ) = 2 by ring]
    simp [harmonicDouble, mul_assoc]
  · rename_i h₁ h₂ h₃ h₄
    rw [h₄, show (i-(i+1) : ℤ) = -1 by ring]
    simp [harmonicSingle, Complex.conj_ofReal]
  · rename_i h₁ h₂ h₃ h₄ h₅
    rw [h₅, show (i-(i+2) : ℤ) = -2 by ring]
    simp [harmonicDouble,Complex.conj_ofReal,Complex.ofReal_pow,mul_assoc]
  · simp

private theorem resonantToInterior_at_zero (w : ℝ) (R : ℤ) (h : ℕ) (C D x y : ℝ) :
    resonantToInterior w R h C D x y 0 = 0 := by
  ext i j
  have hi := (Finset.mem_filter.mp i.property).2
  have hij : i.val ≠ resonantHarmonic h j := by unfold resonantHarmonic; split_ifs <;> tauto
  simp [resonantToInterior,harmonicEntry_at_zero,hij]

/-- At zero restoring parameter the pair block is just E₀ times
the identity, independently of the energy used in the interior inverse. -/
theorem effectiveResonantBlock_zero (w : ℝ) (R : ℤ) (h : ℕ) (hh : 0 < h) (C D x y E : ℝ) :
    effectiveResonantBlock w R h C D x y E 0 =
      (rowFreeEnergy w R h C 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hr : rowFreeEnergy w R h C (h : ℤ) = rowFreeEnergy w R h C 0 := by
    simpa only [sub_zero] using rowFreeEnergy_reflect w R h C 0
  have hn : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [effectiveResonantBlock, resonantToInterior_at_zero, Matrix.mul_zero, add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [resonantBlock, resonantHarmonic, harmonicEntry_at_zero, hr, hh.ne', Ne.symm hn]

#print axioms effectiveResonantBlock_zero
#print axioms harmonicEntry_grading

section FiniteOrder

open Filter Topology
open scoped Matrix.Norms.Operator BigOperators

/-- Truncating the interior inverse at any chosen order leaves exactly
a high power of the scaled off-diagonal matrix times the geometric
inverse. Thus the finite walk terms may be separated from the tail. -/
theorem interior_detuning_truncate (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (N : ℕ) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀, (0 : ℝ)),
      let T0 := interiorDetuning w R h C D x y p.1 0
      let L := interiorHarmonicMatrix w R h C D x y p.2 - interiorHarmonicMatrix w R h C D x y 0
      let q := Ring.inverse T0 * L
      Ring.inverse (interiorDetuning w R h C D x y p.1 p.2) =
        (∑ n ∈ Finset.range N, q^n) * Ring.inverse T0 +
          q^N * Ring.inverse (interiorDetuning w R h C D x y p.1 p.2) := by
  dsimp only
  filter_upwards [interior_detuning_neumann α hα R h C D x y hC] with p hp
  obtain ⟨_, hq, he⟩ := hp
  let U := Ring.inverse (interiorDetuning (Real.pi*α) R h C D x y p.1 0)
  let q := U * (interiorHarmonicMatrix (Real.pi*α) R h C D x y p.2 -
    interiorHarmonicMatrix (Real.pi*α) R h C D x y 0)
  let V := Ring.inverse (interiorDetuning (Real.pi*α) R h C D x y p.1 p.2)
  have hn : ‖q‖ < 1 := hq.trans (by norm_num)
  have hseries : V = (∑' n : ℕ, q^n) * U := he
  have hi : V = Ring.inverse (1-q) * U :=
    hseries.trans (congrArg (· * U) (geom_series_eq_inverse q hn))
  change V = (∑ n ∈ Finset.range N, q^n) * U + q^N*V
  calc
    V = Ring.inverse (1-q) * U := hi
    _ = ((∑ n ∈ Finset.range N, q^n) + q^N * Ring.inverse (1-q)) * U :=
      congrArg (· * U) (NormedRing.inverse_one_sub_nth_order' N hn)
    _ = (∑ n ∈ Finset.range N, q^n) * U + q^N * V := by rw [hi, add_mul, mul_assoc]

#print axioms interior_detuning_truncate

end FiniteOrder

section Analytic

private theorem harmonicEntry_analyticAt (w : ℝ) (R : ℤ) (h : ℕ) (C D x y : ℝ)
    (i j : ℤ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => harmonicEntry w R h C D x y q.2 i j) p := by
  have hs : AnalyticAt ℝ (fun q : ℝ × ℝ => (q.2 : ℂ)) p :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).analyticAt p
  have hsingle (k : ℤ) :
      AnalyticAt ℝ (fun q : ℝ × ℝ => harmonicSingle w R h x y q.2 k) p :=
    hs.mul analyticAt_const
  have hdouble (k : ℤ) :
      AnalyticAt ℝ (fun q : ℝ × ℝ => harmonicDouble w R h D q.2 k) p := by
    unfold harmonicDouble
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
    exact (hs.pow 2).mul analyticAt_const
  unfold harmonicEntry
  split_ifs
  · exact analyticAt_const
  · exact hsingle j
  · exact hdouble j
  · exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hsingle i)
  · exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hdouble i)
  · exact analyticAt_const

private theorem interiorDetuning_entry_analyticAt (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y : ℝ) (i j : HarmonicInterior h) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => interiorDetuning w R h C D x y q.1 q.2 i j) p := by
  have hE : AnalyticAt ℝ (fun q : ℝ × ℝ => (q.1 : ℂ)) p :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).analyticAt p
  change AnalyticAt ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) *
    (1 : Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ) i j -
    harmonicEntry w R h C D x y q.2 i.val j.val) p
  exact (hE.mul analyticAt_const).sub (harmonicEntry_analyticAt w R h C D x y _ _ p)

private theorem analyticAt_det_entries {n : Type*} [Fintype n] [DecidableEq n]
    (F : ℝ × ℝ → Matrix n n ℂ) (p : ℝ × ℝ)
    (hF : ∀ i j, AnalyticAt ℝ (fun q => F q i j) p) :
    AnalyticAt ℝ (fun q => (F q).det) p := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hF (σ i) i)

private theorem analyticAt_inverse_entries {n : Type*} [Fintype n] [DecidableEq n]
    (F : ℝ × ℝ → Matrix n n ℂ) (p : ℝ × ℝ) (hU : IsUnit (F p))
    (hF : ∀ i j, AnalyticAt ℝ (fun q => F q i j) p) (i j : n) :
    AnalyticAt ℝ (fun q => (F q)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  apply ((analyticAt_det_entries F p hF).inv
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU))).mul
  apply analyticAt_det_entries
  intro a b
  by_cases he : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne he]
    exact hF a b

/-- The effective pair coefficients are real analytic at (E₀,0).
The Neumann expansion established above is used to identify walks;
the entrywise determinant and adjugate identities certify analyticity. -/
theorem effectiveResonantBlock_entry_analyticAt (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (i j : Fin 2) :
    let w := Real.pi*α
    AnalyticAt ℝ (fun q : ℝ × ℝ => effectiveResonantBlock w R h C D x y q.1 q.2 i j)
      (rowFreeEnergy w R h C 0, (0 : ℝ)) := by
  dsimp only
  set w := Real.pi*α
  let p := (rowFreeEnergy w R h C 0, (0 : ℝ))
  have hI (a b : HarmonicInterior h) :
      AnalyticAt ℝ (fun q : ℝ × ℝ => (interiorDetuning w R h C D x y q.1 q.2)⁻¹ a b) p :=
    analyticAt_inverse_entries _ p
      (interiorDetuning_isUnit_at_resonance α hα R h C D x y hC)
      (fun a b => interiorDetuning_entry_analyticAt w R h C D x y a b p) a b
  simp only [effectiveResonantBlock, Matrix.add_apply, Matrix.mul_apply, resonantBlock,
    interiorToResonant, resonantToInterior]
  apply (harmonicEntry_analyticAt w R h C D x y _ _ p).add
  apply Finset.analyticAt_fun_sum
  intro k _
  apply AnalyticAt.mul
  · exact Finset.analyticAt_fun_sum _ fun l _ =>
      (harmonicEntry_analyticAt w R h C D x y _ _ p).mul (hI l k)
  · exact harmonicEntry_analyticAt w R h C D x y _ _ p

#print axioms effectiveResonantBlock_entry_analyticAt

end Analytic

/-- Scalar diagonal/off-diagonal coefficients of the real reflected
pair, with the sign of the off-diagonal retained. -/
def pairDiagonal (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) : ℝ :=
  (effectiveResonantBlock w R h C D x y E s 0 0).re

def pairCrossing (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) : ℝ :=
  (effectiveResonantBlock w R h C D x y E s 0 1).re

theorem effectiveResonantBlock_eq_coefficients (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E s : ℝ) :
    effectiveResonantBlock w R h C D x y E s =
      !![(pairDiagonal w R h C D x y E s : ℂ), (pairCrossing w R h C D x y E s : ℂ);
        (pairCrossing w R h C D x y E s : ℂ), (pairDiagonal w R h C D x y E s : ℂ)] := by
  obtain ⟨a,b,he⟩ := effectiveResonantBlock_real_pair w R h C D x y E s
  rw [pairDiagonal, pairCrossing, he]
  rfl

/-- The two scalar standing-wave equations on the effective pair. -/
theorem effectiveResonantBlock_even_odd (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) :
    let M := effectiveResonantBlock w R h C D x y E s
    let a := pairDiagonal w R h C D x y E s
    let b := pairCrossing w R h C D x y E s
    M *ᵥ ![(1 : ℂ),1] = ((a+b : ℝ) : ℂ) • ![(1 : ℂ),1] ∧
      M *ᵥ ![(1 : ℂ),-1] = ((a-b : ℝ) : ℂ) • ![(1 : ℂ),-1] := by
  dsimp only
  rw [effectiveResonantBlock_eq_coefficients]
  constructor <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem pairDiagonal_at_zero (w : ℝ) (R : ℤ) (h : ℕ) (hh : 0 < h) (C D x y E : ℝ) :
    pairDiagonal w R h C D x y E 0 = rowFreeEnergy w R h C 0 := by
  rw [pairDiagonal, effectiveResonantBlock_zero w R h hh]
  simp

theorem pairCrossing_at_zero (w : ℝ) (R : ℤ) (h : ℕ) (hh : 0 < h) (C D x y E : ℝ) :
    pairCrossing w R h C D x y E 0 = 0 := by
  rw [pairCrossing, effectiveResonantBlock_zero w R h hh]
  simp

/-- Both implicit energy equations have derivative exactly one in the
energy variable at zero restoring parameter, as in the manuscript. -/
theorem pair_equation_energy_derivative_at_zero (w : ℝ) (R : ℤ) (h : ℕ) (hh : 0 < h)
    (C D x y E σ : ℝ) :
    HasDerivAt (fun e => e - pairDiagonal w R h C D x y e 0 -
      σ * pairCrossing w R h C D x y e 0) 1 E := by
  simp_rw [pairDiagonal_at_zero w R h hh, pairCrossing_at_zero w R h hh, mul_zero, sub_zero]
  exact (hasDerivAt_id E).sub_const _

#print axioms effectiveResonantBlock_even_odd
#print axioms pair_equation_energy_derivative_at_zero

section TailEstimate
open Filter Topology
open scoped Matrix.Norms.Operator

private def interiorStepPart (w : ℝ) (R : ℤ) (h : ℕ) (C D x y : ℝ) (k : ℕ) :
    Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ := fun i j =>
  if (i.val-j.val).natAbs = k then harmonicEntry w R h C D x y 1 i.val j.val else 0

private theorem interiorPerturbation_eq (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y s : ℝ) :
    interiorHarmonicMatrix w R h C D x y s - interiorHarmonicMatrix w R h C D x y 0 =
      (s : ℂ) • interiorStepPart w R h C D x y 1 + (s : ℂ)^2 • interiorStepPart w R h C D x y 2 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    interiorHarmonicMatrix, interiorStepPart]
  rw [harmonicEntry_grading w R h C D x y s, harmonicEntry_at_zero]
  let a := i.val
  let b := j.val
  change (s : ℂ)^(a-b).natAbs * harmonicEntry w R h C D x y 1 a b -
      (if a = b then (rowFreeEnergy w R h C b : ℂ) else 0) =
    (s : ℂ) * (if (a-b).natAbs = 1 then harmonicEntry w R h C D x y 1 a b else 0) +
      (s : ℂ)^2 * (if (a-b).natAbs = 2 then harmonicEntry w R h C D x y 1 a b else 0)
  by_cases he : a = b
  · rw [he]
    simp [harmonicEntry]
  · by_cases h1 : (a-b).natAbs = 1
    · simp [he,h1]
    · by_cases h2 : (a-b).natAbs = 2
      · simp [he,h2]
      · have hz : harmonicEntry w R h C D x y 1 a b = 0 := by
          unfold harmonicEntry
          split_ifs <;> (first | rfl | omega)
        simp [he,h1,h2,hz]

private theorem interiorPerturbation_bound (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y s : ℝ) (hs : |s| ≤ 1) :
    ‖interiorHarmonicMatrix w R h C D x y s - interiorHarmonicMatrix w R h C D x y 0‖ ≤
      |s| * (‖interiorStepPart w R h C D x y 1‖ + ‖interiorStepPart w R h C D x y 2‖) := by
  rw [interiorPerturbation_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_add]
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg s]) (norm_nonneg _)


/-- The tail term in the finite Neumann expansion is bounded uniformly
near the resonant energy by a constant times the stated power of s. -/
theorem interior_detuning_tail_bound (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (N : ℕ) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)),
      let T0 := interiorDetuning w R h C D x y p.1 0
      let L := interiorHarmonicMatrix w R h C D x y p.2 - interiorHarmonicMatrix w R h C D x y 0
      let q := Ring.inverse T0 * L
      ‖q^N * Ring.inverse (interiorDetuning w R h C D x y p.1 p.2)‖ ≤ K*|p.2|^N := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let T0 (p : ℝ × ℝ) := interiorDetuning w R h C D x y p.1 0
  let T (p : ℝ × ℝ) := interiorDetuning w R h C D x y p.1 p.2
  let L (p : ℝ × ℝ) :=
    interiorHarmonicMatrix w R h C D x y p.2 - interiorHarmonicMatrix w R h C D x y 0
  let U := ‖Ring.inverse (T0 (E₀,0))‖ + 1
  let W := ‖interiorStepPart w R h C D x y 1‖ + ‖interiorStepPart w R h C D x y 2‖
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hbase : IsUnit (T0 (E₀,0)) :=
    interiorDetuning_isUnit_at_resonance α hα R h C D x y hC
  have hinv : ContinuousAt Ring.inverse (T0 (E₀,0)) := by
    obtain ⟨u,hu⟩ := hbase
    exact hu ▸ NormedRing.inverse_continuousAt u
  have hc : Continuous T := interiorDetuning_continuous w R h C D x y
  have hc₀ : Continuous T0 := hc.comp (continuous_fst.prodMk continuous_const)
  have hbd {F : ℝ × ℝ → Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ}
      (hF : Continuous F) (he : F (E₀,0) = T0 (E₀,0)) :
      ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,0), ‖Ring.inverse (F p)‖ < U := by
    have hi : ContinuousAt (fun p => Ring.inverse (F p)) (E₀,0) :=
      (he.symm ▸ hinv).comp hF.continuousAt
    refine hi.norm.eventually (p := fun r : ℝ => r < U) ?_
    apply isOpen_Iio.mem_nhds
    change ‖Ring.inverse (F (E₀,0))‖ < U
    rw [he]
    dsimp [U]
    linarith
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,0), |p.2| < 1 := by
    refine (continuous_abs.comp continuous_snd).continuousAt.eventually
      (p := fun r : ℝ => r < 1) ?_
    apply isOpen_Iio.mem_nhds
    change |(0:ℝ)| < 1
    norm_num
  refine ⟨(U*W)^N*U, by positivity,?_⟩
  filter_upwards [hbd hc rfl, hbd hc₀ rfl, hs] with p hV hV₀ hs'
  let q := Ring.inverse (T0 p) * L p
  have hq : ‖q‖ ≤ (U*W)*|p.2| :=
    calc
      ‖q‖ ≤ ‖Ring.inverse (T0 p)‖ * ‖L p‖ := norm_mul_le _ _
      _ ≤ U * (|p.2| * W) := mul_le_mul hV₀.le
        (interiorPerturbation_bound w R h C D x y p.2 hs'.le) (norm_nonneg _) hU
      _ = (U*W)*|p.2| := by ring
  have : Nonempty (HarmonicInterior h) := by
    refine ⟨⟨-1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_,?_⟩⟩⟩ <;> omega
  change ‖q^N * Ring.inverse (T p)‖ ≤ (U*W)^N*U*|p.2|^N
  calc
    ‖q^N * Ring.inverse (T p)‖ ≤ ‖q‖^N * U := by
      exact (norm_mul_le _ _).trans (mul_le_mul (norm_pow_le _ _) hV.le (norm_nonneg _) (by positivity))
    _ ≤ ((U*W)*|p.2|)^N * U :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq _) hU
    _ = (U*W)^N*U*|p.2|^N := by rw [mul_pow]; ring

#print axioms interior_detuning_tail_bound

end TailEstimate

end ExtendedHarper
