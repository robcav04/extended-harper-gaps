import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Analytic.Constructions
import ExtendedHarper.HarmonicRows
import ExtendedHarper.ReflectionPairs

/-! The finite guarded harmonic matrix of §3.1 (Lemma 3.1, Step 2) and its inverse away
from resonance. Its indices and entries are those of the row waves. -/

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

def guardedIndices (h : ℕ) : Finset ℤ := Finset.Icc (-(h : ℤ)-1) (2*(h : ℤ)+1)

abbrev HarmonicInterior (h : ℕ) :=
  ↥((guardedIndices h).filter (fun i => i ≠ (0 : ℤ) ∧ i ≠ (h : ℤ)))

section Neumann

open Filter Topology
open scoped Matrix.Norms.Operator

end Neumann

open scoped Matrix

def resonantHarmonic (h : ℕ) (i : Fin 2) : ℤ :=
  if i = 0 then 0 else (h : ℤ)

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

section FiniteOrder

open Filter Topology
open scoped Matrix.Norms.Operator BigOperators

end FiniteOrder

section Analytic

end Analytic

section TailEstimate
open Filter Topology
open scoped Matrix.Norms.Operator

end TailEstimate

end ExtendedHarper
