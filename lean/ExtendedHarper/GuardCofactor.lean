import ExtendedHarper.EffectivePair

/-! The resonant sites separate the full guard into three blocks.
Only the middle block can contribute to the off-diagonal Schur entry. -/

noncomputable section
namespace ExtendedHarper
open Finset
open scoped BigOperators Matrix

/-- The middle component is indexed in order by 1,…,h−1. -/
def guardMiddle (h : ℕ) (i : Fin (h-1)) : HarmonicInterior h :=
  ⟨1 + (i.val : ℤ), by
    have hi := i.isLt
    simp only [Finset.mem_filter, guardedIndices, Finset.mem_Icc]
    omega⟩

private theorem guardMiddle_injective (h : ℕ) :
    Function.Injective (guardMiddle h) := by
  intro i j hij
  have he := congrArg Subtype.val hij
  apply Fin.ext
  change 1 + (i.val : ℤ) = 1 + (j.val : ℤ) at he
  omega

theorem guardMiddle_detuning (α C y s t : ℝ) (R : ℤ)
    (h : ℕ) (u v : ℂ) (E : ℝ) :
    (guardDetuning α C y s t R h u v E).submatrix
      (guardMiddle h) (guardMiddle h) =
    interiorDetMatrix α C y s t R 1 h (h-1) u v E := by
  ext i j
  have heq : (guardMiddle h i = guardMiddle h j) ↔ i = j :=
    (guardMiddle_injective h).eq_iff
  simp only [Matrix.submatrix_apply, guardDetuning, interiorDetMatrix,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply, heq,
    finitePath_entry]
  rfl

end ExtendedHarper
