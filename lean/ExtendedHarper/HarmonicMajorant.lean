import ExtendedHarper.HarmonicSchur

/-! Absolute-entry bounds for the guarded Neumann walks of §3.1. -/

noncomputable section

namespace ExtendedHarper

open scoped Matrix.Norms.Operator NNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Absolute weights for a single step of the guarded inverse. -/
def absoluteHarmonicEntries (A : Matrix I I ℂ) : Matrix I I ℝ :=
  fun i j => ‖A i j‖

theorem norm_absoluteHarmonicEntries (A : Matrix I I ℂ) :
    ‖absoluteHarmonicEntries A‖ = ‖A‖ := by
  have he (z : ℂ) : ‖‖z‖‖₊ = ‖z‖₊ := by
    apply Subtype.ext
    exact Real.norm_of_nonneg (norm_nonneg z)
  have h : ‖absoluteHarmonicEntries A‖₊ = ‖A‖₊ := by
    simp only [Matrix.linfty_opNNNorm_def, absoluteHarmonicEntries, he]
  exact congrArg NNReal.toReal h

/-- Entrywise absolute weights count each walk before any cancellations. -/
theorem norm_harmonic_power_entry_le (A : Matrix I I ℂ) (k : ℕ) (i j : I) :
    ‖(A^k) i j‖ ≤ (absoluteHarmonicEntries A ^ k) i j := by
  induction k generalizing i j with
  | zero => by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ih l j) (norm_nonneg _)

/-- When the manuscript's scaled perturbation has norm below one,
the series still converges after replacing every walk factor by its
absolute value. -/
theorem absolute_harmonic_geometric_summable (A : Matrix I I ℂ) (h : ‖A‖ < 1) :
    Summable (fun k : ℕ => absoluteHarmonicEntries A ^ k) := by
  apply summable_geometric_of_norm_lt_one
  rwa [norm_absoluteHarmonicEntries]

#print axioms absolute_harmonic_geometric_summable

end ExtendedHarper
