import ExtendedHarper.ReflectionPairs
import ExtendedHarper.HarmonicSchur

/-! The forward-path sum before clearing the intermediate detunings.
A skipped site retains exactly one detuning in the numerator. -/

noncomputable section

namespace ExtendedHarper.Reflection

open Finset
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The same tilings can be split at the final step. This form is
convenient when the matrix-power walks are read backward from their terminal
harmonic. -/
theorem tilingWeight_split_last (single double : ℕ → K) (r n : ℕ) :
    tilingWeight single double r (n+2) =
      tilingWeight single double r (n+1) * single (r+n+1) +
        tilingWeight single double r n * double (r+n) := by
  induction n using Nat.twoStepInduction generalizing r with
  | zero => simp [tilingWeight]
  | one =>
    simp only [tilingWeight]
    ring
  | more n ih₀ ih₁ =>
    rw [tilingWeight]
    rw [ih₁ (r+1), ih₀ (r+2)]
    have hr₁ : tilingWeight single double r (n+2+1) =
        single r * tilingWeight single double (r+1) (n+1+1) +
          double r * tilingWeight single double (r+2) (n+1) := by
      rw [show n+2+1 = (n+1)+2 by omega, tilingWeight]
    have hr₀ : tilingWeight single double r (n+2) =
        single r * tilingWeight single double (r+1) (n+1) +
          double r * tilingWeight single double (r+2) n := by rw [tilingWeight]
    rw [hr₁,hr₀]
    simp only [Nat.add_left_comm, Nat.add_comm]
    ring

end ExtendedHarper.Reflection
