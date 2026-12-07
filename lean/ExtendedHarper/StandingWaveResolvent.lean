import ExtendedHarper.ExponentialSchur

/-! The inverse on the full row from spliced approximate Green columns and a Schur-small
error. -/

noncomputable section

namespace ExtendedHarper

open scoped ENNReal

def rowEnergyOperator (α : ℝ) (t : Hoppings) (E : ℝ) : RowOperator :=
  algebraMap ℝ RowOperator E - diagonalJacobiOperator α t 0

end ExtendedHarper
