import Mathlib.Analysis.Convex.Continuous
import ExtendedHarper.StripAnalyticEnergy
import ExtendedHarper.TransferHilbertEnergy
import ExtendedHarper.ShiftedJacobiGrowth
import ExtendedHarper.HorizontalSubmean
import ExtendedHarper.PeriodicPhysicalBloch
import ExtendedHarper.RationalBlochLog
import ExtendedHarper.PeriodRadiusContinuity
import ExtendedHarper.RationalPotentialUpper
import ExtendedHarper.ConvexShiftDerivativeBridge
import ExtendedHarper.UndividedTransfer

/-! A smooth subharmonic representative of the finite-scale,
determinant-normalized growth in the noncut strip. It differs from the
operator log norm by a controlled O(1/n) term. -/

noncomputable section
namespace ExtendedHarper
open Set MeasureTheory Topology
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

def determinantNormalizedLog (A : TransferMatrix) (n : ℕ) : ℝ :=
  (Real.log ‖A‖-Real.log ‖A.det‖/2) / n

def determinantNormalizedHilbertLog (A : TransferMatrix) (n : ℕ) : ℝ :=
  (Real.log ‖transferHilbert A‖-Real.log ‖A.det‖/2) / n

theorem determinantNormalizedHilbert_error {A : TransferMatrix} (hA : A ≠ 0) {n : ℕ}
    (hn : 0 < n) :
    |determinantNormalizedHilbertLog A n-determinantNormalizedLog A n| ≤ Real.log 4/n := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold determinantNormalizedHilbertLog determinantNormalizedLog
  rw [← sub_div,abs_div,abs_of_pos hnR]
  exact div_le_div_of_nonneg_right (by simpa only [sub_sub_sub_cancel_right]
    using transferHilbert_log_norm_error hA) hnR.le

end ExtendedHarper
