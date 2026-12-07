import ExtendedHarper.QuadrantHeightPrinted
import ExtendedHarper.IrrationalOrdinaryRowGrowth
import ExtendedHarper.GapJointSemicontinuity
import ExtendedHarper.FiniteSquareLimit
import ExtendedHarper.FreeChainMomentum
import ExtendedHarper.GapMaximum

/-! Continuation of an open gap at fixed filling by its positive gap height (Corollary
5.2). -/

noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace ExtendedHarper
set_option maxHeartbeats 1750000

def restoringLogHamiltonian (α C D x y s : ℝ) : PlaneOperator :=
  hamiltonian α (restoringHops C D x y (Real.exp s))

theorem restoringLogHamiltonian_selfAdjoint (α C D x y s : ℝ) :
    IsSelfAdjoint (restoringLogHamiltonian α C D x y s) :=
  hamiltonian_selfAdjoint α _

def restoringLogHeightAt (α C D x y s e : ℝ) : ℝ :=
  gapLogPotential (restoringLogHamiltonian α C D x y s)
    (restoringLogHamiltonian_selfAdjoint α C D x y s) e - Real.log C

def restoringLogPotentialAt (α C D x y s e : ℝ) : EReal :=
  siteLogPotential (siteEnergyMeasure (restoringLogHamiltonian α C D x y s)
    (restoringLogHamiltonian_selfAdjoint α C D x y s)) e

end ExtendedHarper
