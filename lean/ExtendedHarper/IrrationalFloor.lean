import ExtendedHarper.IrrationalFloorLimit
import ExtendedHarper.ShiftedPositiveLyapunov

/-! The irrational half of the physical spectral floor, with the manuscript's
joint-continuity input discharged by the checked shifted argument. -/

noncomputable section
namespace ExtendedHarper
open Set

theorem irrationalPlane_floor {α C D x y s : ℝ} (hα : Irrational α)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Icc 0 1)
    (E : ℝ) :
    let t := restoringHops C D x y s
    let H := hamiltonian α t
    let U := siteLogPotential (siteEnergyMeasure H (hamiltonian_selfAdjoint α t)) E
    (Real.log C : EReal) ≤ U ∧ ((E : ℂ) ∈ spectrum ℂ H → U = (Real.log C : EReal)) :=
  irrationalPlane_floor_reduction hα hC hD hx hy hs
    (fun z => continuousAt_undividedLyapunov_irrational hC D x y s (α,z) hα) E

#print axioms irrationalPlane_floor
end ExtendedHarper
