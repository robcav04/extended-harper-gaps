import ExtendedHarper.FloorClosedRegions

/-! The printed real scalar identity and zero value of the divided
Lyapunov exponent on the spectrum, including the cut endpoint. -/

noncomputable section
namespace ExtendedHarper

open Set Filter MeasureTheory Topology

/-- On the full restoring segment, the physical site's real logarithmic
kernel is integrable, and its mean is the divided Lyapunov exponent plus
the bond mean. On the spectrum the divided exponent is zero. -/
theorem valueOnSpectrum (α : ℝ) (hα : Irrational α) (C D x y s E : ℝ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    let t := restoringHops C D x y s
    let H := hamiltonian α t
    let ν := siteEnergyMeasure H (hamiltonian_selfAdjoint α t)
    let L := physicalDividedLyapunov α C D x y s (E : ℂ)
    ν {E} = 0 ∧ Integrable (fun e => Real.log |E-e|) ν ∧
      (∫ e, Real.log |E-e| ∂ν) = L + Real.log C ∧ 0 ≤ L ∧
      ((E : ℂ) ∈ spectrum ℂ H → L = 0) := by
  intro t H ν L
  obtain ⟨ha,hi,hidentity⟩ := southeastThouless_real_integral α C D x y s E hC hD hx hs
  refine ⟨ha,hi,hidentity,physicalDividedLyapunov_nonneg α C D x y s E hC hD hx hs,?_⟩
  intro hE
  change E ∈ realSpectrum H at hE
  exact physicalDivided_vanishing_of_closedRegions α hα C D x y s E hC hD hx hy hs hE

end ExtendedHarper

