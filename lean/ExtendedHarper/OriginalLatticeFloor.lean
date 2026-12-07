import ExtendedHarper.FluxSiteContinuity
import ExtendedHarper.PeriodicPhysicalBloch
import ExtendedHarper.RationalBlochLog
import ExtendedHarper.PeriodRadiusContinuity
import ExtendedHarper.RationalPotentialUpper
import ExtendedHarper.RationalPotentialLowerReal
import ExtendedHarper.RationalPotentialUpperReal
import ExtendedHarper.RationalFluxApproximation
import ExtendedHarper.Covariance
import ExtendedHarper.AvalancheInductionChain
import ExtendedHarper.AvalancheGapBridge
import ExtendedHarper.AvalancheRationalTerminal
import ExtendedHarper.ScaleContinuedFraction
import ExtendedHarper.AvalancheScaleSeed
import ExtendedHarper.AnalyticDetDoubleCover
import ExtendedHarper.AnalyticDetSquareRoot
import ExtendedHarper.AnalyticDetSquareRootCocycle
import ExtendedHarper.UndividedTransfer
import ExtendedHarper.ShiftedAvalancheStep
import ExtendedHarper.CocycleNormalizedExponent
import ExtendedHarper.AnalyticJointLyapunovContinuity
import ExtendedHarper.RestoringSymmetries

/-! Transfer of the value on the spectrum from the restoring path back to the original
lattice (the paragraph after Theorem 4.1). In the degenerate case the vertical logarithm
attains minus infinity at the atom. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace ExtendedHarper

local instance : Nontrivial PlaneOperator := ⟨⟨0,1,by
  intro he
  have hu := congrArg (fun A : PlaneOperator => A (lp.single 2 (0 : Site) 1) 0) he
  simp only [zero_apply,one_apply_eq_self,lp.coeFn_zero,Pi.zero_apply,lp.single_apply_self] at hu
  exact zero_ne_one hu⟩⟩

private theorem originalFloor_spectrum_transfer (α : ℝ) (t u : Hoppings)
    (hμ : siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (hamiltonian α u) (hamiltonian_selfAdjoint α u)) :
    realSpectrum (hamiltonian α t) ⊆ realSpectrum (hamiltonian α u) := by
  intro E hE hnot
  have hclosed : IsClosed (realSpectrum (hamiltonian α u)) :=
    (spectrum.isClosed _).preimage Complex.continuous_ofReal
  have hcomp : E ∈ (realSpectrum (hamiltonian α u))ᶜ := fun he => he hnot
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl E hcomp
  have hpos := siteEnergyMeasure_Ioo_pos α t E (E-δ) (E+δ)
    (by linarith) (by linarith) hE
  rw [hμ, siteEnergyMeasure, Measure.map_apply continuous_subtype_val.measurable measurableSet_Ioo] at hpos
  have hempty : Subtype.val ⁻¹' Ioo (E-δ) (E+δ) =
      (∅ : Set (spectrum ℝ (hamiltonian α u))) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    change E-δ < (e : ℝ) ∧ (e : ℝ) < E+δ at he
    apply hsub (Metric.mem_ball.mpr _)
    · rw [realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint α u)]
      exact e.property
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [he.1,he.2]
  rw [hempty,measure_empty] at hpos
  exact (lt_irrefl (0 : ENNReal)) hpos

theorem originalFloor_realSpectrum_eq_of_siteEnergyMeasure_eq (α : ℝ) (t u : Hoppings)
    (hμ : siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (hamiltonian α u) (hamiltonian_selfAdjoint α u)) :
    realSpectrum (hamiltonian α t) = realSpectrum (hamiltonian α u) :=
  Set.Subset.antisymm (originalFloor_spectrum_transfer α t u hμ)
    (originalFloor_spectrum_transfer α u t hμ.symm)

/-- The site spectral probability at the zero operator is exactly the atom at 0. -/
theorem originalFloor_zero_siteEnergyMeasure (hH : IsSelfAdjoint (0 : PlaneOperator)) :
    siteEnergyMeasure 0 hH = Measure.dirac (0 : ℝ) := by
  ext s hs
  rw [siteEnergyMeasure,Measure.map_apply continuous_subtype_val.measurable hs,Measure.dirac_apply' _ hs]
  have hz (e : spectrum ℝ (0 : PlaneOperator)) : (e : ℝ) = 0 := by
    simpa only [spectrum.zero_eq, mem_singleton_iff] using e.property
  by_cases h : (0 : ℝ) ∈ s
  · have hh : Subtype.val ⁻¹' s = (Set.univ : Set (spectrum ℝ (0 : PlaneOperator))) := by
      ext e
      simp [hz e,h]
    simp [hh,h]
  · have hh : Subtype.val ⁻¹' s = (∅ : Set (spectrum ℝ (0 : PlaneOperator))) := by
      ext e
      simp [hz e,h]
    simp [hh,h]

end ExtendedHarper
