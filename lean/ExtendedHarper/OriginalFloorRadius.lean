import ExtendedHarper.FloorClosedRegions
import ExtendedHarper.OriginalLatticeFloor
import ExtendedHarper.ReflectionFactors

/-! The value on the spectrum for the original lattice (the paragraph after Theorem
4.1): `𝒰 = log C` with `C = ρ(|r₀|; cd)`, expressed by the three quadratic root radii.
-/

noncomputable section
namespace ExtendedHarper

theorem originalLattice_floor (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (ht : t.east ≠ 0 ∨ t.north ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0) (E : ℝ) :
    let H := hamiltonian α t
    let p := t.southeast*t.northeast
    let C := max (rootRadius t.east p)
      (max (rootRadius t.north p) (rootRadius (t.southeast+t.northeast) p))
    let U := siteLogPotential (siteEnergyMeasure H (hamiltonian_selfAdjoint α t)) E
    (Real.log C : EReal) ≤ U ∧ ((E : ℂ) ∈ spectrum ℂ H → U = (Real.log C : EReal)) := by
  dsimp only
  rw [← restoringC_eq_largest_root_radius]
  have hC := restoringC_pos t ht
  obtain ⟨x,y,hx,hy,_,_,hμ⟩ := restoring_endpoint t
  let u := restoringHops (restoringC t) (restoringD t) x y 1
  have hspec := originalFloor_realSpectrum_eq_of_siteEnergyMeasure_eq α t u (hμ α)
  have hf := restoringFloor_all α hα (restoringC t) (restoringD t) x y hC
    (restoringC_ge_abs t) ((restoringC_add_D t).symm ▸ hx)
    ((restoringC_add_D t).symm ▸ hy) 0 le_rfl E
  change _ ≤ restoringLogPotentialAt α (restoringC t) (restoringD t) x y 0 E ∧ _ at hf
  simp only [restoringLogPotentialAt, restoringLogHamiltonian, Real.exp_zero] at hf
  rw [hμ α]
  exact ⟨hf.1,fun hE => hf.2 (show E ∈ realSpectrum (hamiltonian α u) from hspec ▸ hE)⟩

end ExtendedHarper
