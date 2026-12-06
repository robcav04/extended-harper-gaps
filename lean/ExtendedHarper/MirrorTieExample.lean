import ExtendedHarper.MirrorSignTransport

/-! Manuscript §6.1: two tied choices of the restoring axis give the same
plane gap for (2,-2,0,0), but opposite phase-zero row Green signs. -/

noncomputable section
open Set
namespace ExtendedHarper

def mirrorTieSquare : Hoppings := ⟨2,-2,0,0⟩

theorem mirrorTie_mark (θ : ℝ) : mark mirrorTieSquare θ = 4 := by
  norm_num [mirrorTieSquare,mark,magnitude]

private theorem mirrorTie_measures_minus (α : ℝ) :
    siteEnergyMeasure (hamiltonian α mirrorTieSquare) (hamiltonian_selfAdjoint α _) =
      siteEnergyMeasure (hamiltonian α (restoringHops 2 0 0 (-2) 1))
        (hamiltonian_selfAdjoint α _) := by
  apply siteEnergyMeasure_eastward_exchange <;>
    norm_num [mirrorTieSquare,restoringHops]

private theorem mirrorTie_measures_plus (α : ℝ) :
    siteEnergyMeasure (hamiltonian α mirrorTieSquare) (hamiltonian_selfAdjoint α _) =
      siteEnergyMeasure (hamiltonian α (restoringHops 2 0 0 2 1))
        (hamiltonian_selfAdjoint α _) := by
  let u : Hoppings := ⟨0,2,-2,0⟩
  calc
    _ = siteEnergyMeasure (hamiltonian α (transposeHops mirrorTieSquare))
        (hamiltonian_selfAdjoint α _) := siteEnergyMeasure_transposeHops α _
    _ = siteEnergyMeasure (hamiltonian α u) (hamiltonian_selfAdjoint α _) := by
      apply siteEnergyMeasure_eastward_exchange <;> norm_num [u,transposeHops,mirrorTieSquare]
    _ = _ := by
      have h : alternateHops u = restoringHops 2 0 0 2 1 := by
        simp [u,alternateHops,restoringHops]
      simpa only [h] using siteEnergyMeasure_alternateHops α u

private theorem mirrorTie_count_eq (α : ℝ) (t u : Hoppings)
    (h : siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α _) =
      siteEnergyMeasure (hamiltonian α u) (hamiltonian_selfAdjoint α _)) :
    integratedCount (hamiltonian α t) = integratedCount (hamiltonian α u) := by
  funext E
  rw [integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α t),
      integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α u),h]

theorem mirrorTie_amplitude (α : ℝ) (n m : ℤ) (hh : m.natAbs = 1) (y : ℝ) :
    restoringLeadingAmplitude α n m 2 0 0 y = y := by
  simp [restoringLeadingAmplitude,hh,forwardAmplitudeAtEnergy,
    Reflection.forwardWalkWeight,harmonicSingle]

/-- At any filling of order one, the tied rows have precisely the edges
of the original square. The negative-north row has positive Green
sign, and the positive-north row has negative Green sign in this gap. -/
theorem mirrorTie_phaseZero_green_signs (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : m.natAbs = 1) (hN₀ : 0 < (n : ℝ)+m*α) (hN₁ : (n : ℝ)+m*α < 1) :
    let N := (n : ℝ)+m*α
    let H := hamiltonian α mirrorTieSquare
    let Hminus := hamiltonian α (restoringHops 2 0 0 (-2) 1)
    let Hplus := hamiltonian α (restoringHops 2 0 0 2 1)
    leftEdge H N < rightEdge H N ∧
      leftEdge Hminus N = leftEdge H N ∧ rightEdge Hminus N = rightEdge H N ∧
      leftEdge Hplus N = leftEdge H N ∧ rightEdge Hplus N = rightEdge H N ∧
      ∀ E ∈ Ioo (leftEdge H N) (rightEdge H N),
        0 < (restoringMidpointGreen α (restoringHops 2 0 0 (-2) 1) E).re ∧
        (restoringMidpointGreen α (restoringHops 2 0 0 2 1) E).re < 0 := by
  intro N H Hminus Hplus
  have hpos : 0 < m.natAbs := by omega
  have hm := mirrorTie_count_eq α _ _ (mirrorTie_measures_minus α)
  have hp := mirrorTie_count_eq α _ _ (mirrorTie_measures_plus α)
  have hLminus : leftEdge Hminus N = leftEdge H N := by simp only [leftEdge,← hm,H,Hminus]
  have hRminus : rightEdge Hminus N = rightEdge H N := by simp only [rightEdge,← hm,H,Hminus]
  have hLplus : leftEdge Hplus N = leftEdge H N := by simp only [leftEdge,← hp,H,Hplus]
  have hRplus : rightEdge Hplus N = rightEdge H N := by simp only [rightEdge,← hp,H,Hplus]
  have hopen : leftEdge H N < rightEdge H N :=
    gapLaw_opening α hα mirrorTieSquare (n,m) hN₀ hN₁
      (by intro j _; rw [mirrorTie_mark]; norm_num)
  refine ⟨hopen,hLminus,hRminus,hLplus,hRplus,?_⟩
  intro E hE
  have hminus : E ∈ Ioo (leftEdge Hminus N) (rightEdge Hminus N) := by simpa [hLminus,hRminus] using hE
  have hplus : E ∈ Ioo (leftEdge Hplus N) (rightEdge Hplus N) := by simpa [hLplus,hRplus] using hE
  have hmA : restoringLeadingAmplitude α n m 2 0 0 (-2) ≠ 0 := by
    rw [mirrorTie_amplitude α n m hh]; norm_num
  have hpA : restoringLeadingAmplitude α n m 2 0 0 2 ≠ 0 := by
    rw [mirrorTie_amplitude α n m hh]; norm_num
  have hmG := restoringMirrorSign_transport α hα n m hpos 2 0 0 (-2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hN₀ hN₁ hmA (b := 1) (E := E) (by norm_num) le_rfl hminus
  have hpG := restoringMirrorSign_transport α hα n m hpos 2 0 0 2 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hN₀ hN₁ hpA (b := 1) (E := E) (by norm_num) le_rfl hplus
  rw [mirrorTie_amplitude α n m hh] at hmG hpG
  exact ⟨by linarith, by linarith⟩

#print axioms mirrorTie_phaseZero_green_signs
end ExtendedHarper
