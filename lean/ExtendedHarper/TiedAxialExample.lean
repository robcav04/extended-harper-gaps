import ExtendedHarper.MainTheorem

/-! The printed `(2,-2,0,0)` tie: selecting the other axial mark
preserves the physical gap but reverses the centre Green sign. -/

noncomputable section
namespace ExtendedHarper
open Set MeasureTheory

def tiedAxial : Hoppings := ⟨2,-2,0,0⟩

theorem tiedAxial_parameters (s θ : ℝ) :
    |(markEntries tiedAxial .east).1| = magnitude tiedAxial ∧
    |(markEntries tiedAxial .north).1| = magnitude tiedAxial ∧
    restoringC tiedAxial = 2 ∧ restoringD tiedAxial = 0 ∧
    chosenAxials tiedAxial .east = (0,-2) ∧
    chosenAxials tiedAxial .north = (0,2) ∧
    chosenRestoringHops tiedAxial .east s = restoringHops 2 0 0 (-2) s ∧
    chosenRestoringHops tiedAxial .north s = restoringHops 2 0 0 2 s ∧
    gapTestPolynomial tiedAxial .east θ = 4 ∧
    gapTestPolynomial tiedAxial .north θ = 4 := by
  have hmag : magnitude tiedAxial = 2 := by
    norm_num [magnitude,tiedAxial,max_def]
  have hC : restoringC tiedAxial = 2 := by
    unfold restoringC
    rw [hmag]
    norm_num [tiedAxial]
  have hD : restoringD tiedAxial = 0 := by
    have h := restoringC_add_D tiedAxial
    rw [hC,hmag] at h
    linarith
  have hmarkE : gapTestPolynomial tiedAxial .east θ = 4 := by
    unfold gapTestPolynomial
    rw [show markEntries tiedAxial .east = (2,-2,0) by simp [markEntries,tiedAxial]]
    dsimp only
    rw [gapTestPolynomial_norm_sq]
    norm_num [tiedAxial]
  have hmarkN : gapTestPolynomial tiedAxial .north θ = 4 := by
    unfold gapTestPolynomial
    rw [show markEntries tiedAxial .north = (-2,2,0) by simp [markEntries,tiedAxial]]
    dsimp only
    rw [gapTestPolynomial_norm_sq]
    norm_num [tiedAxial]
  refine ⟨?_,?_,hC,hD,?_,?_,?_,?_,hmarkE,hmarkN⟩
  · rw [hmag]
    norm_num [markEntries,tiedAxial]
  · rw [hmag]
    norm_num [markEntries,tiedAxial]
  · simp [chosenAxials,tiedAxial]
  · simp [chosenAxials,tiedAxial]
  · unfold chosenRestoringHops
    rw [hC,hD]
    simp [chosenAxials,tiedAxial]
  · unfold chosenRestoringHops
    rw [hC,hD]
    simp [chosenAxials,tiedAxial]

private theorem tiedAxial_amplitude (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hm : m.natAbs = 1) (y : ℝ) :
    leadingAmplitude α n m 2 0 0 y = y := by
  have hh : 0 < m.natAbs := hm ▸ Nat.zero_lt_one
  have h := (leadingReflectionCoefficient α hα n m hh 2 0 0 y
    (by norm_num) 0 0 (by norm_num) (by norm_num)).1
  simp [hm,Reflection.markFactor] at h
  exact_mod_cast h

/-- Either maximal marking gives the same open gap, but the two
phase-zero Jacobi site resolvents are strictly positive and strictly
negative, respectively, throughout that very interval. -/
theorem tiedAxial_opposite_centre_sign (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hm : m.natAbs = 1)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1) :
    let N := (n : ℝ)+(m : ℝ)*α
    let t := tiedAxial
    let tE := chosenRestoringHops t .east 1
    let tN := chosenRestoringHops t .north 1
    let H := hamiltonian α t
    let HE := hamiltonian α tE
    let HN := hamiltonian α tN
    leftEdge H N = leftEdge HE N ∧ rightEdge H N = rightEdge HE N ∧
    leftEdge H N = leftEdge HN N ∧ rightEdge H N = rightEdge HN N ∧
    leftEdge H N < rightEdge H N ∧
    leadingAmplitude α n m 2 0 0 (-2) = -2 ∧
    leadingAmplitude α n m 2 0 0 2 = 2 ∧
    ∀ E ∈ Ioo (leftEdge H N) (rightEdge H N),
      0 < (restoringMidpointGreen α tE E).re ∧ (restoringMidpointGreen α tN E).re < 0 := by
  intro N t tE tN H HE HN
  have hh : 0 < m.natAbs := hm ▸ Nat.zero_lt_one
  obtain ⟨hE,hN,_,_,_,_,hEt,hNt,_,_⟩ := tiedAxial_parameters 1 0
  have hcount (axis : MarkAxis) (haxis : |(markEntries t axis).1| = magnitude t) :
      integratedCount H = integratedCount (hamiltonian α (chosenRestoringHops t axis 1)) := by
    funext u
    rw [integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α t),
      integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α _),
      chosenRestoringPath_siteMeasure t axis haxis α]
  have hEL : leftEdge H N = leftEdge HE N := by simp only [HE,tE,leftEdge,hcount .east hE]
  have hER : rightEdge H N = rightEdge HE N := by simp only [HE,tE,rightEdge,hcount .east hE]
  have hNL : leftEdge H N = leftEdge HN N := by simp only [HN,tN,leftEdge,hcount .north hN]
  have hNR : rightEdge H N = rightEdge HN N := by simp only [HN,tN,rightEdge,hcount .north hN]
  have hopen : leftEdge H N < rightEdge H N := by
    apply ((extendedHarper_gap_test α hα t).1 .east hE (n,m) hN₀ hN₁).2
    intro j _
    obtain ⟨_,_,_,_,_,_,_,_,he,_⟩ :=
      tiedAxial_parameters 1 (markAngle α (n,m) j)
    rw [he]
    norm_num
  have haE := tiedAxial_amplitude α hα n m hm (-2)
  have haN := tiedAxial_amplitude α hα n m hm 2
  refine ⟨hEL,hER,hNL,hNR,hopen,haE,haN,?_⟩
  intro u hu
  have huE : u ∈ Ioo (leftEdge HE N) (rightEdge HE N) := by rwa [← hEL,← hER]
  have huN : u ∈ Ioo (leftEdge HN N) (rightEdge HN N) := by rwa [← hNL,← hNR]
  change tE = restoringHops 2 0 0 (-2) 1 at hEt
  change tN = restoringHops 2 0 0 2 1 at hNt
  have hneg := restoringMirrorSign α hα n m hh 2 0 0 (-2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hN₀ hN₁ (by rw [haE]; norm_num) u (by simpa only [HE,hEt] using huE)
  have hpos := restoringMirrorSign α hα n m hh 2 0 0 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hN₀ hN₁ (by rw [haN]; norm_num) u (by simpa only [HN,hNt] using huN)
  change leadingAmplitude α n m 2 0 0 (-2) *
    (restoringMidpointGreen α (restoringHops 2 0 0 (-2) 1) u).re < 0 at hneg
  change leadingAmplitude α n m 2 0 0 2 *
    (restoringMidpointGreen α (restoringHops 2 0 0 2 1) u).re < 0 at hpos
  rw [haE,← hEt] at hneg
  rw [haN,← hNt] at hpos
  exact ⟨by linarith,by linarith⟩

end ExtendedHarper
