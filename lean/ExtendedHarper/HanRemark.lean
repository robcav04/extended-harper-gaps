import ExtendedHarper.GapLawExamples
import ExtendedHarper.JMRegions
import ExtendedHarper.GoldenFlux
import ExtendedHarper.HanCutMirror

/-! Remark 1.2: the explicit closed gap for Han's parameters strictly inside region II
at the golden flux, and the vanishing dual bond at the resonant phase (the dual cut). -/

noncomputable section

namespace ExtendedHarper

def hanCounterexampleHops : Hoppings := ⟨3,1,3/4,1/4⟩

def hanCouplings (t : Hoppings) : EHCouplings :=
  ⟨t.southeast/t.north, t.east/t.north, t.northeast/t.north⟩

open scoped ComplexConjugate

/-- Dividing the physical eastward row by the nonzero north hopping gives
the normalized Han couplings, with the diagonal entries divided as well. -/
theorem han_eastward_normalization (α : ℝ) (t : Hoppings)
    (hb : t.north ≠ 0) (φ : AddCircle PhasePeriod) :
    let c := hanCouplings t
    eastwardJacobiOperator α ⟨c.axis,1,c.leftDiagonal,c.rightDiagonal⟩ φ =
      ((t.north⁻¹ : ℝ) : ℂ) • eastwardJacobiOperator α t φ := by
  dsimp only
  let u : Hoppings := ⟨t.east/t.north,1,t.southeast/t.north,t.northeast/t.north⟩
  have he (j : ℤ) : eastwardSiteEnergy α u φ j =
      t.north⁻¹ * eastwardSiteEnergy α t φ j := by
    unfold eastwardSiteEnergy u
    field_simp
  have hz (j : ℤ) : eastwardBond α u φ j =
      ((t.north⁻¹ : ℝ) : ℂ) * eastwardBond α t φ j := by
    unfold eastwardBond u
    push_cast
    ring
  change eastwardJacobiOperator α u φ = _
  apply ContinuousLinearMap.ext
  intro f
  ext j
  simp only [ContinuousLinearMap.smul_apply, eastwardJacobiOperator_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, jacobiRowAction, he, hz, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

def hanDual (c : EHCouplings) : EHCouplings :=
  ⟨c.rightDiagonal/c.axis, 1/c.axis, c.leftDiagonal/c.axis⟩

def hanOpenII (c : EHCouplings) : Prop :=
  0 < max (c.leftDiagonal+c.rightDiagonal) 1 ∧
    max (c.leftDiagonal+c.rightDiagonal) 1 < c.axis

theorem han_example_parameters :
    hanCouplings hanCounterexampleHops = ⟨3/4,3,1/4⟩ ∧
    (hanOpenII (hanCouplings hanCounterexampleHops)) ∧
    hanDual (hanCouplings hanCounterexampleHops) =
      ⟨1/12,1/3,1/4⟩ := by
  norm_num [hanCouplings, hanCounterexampleHops, hanOpenII,
    hanDual, max_def]

theorem han_mark_pi : mark hanCounterexampleHops Real.pi = 0 := by
  unfold hanCounterexampleHops mark magnitude
  norm_num [max_def,Real.cos_pi,Real.sin_pi]

/-- In fact the example closes the stated gap for every admissible
irrational flux, not only for the specified golden flux. -/
theorem han_example_gap (α : ℝ) (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) :
    let H := hamiltonian α hanCounterexampleHops
    leftEdge H α = rightEdge H α := by
  let t := hanCounterexampleHops
  have hA : filling α (0,1) = α := by simp [filling]
  have hA0 : 0 < filling α (0,1) := by rwa [hA]
  have hA1 : filling α (0,1) < 1 := by rwa [hA]
  have hc : leftEdge (hamiltonian α t) (filling α (0,1)) =
      rightEdge (hamiltonian α t) (filling α (0,1)) := by
    apply le_antisymm (leftEdge_le_rightEdge (hamiltonian α t)
      (hamiltonian_selfAdjoint α t) hA0 hA1)
    apply le_of_not_gt
    intro hg
    have hz := ((extendedHarper_theorem_1_1 α hα t).1
      (0,1) hA0 hA1).1 hg 0 (by decide)
    apply hz
    rw [show markAngle α (0,1) 0 = Real.pi by norm_num [markAngle]]
    exact han_mark_pi
  simpa only [hA] using hc

theorem han_golden_gap :
    let α := goldenFlux
    let H := hamiltonian α hanCounterexampleHops
    leftEdge H α = rightEdge H α := by
  exact han_example_gap goldenFlux goldenFlux_properties.1
    goldenFlux_properties.2.1 goldenFlux_properties.2.2

def hanDualHops : Hoppings :=
  let c := hanDual (hanCouplings hanCounterexampleHops)
  ⟨c.axis, 1, c.leftDiagonal, c.rightDiagonal⟩

/-- At the indicated midpoint the physical dual right bond between sites
zero and one vanishes. -/
theorem han_dual_cut (α : ℝ) :
    eastwardBond α hanDualHops
      ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod) 0 = 0 := by
  rw [eastwardBond_at_angle]
  have hp : ((Real.pi-Real.pi*α : ℝ) : ℂ) + 2 * ((0 : ℤ) : ℂ) *
      (Real.pi : ℂ) * (α : ℂ) + (Real.pi : ℂ) * (α : ℂ) = (Real.pi : ℂ) := by
    push_cast
    ring
  rw [hp, show -Complex.I*(Real.pi : ℂ) = -((Real.pi : ℂ)*Complex.I) by ring,
    show Complex.I*(Real.pi : ℂ) = (Real.pi : ℂ)*Complex.I by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num [hanDualHops, hanDual, hanCouplings,
    hanCounterexampleHops]

/-- Each half-row is independent of the other across the vanished bond,
including when the two halves solve the same energy equation. -/
theorem han_dual_halves_independent (α : ℝ) (z u : ℤ → ℂ) (j : ℤ) :
    let t := hanDualHops
    let φ : AddCircle PhasePeriod := ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod)
    ((j ≤ 0 ∧ ∀ l ≤ 0, z l = u l) ∨ (1 ≤ j ∧ ∀ l ≥ 1, z l = u l)) →
      jacobiRowAction α t φ z j = jacobiRowAction α t φ u j := by
  intro t φ hj
  have hc : eastwardBond α t φ 0 = 0 := han_dual_cut α
  rcases hj with ⟨hj,he⟩ | ⟨hj,he⟩
  · obtain hh | hh := lt_or_eq_of_le hj
    · unfold jacobiRowAction
      rw [he j hj, he (j-1) (by omega), he (j+1) (by omega)]
    · subst j
      unfold jacobiRowAction
      rw [hc, he 0 le_rfl, he (0-1) (by omega)]
      simp
  · obtain hh | hh := eq_or_lt_of_le hj
    · subst j
      unfold jacobiRowAction
      rw [show (1:ℤ)-1=0 by decide, hc, he 1 le_rfl, he (1+1) (by omega)]
      simp
    · unfold jacobiRowAction
      rw [he j hj, he (j-1) (by omega), he (j+1) (by omega)]

/-- The normalized dual row has a resonant cut and a reflected
independent square-summable partner for any nonzero left-half eigenvector. -/
theorem han_dual_resonant_partner (α : ℝ) :
    let φ : AddCircle PhasePeriod := ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod)
    let J := eastwardJacobiOperator α hanDualHops φ
    (∃ k n : ℤ, 2*((Real.pi-Real.pi*α)/(2*Real.pi)) = (k : ℝ)*α+(n : ℝ)) ∧
    eastwardBond α hanDualHops φ 0 = 0 ∧
    ∀ (E : ℂ) (f : Row), f ≠ 0 → (∀ j : ℤ, 1 ≤ j → f j = 0) → J f = E • f →
      ∃ g : Row, J g = E • g ∧ ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 := by
  exact ⟨cutPhase_resonant α, han_dual_cut α,
    fun E f hf hl hE => cut_two_independent_at_same_energy
      α hanDualHops E f hf hl hE⟩

end ExtendedHarper

