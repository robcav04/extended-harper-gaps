import ExtendedHarper.Statement
import ExtendedHarper.IrrationalReflection

/-! The test polynomial (1.1) of Theorem 1.1 in its squared-modulus form. Each of the
three choices removes one occurrence of a largest entry, also when entries tie. -/

noncomputable section

namespace ExtendedHarper

inductive MarkAxis where
  | east | north | diagonal

def markEntries (t : Hoppings) : MarkAxis → ℝ × ℝ × ℝ
  | .east => (t.east, t.north, t.southeast + t.northeast)
  | .north => (t.north, t.east, t.southeast + t.northeast)
  | .diagonal => (t.southeast + t.northeast, t.east, t.north)

/-- `η = sgn(r₀)`, with `η = 1` when `r₀ = 0` (Theorem 1.1). -/
def markSign (r : ℝ) : ℝ := if r < 0 then -1 else 1

def gapTestPolynomial (t : Hoppings) (axis : MarkAxis) (θ : ℝ) : ℝ :=
  let (r, r₁, r₂) := markEntries t axis
  ‖(r₁ : ℂ) + ((markSign r * r₂ : ℝ) : ℂ) * Reflection.phase θ‖ ^ 2 -
    4 * t.southeast * t.northeast * (Real.sin θ) ^ 2

theorem gapTestPolynomial_norm_sq (a b θ : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Reflection.phase θ‖ ^ 2 =
      a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ := by
  rw [Complex.sq_norm]
  have hp : Reflection.phase θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simp only [Reflection.phase, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hp, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination b ^ 2 * Real.sin_sq_add_cos_sq θ

private theorem markSign_sq (r : ℝ) : markSign r ^ 2 = 1 := by
  by_cases h : r < 0 <;> simp [markSign, h]

private theorem markSign_mul_abs (r : ℝ) : markSign r * |r| = r := by
  by_cases h : r < 0
  · simp [markSign, h, abs_of_neg h]
  · simp [markSign, h, abs_of_nonneg (le_of_not_gt h)]

theorem exists_maximalMarkAxis (t : Hoppings) :
    ∃ axis, |(markEntries t axis).1| = magnitude t := by
  unfold magnitude
  rcases le_total |t.east| (max |t.north| |t.southeast + t.northeast|) with h | h
  · rw [max_eq_right h]
    rcases le_total |t.north| |t.southeast + t.northeast| with hk | hk
    · exact ⟨.diagonal, (max_eq_right hk).symm⟩
    · exact ⟨.north, (max_eq_left hk).symm⟩
  · exact ⟨.east, (max_eq_left h).symm⟩

/-- This identity applies to every permissible choice, once and for all. -/
theorem gapTestPolynomial_eq_mark (t : Hoppings) (axis : MarkAxis) (θ : ℝ)
    (hmax : |(markEntries t axis).1| = magnitude t) :
    gapTestPolynomial t axis θ = mark t θ := by
  let r := (markEntries t axis).1
  let a := (markEntries t axis).2.1
  let b := (markEntries t axis).2.2
  have hab : r ^ 2 + a ^ 2 + b ^ 2 =
      t.east ^ 2 + t.north ^ 2 + (t.southeast + t.northeast) ^ 2 := by
    cases axis <;> dsimp [r, a, b, markEntries] <;> ring
  have hp : r * a * b = t.east * t.north * (t.southeast + t.northeast) := by
    cases axis <;> dsimp [r, a, b, markEntries] <;> ring
  have hr : r ^ 2 = magnitude t ^ 2 := by
    rw [← hmax, sq_abs]
  have hquot : r * a * b / magnitude t = markSign r * a * b := by
    by_cases h : magnitude t = 0
    · have he : |t.east| = 0 :=
        le_antisymm ((le_max_left _ _).trans_eq h) (abs_nonneg _)
      have hn : |t.north| = 0 := le_antisymm
        (((le_max_left _ _).trans (le_max_right |t.east| _)).trans_eq h) (abs_nonneg _)
      have hd : |t.southeast + t.northeast| = 0 := le_antisymm
        (((le_max_right _ _).trans (le_max_right |t.east| _)).trans_eq h) (abs_nonneg _)
      have he' := abs_eq_zero.mp he
      have hn' := abs_eq_zero.mp hn
      have hd' := abs_eq_zero.mp hd
      cases axis <;> simp [h, a, b, markEntries, he', hn', hd']
    · apply (div_eq_iff h).2
      rw [← hmax]
      change r * a * b = markSign r * a * b * |r|
      linear_combination -(a*b) * markSign_mul_abs r
  change ‖(a : ℂ) + ((markSign r * b : ℝ) : ℂ) * Reflection.phase θ‖ ^ 2 -
      4 * t.southeast * t.northeast * (Real.sin θ) ^ 2 = mark t θ
  rw [gapTestPolynomial_norm_sq, mul_pow, markSign_sq, one_mul, mark, ← hp, hquot]
  linear_combination hab - hr

theorem gapTestPolynomial_eq_of_tie (t : Hoppings) {axis₁ axis₂ : MarkAxis} (θ : ℝ)
    (h₁ : |(markEntries t axis₁).1| = magnitude t)
    (h₂ : |(markEntries t axis₂).1| = magnitude t) :
    gapTestPolynomial t axis₁ θ = gapTestPolynomial t axis₂ θ :=
  (gapTestPolynomial_eq_mark t axis₁ θ h₁).trans (gapTestPolynomial_eq_mark t axis₂ θ h₂).symm

/-- Theorem 1.1 as printed: for every choice of a largest entry `r₀` (including ties),
the gap at filling `N` is open if and only if the test polynomial (1.1) is nonzero at
every midpoint angle (1.2), and every bounded gap is the gap of exactly one label. -/
def GapTest : Prop :=
  ∀ (α : ℝ), Irrational α → ∀ (t : Hoppings),
    let H := hamiltonian α t
    (∀ (axis : MarkAxis), |(markEntries t axis).1| = magnitude t →
      ∀ (label : ℤ × ℤ), 0 < filling α label → filling α label < 1 →
        (leftEdge H (filling α label) < rightEdge H (filling α label) ↔
          ∀ j < label.2.natAbs, gapTestPolynomial t axis (markAngle α label j) ≠ 0)) ∧
    (∀ l r, BoundedGap H l r →
      ∃! label : ℤ × ℤ, 0 < filling α label ∧ filling α label < 1 ∧
        l = leftEdge H (filling α label) ∧ r = rightEdge H (filling α label))

theorem gapTest_iff_gapLaw : GapTest ↔ GapLaw := by
  constructor
  · intro h α hα t
    obtain ⟨axis, haxis⟩ := exists_maximalMarkAxis t
    refine ⟨?_, (h α hα t).2⟩
    intro label h₀ h₁
    simpa only [gapTestPolynomial_eq_mark t axis _ haxis] using (h α hα t).1 axis haxis label h₀ h₁
  · intro h α hα t
    refine ⟨?_, (h α hα t).2⟩
    intro axis haxis label h₀ h₁
    simpa only [gapTestPolynomial_eq_mark t axis _ haxis] using (h α hα t).1 label h₀ h₁

end ExtendedHarper
