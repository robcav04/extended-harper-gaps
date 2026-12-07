import ExtendedHarper.RationalAxialBounds

/-! The on-band estimate of Proposition A.5 for the determinant: bound the eight winding
terms, bound the central term by a band zero, and add. -/

noncomputable section
namespace ExtendedHarper

private theorem wholeWindingPowers_sum {A : Type*} [AddCommMonoid A] (q : ℕ) (hq : 0 < q)
    (f : ℤ → A) :
    (∑ i ∈ wholeWindingPowers q, f i) = f (-(q : ℤ))+f 0+f (q : ℤ) := by
  have hq' : (0 : ℤ) < (q : ℤ) := by positivity
  have h₁ : -(q : ℤ) ∉ ({0,(q : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have h₂ : (0 : ℤ) ∉ ({(q : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [wholeWindingPowers,Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_singleton,add_assoc]

/-- The corner opposite the southeast winding has the same maximal modulus. -/
theorem windingCoefficient_northwest_norm (p : ℤ) (q : ℕ) (hq : 0 < q)
    {C D x y s : ℝ} (hC : 0 < C) (z : ℂ) :
    ‖windingCoefficient p q hq (restoringHops C D x y s) z (-(q : ℤ)) (q : ℤ)‖ = C^q := by
  simpa [windingDisplacement,restoringHops,abs_of_pos hC] using
    windingCoefficient_corner_norm p q hq (restoringHops C D x y s) z (0,2)
      (by decide) (by decide)

/-- The eight energy-independent Chambers winding terms. -/
def rationalChambersWrapSum (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (θ φ : ℝ) : ℂ :=
  ∑ u ∈ wholeWindingPowers q, ∑ v ∈ wholeWindingPowers q,
    if u = 0 ∧ v = 0 then 0 else
      windingCoefficient p q hq t 0 u v * Reflection.phase ((u : ℝ)*θ+(v : ℝ)*φ)

theorem rationalChambersWrapSum_norm_le (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (θ φ : ℝ) :
    ‖rationalChambersWrapSum p q hq (restoringHops C D x y s) θ φ‖ ≤ 12*C^q := by
  let t := restoringHops C D x y s
  let χ (u v : ℤ) := windingCoefficient p q hq t 0 u v
  let d (u v : ℤ) := if u = 0 ∧ v = 0 then 0 else
    χ u v * Reflection.phase ((u : ℝ)*θ+(v : ℝ)*φ)
  have hb (u v : ℤ) : ‖d u v‖ ≤ ‖χ u v‖ := by
    unfold d
    split_ifs
    · simpa only [norm_zero] using norm_nonneg (χ u v)
    · rw [norm_mul,phase_norm,mul_one]

  have h₁ : ‖χ (-(q : ℤ)) (-(q : ℤ))‖ ≤ C^q := by
    simpa [χ,t,windingDisplacement] using
      windingCoefficient_corner_bound p q hq (x := x) (y := y) hC hD hs 0
        (0,0) (by decide) (by decide)
  have h₂ : ‖χ (-(q : ℤ)) 0‖ ≤ 2*C^q :=
    by simpa [χ,t] using windingCoefficient_west_bound p q hq hpq hC hD hx hs 0
  have h₃ : ‖χ (-(q : ℤ)) (q : ℤ)‖ ≤ C^q :=
    (windingCoefficient_northwest_norm p q hq hC 0).le
  have h₄ : ‖χ 0 (-(q : ℤ))‖ ≤ 2*C^q :=
    by simpa [χ,t] using windingCoefficient_south_bound p q hq hpq hC hD hy hs 0
  have h₅ : d 0 0 = 0 := by simp [d]
  have h₆ : ‖χ 0 (q : ℤ)‖ ≤ 2*C^q :=
    by simpa [χ,t] using windingCoefficient_north_bound p q hq hpq hC hD hy hs 0
  have h₇ : ‖χ (q : ℤ) (-(q : ℤ))‖ ≤ C^q := by
    rw [show χ (q : ℤ) (-(q : ℤ)) =
      windingCoefficient p q hq (restoringHops C D x y s) 0 (q : ℤ) (-(q : ℤ)) from rfl,
      windingCoefficient_southeast_norm p q hq hC]
  have h₈ : ‖χ (q : ℤ) 0‖ ≤ 2*C^q :=
    by simpa [χ,t] using windingCoefficient_east_bound p q hq hpq hC hD hx hs 0
  have h₉ : ‖χ (q : ℤ) (q : ℤ)‖ ≤ C^q := by
    simpa [χ,t,windingDisplacement] using
      windingCoefficient_corner_bound p q hq (x := x) (y := y) hC hD hs 0
        (2,2) (by decide) (by decide)
  change ‖∑ u ∈ wholeWindingPowers q, ∑ v ∈ wholeWindingPowers q, d u v‖ ≤ _
  calc
    _ ≤ ∑ u ∈ wholeWindingPowers q, ∑ v ∈ wholeWindingPowers q, ‖d u v‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      simp only [wholeWindingPowers_sum q hq,h₅,norm_zero,add_zero]
      linarith [hb (-(q : ℤ)) (-(q : ℤ)),hb (-(q : ℤ)) 0,hb (-(q : ℤ)) (q : ℤ),
        hb 0 (-(q : ℤ)),hb 0 (q : ℤ),hb (q : ℤ) (-(q : ℤ)),hb (q : ℤ) 0,hb (q : ℤ) (q : ℤ)]

theorem rationalChambersCentral_norm_le_on_block_zero (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (E θ₀ φ₀ : ℝ)
    (hzero : rationalCharacteristic p q hq θ₀ φ₀ (restoringHops C D x y s) (E : ℂ) = 0) :
    ‖windingCoefficient p q hq (restoringHops C D x y s) (E : ℂ) 0 0‖ ≤ 12*C^q := by
  have he : windingCoefficient p q hq (restoringHops C D x y s) (E : ℂ) 0 0 +
      rationalChambersWrapSum p q hq (restoringHops C D x y s) θ₀ φ₀ = 0 :=
    (rationalCharacteristic_central_add_wraps p q hq hpq θ₀ φ₀ _ _).symm.trans hzero
  rw [eq_neg_of_add_eq_zero_left he,norm_neg]
  exact rationalChambersWrapSum_norm_le p q hq hpq hC hD hx hy hs θ₀ φ₀

theorem rationalCharacteristic_norm_le_on_block_zero (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (E θ φ θ₀ φ₀ : ℝ)
    (hzero : rationalCharacteristic p q hq θ₀ φ₀ (restoringHops C D x y s) (E : ℂ) = 0) :
    ‖rationalCharacteristic p q hq θ φ (restoringHops C D x y s) (E : ℂ)‖ ≤ 24*C^q := by
  have he : rationalCharacteristic p q hq θ φ (restoringHops C D x y s) (E : ℂ) =
      windingCoefficient p q hq (restoringHops C D x y s) (E : ℂ) 0 0 +
        rationalChambersWrapSum p q hq (restoringHops C D x y s) θ φ :=
    rationalCharacteristic_central_add_wraps p q hq hpq θ φ _ _
  rw [he]
  exact (norm_add_le _ _).trans (by
    linarith [rationalChambersCentral_norm_le_on_block_zero p q hq hpq hC hD hx hy hs E θ₀ φ₀ hzero,
      rationalChambersWrapSum_norm_le p q hq hpq hC hD hx hy hs θ φ])

end ExtendedHarper
