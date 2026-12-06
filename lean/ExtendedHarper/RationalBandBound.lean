import ExtendedHarper.RationalAxialBounds

/-! The manuscript's on-band estimate for the determinant: subtract a
zero and use twice the sum of the eight winding coefficient norms. -/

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

theorem rationalCharacteristic_norm_le_on_block_zero (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (E θ φ θ₀ φ₀ : ℝ)
    (hzero : rationalCharacteristic p q hq θ₀ φ₀ (restoringHops C D x y s) (E : ℂ) = 0) :
    ‖rationalCharacteristic p q hq θ φ (restoringHops C D x y s) (E : ℂ)‖ ≤ 24*C^q := by
  let t := restoringHops C D x y s
  let χ (u v : ℤ) := windingCoefficient p q hq t (E : ℂ) u v
  let d (u v : ℤ) := χ u v *
    (Reflection.phase ((u : ℝ)*θ+(v : ℝ)*φ)-Reflection.phase ((u : ℝ)*θ₀+(v : ℝ)*φ₀))
  have hd : rationalCharacteristic p q hq θ φ t (E : ℂ) =
      ∑ u ∈ wholeWindingPowers q, ∑ v ∈ wholeWindingPowers q, d u v := by
    unfold t
    nth_rw 1 [← sub_zero (rationalCharacteristic p q hq θ φ _ _)]
    rw [← hzero,rationalCharacteristic_whole_windings p q hq hpq,
      rationalCharacteristic_whole_windings p q hq hpq]
    simp only [← Finset.sum_sub_distrib,d,χ,t,mul_sub]
  have hb (u v : ℤ) : ‖d u v‖ ≤ ‖χ u v‖*2 := by
    unfold d
    rw [Complex.norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    norm_num [phase_norm]
  have h₁ : ‖χ (-(q : ℤ)) (-(q : ℤ))‖ ≤ C^q := by
    simpa [χ,t,windingDisplacement] using
      windingCoefficient_corner_bound p q hq (x := x) (y := y) hC hD hs (E : ℂ)
        (0,0) (by decide) (by decide)
  have h₂ : ‖χ (-(q : ℤ)) 0‖ ≤ 2*C^q :=
    windingCoefficient_west_bound p q hq hpq hC hD hx hs E
  have h₃ : ‖χ (-(q : ℤ)) (q : ℤ)‖ ≤ C^q := by
    simpa [χ,t,windingDisplacement] using
      windingCoefficient_corner_bound p q hq (x := x) (y := y) hC hD hs (E : ℂ)
        (0,2) (by decide) (by decide)
  have h₄ : ‖χ 0 (-(q : ℤ))‖ ≤ 2*C^q :=
    windingCoefficient_south_bound p q hq hpq hC hD hy hs E
  have h₅ : d 0 0 = 0 := by simp [d]
  have h₆ : ‖χ 0 (q : ℤ)‖ ≤ 2*C^q :=
    windingCoefficient_north_bound p q hq hpq hC hD hy hs E
  have h₇ : ‖χ (q : ℤ) (-(q : ℤ))‖ ≤ C^q := by
    rw [show χ (q : ℤ) (-(q : ℤ)) =
      windingCoefficient p q hq (restoringHops C D x y s) (E : ℂ) (q : ℤ) (-(q : ℤ)) from rfl,
      windingCoefficient_southeast_norm p q hq hC]
  have h₈ : ‖χ (q : ℤ) 0‖ ≤ 2*C^q :=
    windingCoefficient_east_bound p q hq hpq hC hD hx hs E
  have h₉ : ‖χ (q : ℤ) (q : ℤ)‖ ≤ C^q := by
    simpa [χ,t,windingDisplacement] using
      windingCoefficient_corner_bound p q hq (x := x) (y := y) hC hD hs (E : ℂ)
        (2,2) (by decide) (by decide)
  change ‖rationalCharacteristic p q hq θ φ t (E : ℂ)‖ ≤ _
  rw [hd]
  calc
    _ ≤ ∑ u ∈ wholeWindingPowers q, ∑ v ∈ wholeWindingPowers q, ‖d u v‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      simp only [wholeWindingPowers_sum q hq,h₅,norm_zero,add_zero]
      linarith [hb (-(q : ℤ)) (-(q : ℤ)),hb (-(q : ℤ)) 0,hb (-(q : ℤ)) (q : ℤ),
        hb 0 (-(q : ℤ)),hb 0 (q : ℤ),hb (q : ℤ) (-(q : ℤ)),hb (q : ℤ) 0,hb (q : ℤ) (q : ℤ)]

#print axioms rationalCharacteristic_norm_le_on_block_zero

end ExtendedHarper
