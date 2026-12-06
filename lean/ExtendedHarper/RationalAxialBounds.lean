import ExtendedHarper.RationalBlockFourier

/-! At a real energy the opposite windings are complex conjugates.
Together with the finite Fourier swap this bounds all four axial
coefficients used in the on-band estimate. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix

private theorem phase_star (t : ℝ) : star (Reflection.phase t) = Reflection.phase (-t) := by
  unfold Reflection.phase
  change (starRingEnd ℂ) (Complex.exp ((t : ℂ)*Complex.I)) = Complex.exp (((-t : ℝ) : ℂ)*Complex.I)
  rw [← Complex.exp_conj]
  simp

theorem rationalCharacteristic_star_real (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ)
    (t : Hoppings) (E : ℝ) :
    star (rationalCharacteristic p q hq θ φ t (E : ℂ)) =
      rationalCharacteristic p q hq θ φ t (E : ℂ) := by
  unfold rationalCharacteristic
  rw [← Matrix.det_conjTranspose,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,(rationalMagneticBlock_isHermitian p q hq θ φ t).eq]
  simp

theorem windingRange_neg_mem (q : ℕ) (i : ℤ) : i ∈ windingRange q ↔ -i ∈ windingRange q := by
  simp only [windingRange,Finset.mem_Icc]
  omega

theorem windingCoefficient_reverse_real (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (E : ℝ) (u v : ℤ) (hu : u ∈ windingRange q) (hv : v ∈ windingRange q) :
    windingCoefficient p q hq t (E : ℂ) u v =
      star (windingCoefficient p q hq t (E : ℂ) (-u) (-v)) := by
  apply winding_two_variable_unique (windingRange q) _ _ _ u v hu hv
  intro θ φ
  rw [← rationalCharacteristic_winding_range,← rationalCharacteristic_star_real]
  have he (u v : ℤ) :
      star (Reflection.phase ((u : ℝ)*θ+(v : ℝ)*φ)) =
        Reflection.phase (((-u : ℤ) : ℝ)*θ+((-v : ℤ) : ℝ)*φ) := by
    rw [phase_star]
    congr 1
    push_cast
    ring
  rw [rationalCharacteristic_winding_range]
  change (starRingEnd ℂ) (∑ _ ∈ _, ∑ _ ∈ _, _) = _
  simp only [map_sum,map_mul,starRingEnd_apply,he]
  have hmem (i : ℤ) : i ∈ windingRange q ↔ Equiv.neg ℤ i ∈ windingRange q :=
    windingRange_neg_mem q i
  apply Finset.sum_equiv (Equiv.neg ℤ) hmem
  intro u _
  apply Finset.sum_equiv (Equiv.neg ℤ) hmem
  intro v _
  simp

theorem windingCoefficient_west_bound (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (E : ℝ) :
    ‖windingCoefficient p q hq (restoringHops C D x y s) (E : ℂ) (-(q : ℤ)) 0‖ ≤ 2*C^q := by
  rw [windingCoefficient_reverse_real p q hq _ E (-(q : ℤ)) 0
    (Finset.mem_Icc.mpr (by omega)) (Finset.mem_Icc.mpr (by omega)),norm_star,neg_neg,neg_zero]
  exact windingCoefficient_east_bound p q hq hpq hC hD hx hs E

theorem windingCoefficient_south_bound (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (E : ℝ) :
    ‖windingCoefficient p q hq (restoringHops C D x y s) (E : ℂ) 0 (-(q : ℤ))‖ ≤ 2*C^q := by
  rw [windingCoefficient_reverse_real p q hq _ E 0 (-(q : ℤ))
    (Finset.mem_Icc.mpr (by omega)) (Finset.mem_Icc.mpr (by omega)),norm_star,neg_neg,neg_zero]
  exact windingCoefficient_north_bound p q hq hpq hC hD hy hs E

#print axioms windingCoefficient_west_bound
#print axioms windingCoefficient_south_bound

end ExtendedHarper
