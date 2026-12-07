import ExtendedHarper.GapLawExamples

/-! The test polynomial at an axial maximum (the paragraph after Theorem 1.1): with
unequal diagonals it can vanish only at the middle angle `θ_{(h-1)/2} = Rπ`; for
`η = -1` the bond is read half a turn later; `r₀ = b` interchanges the two axes. -/

noncomputable section
namespace ExtendedHarper

/-- At irrational flux the only midpoint with zero sine is the
unpaired middle angle. -/
theorem midpoint_sine_zero_iff (α : ℝ) (hα : Irrational α) (R : ℤ) (h j : ℕ) :
    Real.sin (Reflection.midpointAngle (Real.pi*α) R h j) = 0 ↔ 2*j+1 = h := by
  rw [Real.sin_eq_zero_iff]
  let a : ℤ := 2*(j : ℤ)+1-(h : ℤ)
  have hθ : Reflection.midpointAngle (Real.pi*α) R h j =
      (R : ℝ)*Real.pi+(a : ℝ)*(Real.pi*α) := by
    dsimp [Reflection.midpointAngle,a]
    push_cast
    ring
  constructor
  · rintro ⟨l,hl⟩
    rw [hθ] at hl
    have he : (a : ℝ)*α = ((l-R : ℤ) : ℝ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      push_cast
      linear_combination -hl
    have hn : a = 0 := by
      by_contra hne
      apply hα
      refine ⟨((l-R : ℤ) : ℚ)/(a : ℚ),?_⟩
      rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
      exact (div_eq_iff (Int.cast_ne_zero.mpr hne)).mpr (by linarith only [he,mul_comm α (a : ℝ)])
    dsimp [a] at hn
    omega
  · intro hj
    have ha : a = 0 := by dsimp [a]; omega
    exact ⟨R,by rw [hθ,ha,Int.cast_zero,zero_mul,add_zero]⟩

/-- With unequal diagonals the east-axial mark can vanish only at the
middle of an odd list. -/
theorem east_axial_zero_middle (α : ℝ) (hα : Irrational α)
    (R : ℤ) (h j : ℕ) (t : Hoppings) (hdiag : t.southeast ≠ t.northeast)
    (hmark : gapTestPolynomial t .east (Reflection.midpointAngle (Real.pi*α) R h j) = 0) :
    2*j+1 = h := by
  let θ := Reflection.midpointAngle (Real.pi*α) R h j
  have he := (gapTestPolynomial_east_transverse t θ).2
  have hn : 0 < (t.southeast-t.northeast)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdiag)
  have hsin : Real.sin θ = 0 := by
    by_contra hne
    have hp : 0 < (t.southeast-t.northeast)^2*(Real.sin θ)^2 :=
      mul_pos hn (sq_pos_of_ne_zero hne)
    change gapTestPolynomial t .east θ = 0 at hmark
    rw [hmark] at he
    linarith only [he,hp,sq_nonneg (markSign t.east*t.north+(t.southeast+t.northeast)*Real.cos θ)]
  exact (midpoint_sine_zero_iff α hα R h j).mp hsin

/-- Interchanging the two axial directions gives the other axial test. -/
theorem north_axial_zero_middle (α : ℝ) (hα : Irrational α)
    (R : ℤ) (h j : ℕ) (t : Hoppings) (hdiag : t.southeast ≠ t.northeast)
    (hmark : gapTestPolynomial t .north (Reflection.midpointAngle (Real.pi*α) R h j) = 0) :
    2*j+1 = h :=
  east_axial_zero_middle α hα R h j ⟨t.north,t.east,t.southeast,t.northeast⟩ hdiag hmark

/-- Reversing the marked axial sign reads the physical transverse bond
half a turn later, multiplied by its overall sign. -/
theorem transverse_half_turn (b c d θ : ℝ) :
    -(b : ℂ)+(c : ℂ)*Reflection.phase (-θ)+(d : ℂ)*Reflection.phase θ =
      -((b : ℂ)+(c : ℂ)*Reflection.phase (-(θ+Real.pi))+
        (d : ℂ)*Reflection.phase (θ+Real.pi)) := by
  have hπ : Reflection.phase Real.pi = -1 := by
    exact Complex.exp_pi_mul_I
  have hπ' : Reflection.phase (-Real.pi) = -1 := by
    rw [← Reflection.phase_inv,hπ]
    norm_num
  rw [show -(θ+Real.pi) = -θ+ -Real.pi by ring,
    Reflection.phase_add (-θ) (-Real.pi),Reflection.phase_add θ Real.pi,hπ,hπ']
  ring

end ExtendedHarper
