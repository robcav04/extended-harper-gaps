import ExtendedHarper.JacobiBondLogMean

/-! The couplings of the Jitomirskaya–Marx extended Harper model, the closed regions II
and III of Theorem 4.1, Step 2, and the membership of the restoring path in them (Step
3). -/

noncomputable section

namespace ExtendedHarper

structure EHCouplings where
  leftDiagonal : ℝ
  axis : ℝ
  rightDiagonal : ℝ

/-- The closed Region II from the real-phase theorem. -/
def EHCouplings.regionII (c : EHCouplings) : Prop :=
  1 ≤ c.axis ∧ 0 ≤ c.leftDiagonal+c.rightDiagonal ∧
    c.leftDiagonal+c.rightDiagonal ≤ c.axis

/-- The closed Region III from the real-phase theorem. -/
def EHCouplings.regionIII (c : EHCouplings) : Prop :=
  0 ≤ c.axis ∧ max 1 c.axis ≤ c.leftDiagonal+c.rightDiagonal

/-- Hopping convention with a surviving north axis of magnitude b₀ and
east axis of magnitude a₀, in units b₀. -/
def axialCouplings (C D a₀ b₀ s : ℝ) : EHCouplings :=
  ⟨s^2*D/b₀, a₀/b₀, C/b₀⟩

/-- Both admissible axial bonds are bounded by the sum of diagonals after
restoration, including D < 0 and s = 1. -/
theorem restoration_diagonal_dominance {C D x y s : ℝ}
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hs : s ∈ Set.Icc 0 1) :
    max |s*x| |s*y| ≤ C+s^2*D := by
  have hsd : 0 ≤ C-s*D := by
    obtain hd | hd := le_total 0 D
    · have h := mul_le_mul_of_nonneg_right hs.2 hd
      linarith [(abs_le.mp hD).2]
    · have h := mul_nonpos_of_nonneg_of_nonpos hs.1 hd
      linarith
  have hbase : s*(C+D) ≤ C+s^2*D := by
    calc
      s*(C+D) ≤ s*(C+D)+(1-s)*(C-s*D) :=
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs.2) hsd)
      _ = C+s^2*D := by ring
  refine max_le ?_ ?_
  · rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_left hx hs.1).trans hbase
  · rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_left hy hs.1).trans hbase

theorem axialCouplings_regionIII {C D a₀ b₀ s : ℝ} (hb : 0 < b₀) (ha : 0 ≤ a₀)
    (hdom : max a₀ b₀ ≤ C+s^2*D) :
    (axialCouplings C D a₀ b₀ s).regionIII := by
  dsimp [EHCouplings.regionIII, axialCouplings]
  refine ⟨div_nonneg ha hb.le, max_le ?_ ?_⟩
  · rw [← add_div, le_div_iff₀ hb, one_mul, add_comm]
    exact (le_max_right a₀ b₀).trans hdom
  · rw [← add_div, div_le_div_iff_of_pos_right hb, add_comm]
    exact (le_max_left a₀ b₀).trans hdom

theorem restoration_regionIII {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (hb : 0 < |s*y|) :
    (axialCouplings C D |s*x| |s*y| s).regionIII :=
  axialCouplings_regionIII hb (abs_nonneg _)
    (restoration_diagonal_dominance hC hD hx hy hs)

/-- With no axial hops the parity-square normalization has a constant
bond C/|s²D|; the nonzero smaller diagonal supplies the energy unit. -/
def parityCouplings (C D s : ℝ) : EHCouplings :=
  ⟨0, C/|s^2*D|, 0⟩

theorem parityCouplings_regionII {C D s : ℝ} (hD : |D| ≤ C)
    (hs : s ∈ Set.Icc 0 1) (hb : s^2*D ≠ 0) :
    (parityCouplings C D s).regionII := by
  have hp : 0 < |s^2*D| := abs_pos.mpr hb
  have hs₂ : s^2 ≤ 1 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hm : |s^2*D| ≤ C := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact (mul_le_of_le_one_left (abs_nonneg D) hs₂).trans hD
  have hq : 1 ≤ C/|s^2*D| := (one_le_div hp).mpr hm
  simpa [EHCouplings.regionII, parityCouplings] using
    And.intro hq (le_trans zero_le_one hq)

/-- For either root rescaled by s, the norm bound is stronger than the
bound C needed in the negative-D formula. -/
theorem axial_rescaled_roots_norm_le {C D x s : ℝ} {u v : ℂ}
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1)
    (hsum : u+v=(x : ℂ)) (hprod : u*v=((C*D : ℝ) : ℂ)) :
    max ‖(s : ℂ)*u‖ ‖(s : ℂ)*v‖ ≤ s*C := by
  obtain ⟨hu,hv⟩ := restoring_root_norm_le hC hD hx hsum hprod
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact max_le (mul_le_mul_of_nonneg_left hu hs.1) (mul_le_mul_of_nonneg_left hv hs.1)

end ExtendedHarper
