import ExtendedHarper.DiagonalJacobi
import ExtendedHarper.IrrationalReflection

/-! The literal row-wave expansion of §3.1. The waves are pointwise
functions on ℤ rather than vectors asserted to belong to ℓ². -/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate

def harmonicMomentum (w : ℝ) (R : ℤ) (h : ℕ) (ν : ℤ) : ℝ :=
  (R : ℝ)*Real.pi + (2*(ν : ℝ)-(h : ℝ))*w

def wave (κ : ℝ) (j : ℤ) : ℂ := Reflection.phase (κ * (j : ℝ))

private theorem phase_add' (a b : ℝ) :
    Reflection.phase (a+b) = Reflection.phase a * Reflection.phase b := by
  unfold Reflection.phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem conj_phase' (a : ℝ) : conj (Reflection.phase a) = Reflection.phase (-a) := by
  unfold Reflection.phase
  rw [← Complex.exp_conj]
  push_cast
  simp

private theorem cos_decompose (a : ℝ) :
    (2 : ℂ)*(Real.cos a : ℂ) = Reflection.phase a + Reflection.phase (-a) := by
  rw [← Reflection.phase_inv, Reflection.phase_add_inverse]

private theorem plus_wave (κ w : ℝ) (j : ℤ) (v : ℝ) :
    Reflection.phase (v*(2*(j : ℝ)+1)*w) * wave κ (j+1) =
      Reflection.phase (κ+v*w) * wave (κ+2*v*w) j := by
  rw [wave, wave, ← phase_add', ← phase_add']
  congr 1
  push_cast
  ring

private theorem minus_wave (κ w : ℝ) (j : ℤ) (v : ℝ) :
    Reflection.phase (-(v*(2*((j-1 : ℤ) : ℝ)+1)*w)) * wave κ (j-1) =
      Reflection.phase (-κ+v*w) * wave (κ-2*v*w) j := by
  rw [wave, wave, ← phase_add', ← phase_add']
  congr 1
  push_cast
  ring

private theorem on_wave (κ w : ℝ) (j : ℤ) (v : ℝ) :
    Reflection.phase (v*2*(j : ℝ)*w) * wave κ j = wave (κ+2*v*w) j := by
  rw [wave, wave, ← phase_add']
  congr 1
  ring

theorem row_wave_expansion (α C D x y s κ : ℝ) (j : ℤ) :
    let w := Real.pi*α
    diagonalRowAction α (restoringHops C D x y s) 0 (wave κ) j =
      ((2*C*Real.cos κ : ℝ) : ℂ) * wave κ j +
      ((s : ℂ)*((y : ℂ)+(x : ℂ)*Reflection.phase (κ+w))) * wave (κ+2*w) j +
      (((s^2*D : ℝ) : ℂ)*Reflection.phase (κ+2*w)) * wave (κ+4*w) j +
      ((s : ℂ)*((y : ℂ)+(x : ℂ)*Reflection.phase (-κ+w))) * wave (κ-2*w) j +
      (((s^2*D : ℝ) : ℂ)*Reflection.phase (-κ+2*w)) * wave (κ-4*w) j := by
  dsimp only
  unfold diagonalRowAction
  let w := Real.pi*α
  have hbond (k : ℤ) :
      diagonalBond α (restoringHops C D x y s) 0 k =
        (C : ℂ) + ((s*x : ℝ) : ℂ)*Reflection.phase ((2*(k : ℝ)+1)*w) +
          ((s^2*D : ℝ) : ℂ)*Reflection.phase (2*(2*(k : ℝ)+1)*w) := by
    rw [(restoring_mirror_coefficients α C D x y s k).1]
    unfold Reflection.phase w
    congr 3 <;> push_cast <;> ring
  have hv :
      ((eastwardSiteEnergy α (restoringHops C D x y s) 0 j : ℝ) : ℂ) =
        (s : ℂ)*(y : ℂ) * (Reflection.phase (2*(j : ℝ)*w) +
          Reflection.phase (-(2*(j : ℝ)*w))) := by
    rw [(restoring_mirror_coefficients α C D x y s j).2]
    have he : 2*(j : ℝ)*Real.pi*α = 2*(j : ℝ)*w := by dsimp [w]; ring
    rw [he, ← cos_decompose]
    norm_cast
    ring
  rw [hbond, hbond, hv]
  simp only [map_add, map_mul, Complex.conj_ofReal, conj_phase', Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hf : wave κ (j-1) + wave κ (j+1) =
      ((2 : ℂ) * (Real.cos κ : ℂ)) * wave κ j := by
    have hm := minus_wave κ w j 0
    have hp := plus_wave κ w j 0
    rw [cos_decompose]
    have hzero : Reflection.phase 0 = 1 := by simp [Reflection.phase]
    simp [hzero] at hm hp
    rw [hm,hp,add_mul]
    ring
  have p1 := plus_wave κ w j 1
  have m1 := minus_wave κ w j 1
  have p2 := plus_wave κ w j 2
  have m2 := minus_wave κ w j 2
  have o1 := on_wave κ w j 1
  have o2 := on_wave κ w j (-1)
  simp only [one_mul, mul_one] at p1 m1 o1
  have hneg : κ + 2 * -1 * w = κ - 2*w := by ring
  rw [hneg] at o2
  simp only [neg_mul, one_mul] at o2
  change _ = ((2 : ℂ)*(C : ℂ)*(Real.cos κ : ℂ))*wave κ j +
    ((s : ℂ)*((y : ℂ)+(x : ℂ)*Reflection.phase (κ+w))) * wave (κ+2*w) j +
    ((s : ℂ)^2*(D : ℂ)*Reflection.phase (κ+2*w)) * wave (κ+4*w) j +
    ((s : ℂ)*((y : ℂ)+(x : ℂ)*Reflection.phase (-κ+w))) * wave (κ-2*w) j +
    ((s : ℂ)^2*(D : ℂ)*Reflection.phase (-κ+2*w)) * wave (κ-4*w) j
  norm_num at p2 m2
  simp only [Int.cast_sub, Int.cast_one] at m1
  simp only [Int.cast_sub, Int.cast_one, map_pow, Complex.conj_ofReal]
  linear_combination (C : ℂ)*hf +
    (s : ℂ)*(x : ℂ)*p1 + (s : ℂ)*(x : ℂ)*m1 +
    (s : ℂ)^2*(D : ℂ)*p2 + (s : ℂ)^2*(D : ℂ)*m2 +
    (s : ℂ)*(y : ℂ)*o1 + (s : ℂ)*(y : ℂ)*o2

theorem harmonicMomentum_add (w : ℝ) (R : ℤ) (h : ℕ) (ν v : ℤ) :
    harmonicMomentum w R h (ν+v) = harmonicMomentum w R h ν + 2*(v : ℝ)*w := by
  unfold harmonicMomentum
  push_cast
  ring

/-- The two reverse coefficients are conjugates of the corresponding
forward coefficients at the earlier harmonics, as printed in (3.3). -/
theorem harmonic_reverse_phases (w : ℝ) (R : ℤ) (h : ℕ) (ν v : ℤ) :
    conj (Reflection.phase (harmonicMomentum w R h (ν-v) + (v : ℝ)*w)) =
      Reflection.phase (-harmonicMomentum w R h ν + (v : ℝ)*w) := by
  rw [conj_phase', sub_eq_add_neg, harmonicMomentum_add]
  congr 1
  push_cast
  ring

/-- Every hop costs the power of the restoring parameter given by its
absolute step. Backtracking costs twice the total backward distance. -/
theorem harmonic_walk_cost (steps : List ℤ) :
    (steps.map (fun v => |v|)).sum =
      steps.sum + 2 * (steps.map (fun v => max 0 (-v))).sum := by
  induction steps with
  | nil => simp
  | cons v steps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : 0 ≤ v
    · rw [abs_of_nonneg h, max_eq_left (neg_nonpos.mpr h)]
      ring
    · have hn : v ≤ 0 := le_of_not_ge h
      rw [abs_of_nonpos hn, max_eq_right (neg_nonneg.mpr hn)]
      ring

/-- A walk from either resonant harmonic to the outside of the
retained interval needs at least h+2 powers of s. -/
theorem harmonic_guard_cost (h : ℕ) (start : ℤ) (steps : List ℤ)
    (hstart : start = 0 ∨ start = (h : ℤ))
    (hexit : start + steps.sum < -(h : ℤ)-1 ∨
      2*(h : ℤ)+1 < start + steps.sum) :
    (h : ℤ)+2 ≤ (steps.map (fun v => |v|)).sum := by
  have hbound : |steps.sum| ≤ (steps.map (fun v => |v|)).sum := by
    clear hexit
    induction steps with
    | nil => simp
    | cons v steps ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add_right ih _)
  apply le_trans _ hbound
  rcases hstart with rfl | rfl <;> rcases hexit with hx | hx
  all_goals
    have hn : (0 : ℤ) ≤ (h : ℤ) := by positivity
    apply le_abs.mpr
    omega

#print axioms harmonic_guard_cost
#print axioms harmonic_walk_cost
#print axioms harmonic_reverse_phases
#print axioms row_wave_expansion

end ExtendedHarper
