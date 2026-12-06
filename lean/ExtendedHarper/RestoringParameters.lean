import ExtendedHarper.Statement

/-! Restoring coordinates of Proposition 2.1 and strict interior
approximation of §6.2, in the normalization of the manuscript. -/

noncomputable section

namespace ExtendedHarper

def restoringC (t : Hoppings) : ℝ :=
  (magnitude t + Real.sqrt ((magnitude t)^2-4*t.southeast*t.northeast))/2

def restoringD (t : Hoppings) : ℝ := magnitude t - restoringC t

def restoringHops (C D x y s : ℝ) : Hoppings := ⟨s*x,s*y,C,s^2*D⟩

theorem restoring_discriminant_nonneg (t : Hoppings) :
    0 ≤ (magnitude t)^2 - 4*t.southeast*t.northeast := by
  have hm : |t.southeast+t.northeast| ≤ magnitude t :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hsq : (t.southeast+t.northeast)^2 ≤ (magnitude t)^2 := by
    nlinarith [sq_abs (t.southeast+t.northeast), abs_nonneg (t.southeast+t.northeast)]
  nlinarith [sq_nonneg (t.southeast-t.northeast)]

theorem restoringC_ge_abs (t : Hoppings) : |restoringD t| ≤ restoringC t := by
  have hM : 0 ≤ magnitude t := (abs_nonneg _).trans (le_max_left _ _)
  rw [abs_le]
  unfold restoringD restoringC
  constructor <;> linarith [Real.sqrt_nonneg ((magnitude t)^2-4*t.southeast*t.northeast)]

theorem restoringC_mul_D (t : Hoppings) : restoringC t * restoringD t = t.southeast*t.northeast := by
  have hd := Real.sq_sqrt (restoring_discriminant_nonneg t)
  unfold restoringD restoringC
  nlinarith only [hd]

theorem restoringC_add_D (t : Hoppings) : restoringC t + restoringD t = magnitude t := by
  unfold restoringD
  ring

theorem restoringC_pos (t : Hoppings)
    (hn : t.east ≠ 0 ∨ t.north ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0) :
    0 < restoringC t := by
  have hC : 0 ≤ restoringC t := (abs_nonneg _).trans (restoringC_ge_abs t)
  by_contra! hc
  have he : restoringC t = 0 := le_antisymm hc hC
  have hd : restoringD t = 0 := abs_eq_zero.mp (le_antisymm
    (he ▸ restoringC_ge_abs t) (abs_nonneg _))
  have hm : magnitude t = 0 := by rw [← restoringC_add_D t, he, hd, add_zero]
  have ha : |t.east| ≤ magnitude t := le_max_left _ _
  have hb : |t.north| ≤ magnitude t := (le_max_left _ _).trans (le_max_right _ _)
  have hcd : |t.southeast+t.northeast| ≤ magnitude t :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [hm] at ha hb hcd
  have ha' : t.east = 0 := abs_eq_zero.mp (le_antisymm ha (abs_nonneg _))
  have hb' : t.north = 0 := abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  have hcd' : t.southeast+t.northeast = 0 := abs_eq_zero.mp
    (le_antisymm hcd (abs_nonneg _))
  have hp := restoringC_mul_D t
  rw [he, hd, zero_mul] at hp
  rcases mul_eq_zero.mp hp.symm with hcs | hds
  · have hds : t.northeast = 0 := by linarith
    simp [ha', hb', hcs, hds] at hn
  · have hcs : t.southeast = 0 := by linarith
    simp [ha', hb', hcs, hds] at hn

/-- Strictly move inside all path constraints by (x,y,D) ↦ (rx,ry,r²D),
as in the first step of the manuscript's closing argument. -/
theorem scaled_restoring_interior {C D x y r : ℝ} (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hr : 0 < r) (hr1 : r < 1) :
    |r^2*D| < C ∧ |r*x| < C+r^2*D ∧ |r*y| < C+r^2*D := by
  have hr2 : r^2 < 1 := by nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have hcd : 0 < C-r*D := by
    have h := mul_le_mul_of_nonneg_left (le_trans (le_abs_self D) hD) hr.le
    nlinarith [mul_pos (sub_pos.mpr hr1) hC]
  have hstrict : r*(C+D) < C+r^2*D := by
    nlinarith only [mul_pos (sub_pos.mpr hr1) hcd]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left hD (sq_nonneg r)).trans_lt
      (by simpa using mul_lt_mul_of_pos_right hr2 hC)
  · rw [abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hx hr.le).trans_lt hstrict
  · rw [abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hy hr.le).trans_lt hstrict

#print axioms restoringC_pos
#print axioms scaled_restoring_interior


private theorem real_root_le_C {C D X u v : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hX : |X| ≤ C+D) (hs : u+v = X) (hp : u*v = C*D) : u ≤ C := by
  by_contra! hu
  have hh : 0 ≤ (C-u)*(C-v) := by
    have hr : X ≤ C+D := (le_abs_self X).trans hX
    calc
      0 ≤ C*(C+D-X) := mul_nonneg hC.le (by linarith)
      _ = (C-u)*(C-v) := by rw [← hs]; nlinarith only [hp]
  have hv : C ≤ v := by
    by_contra! hv
    exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos (sub_neg.mpr hu) (sub_pos.mpr hv))
  have hlt : C*C < u*v := by
    exact (mul_lt_mul_of_pos_right hu hC).trans_le (mul_le_mul_of_nonneg_left hv (hC.trans hu).le)
  rw [hp] at hlt
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left ((le_abs_self D).trans hD) hC.le)) hlt

private theorem real_root_abs_le_C {C D X u v : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hX : |X| ≤ C+D) (hs : u+v = X) (hp : u*v = C*D) : |u| ≤ C := by
  rw [abs_le]
  refine ⟨?_, real_root_le_C hC hD hX hs hp⟩
  have hn := real_root_le_C (u := -u) (v := -v) (X := -X)
    hC hD (by simpa only [abs_neg] using hX) (by linarith only [hs]) (by simpa using hp)
  linarith only [hn]

/-- Equation (2.5), including complex conjugate roots. The proof treats the
real roots by evaluating their polynomial at the endpoints, as in the paper. -/
theorem restoring_root_norm_le {C D X : ℝ} {u v : ℂ} (hC : 0 < C) (hD : |D| ≤ C)
    (hX : |X| ≤ C+D) (hs : u+v = (X : ℂ)) (hp : u*v = (C*D : ℝ)) :
    ‖u‖ ≤ C ∧ ‖v‖ ≤ C := by
  have hsR := congrArg Complex.re hs
  have hsI := congrArg Complex.im hs
  have hpI := congrArg Complex.im hp
  have hpR := congrArg Complex.re hp
  simp only [Complex.add_re, Complex.ofReal_re] at hsR
  simp only [Complex.add_im, Complex.ofReal_im] at hsI
  simp only [Complex.mul_im, Complex.ofReal_im] at hpI
  simp only [Complex.mul_re, Complex.ofReal_re] at hpR
  by_cases hu : u.im = 0
  · have hv : v.im = 0 := by linarith only [hsI, hu]
    have hure : u = (u.re : ℂ) := by apply Complex.ext <;> simp [hu]
    have hvre : v = (v.re : ℂ) := by apply Complex.ext <;> simp [hv]
    have hprod : u.re*v.re = C*D := by simpa [hu] using hpR
    nth_rw 1 [hure]
    rw [hvre, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨real_root_abs_le_C hC hD hX hsR hprod,
      real_root_abs_le_C (u := v.re) (v := u.re) hC hD hX (by linarith only [hsR]) (by simpa [mul_comm] using hprod)⟩
  · have hi : v.im = -u.im := by linarith only [hsI]
    have hr : v.re = u.re := by
      have he : (v.re-u.re)*u.im = 0 := by rw [hi] at hpI; linear_combination hpI
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hu)
    have hv : v = star u := by apply Complex.ext <;> simp [hr, hi]
    have hn : ‖v‖ = ‖u‖ := by rw [hv]; simp
    have hnp := congrArg norm hp
    rw [norm_mul, hn, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hC] at hnp
    have hc : ‖u‖ ≤ C := by
      have hh := mul_le_mul_of_nonneg_left hD hC.le
      nlinarith [norm_nonneg u]
    exact ⟨hc, hn.trans_le hc⟩

#print axioms restoring_root_norm_le

end ExtendedHarper
