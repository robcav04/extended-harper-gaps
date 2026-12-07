import ExtendedHarper.RowGauge
import ExtendedHarper.DiagonalJacobi
import ExtendedHarper.RestoringParameters

/-! The rephased southeast Jacobi operator `J^♯` of Lemma 3.1, used in §3 and Appendix
A.1. The phase may be lifted to a real angle; the site potential is unchanged. -/

noncomputable section
namespace ExtendedHarper
open scoped ComplexConjugate

def bondAt (α C s φ : ℝ) (u v : ℂ) (j : ℤ) : ℂ :=
  reflectedBond C s u v (Reflection.phase (φ+(2*(j : ℝ)+1)*Real.pi*α))

theorem bondAt_norm_le (α C s φ : ℝ) (u v : ℂ) (j : ℤ) :
    ‖bondAt α C s φ u v j‖ ≤
      ‖reflectedConstant C s u v‖ + |s| * ‖u‖ + |s| * ‖v‖ := by
  let ζ := Reflection.phase (φ+(2*(j : ℝ)+1)*Real.pi*α)
  have hn : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  unfold bondAt reflectedBond
  change ‖reflectedConstant C s u v + (s : ℂ)*u*ζ + (s : ℂ)*conj v*conj ζ‖ ≤ _
  calc
    _ ≤ ‖reflectedConstant C s u v + (s : ℂ)*u*ζ‖ + ‖(s : ℂ)*conj v*conj ζ‖ :=
      norm_add_le _ _
    _ ≤ ‖reflectedConstant C s u v‖ + ‖(s : ℂ)*u*ζ‖ + ‖(s : ℂ)*conj v*conj ζ‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
      hn, Complex.norm_real, mul_one, mul_one, Real.norm_eq_abs]

private def reflectedForward (α C s φ : ℝ) (u v : ℂ) : RowOperator :=
  weightedRowShift 1 (bondAt α C s φ u v)
    (‖reflectedConstant C s u v‖ + |s| * ‖u‖ + |s| * ‖v‖)
    (by positivity) (bondAt_norm_le α C s φ u v)

private def restoringOnsite (α C D x y s φ : ℝ) : RowOperator :=
  weightedRowShift 0
    (fun j => (eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j : ℂ))
    (2 * |s*y|) (by positivity) fun j => by
      have h := Complex.abs_re_le_norm (eastwardWeight α j (0,1) (φ : AddCircle PhasePeriod))
      rw [eastwardWeight_norm] at h
      simp only [eastwardSiteEnergy, restoringHops, Complex.norm_real, Real.norm_eq_abs]
      rw [show 2 * (s*y) * (eastwardWeight α j (0,1) (φ : AddCircle PhasePeriod)).re =
        (2 : ℝ) * ((s*y) * (eastwardWeight α j (0,1) (φ : AddCircle PhasePeriod)).re) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_left h (abs_nonneg (s*y))) (by norm_num)

def reflectedRow (α C D x y s φ : ℝ) (u v : ℂ) : RowOperator :=
  (reflectedForward α C s φ u v).adjoint + restoringOnsite α C D x y s φ +
    reflectedForward α C s φ u v

theorem reflectedRow_apply (α C D x y s φ : ℝ) (u v : ℂ) (f : Row) (j : ℤ) :
    reflectedRow α C D x y s φ u v f j =
      conj (bondAt α C s φ u v (j-1))*f (j-1) +
      (eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j : ℂ)*f j +
      bondAt α C s φ u v j*f (j+1) := by
  simp [reflectedRow, reflectedForward, restoringOnsite,
    weightedRowShift_adjoint, sub_eq_add_neg]

theorem bondAt_norm_eq_diagonal (α C D x y s φ : ℝ) {u v : ℂ}
    (hC : C ≠ 0) (hx : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ)) (j : ℤ) :
    ‖bondAt α C s φ u v j‖ =
      ‖diagonalBond α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j‖ := by
  let θ := φ+(2*(j : ℝ)+1)*Real.pi*α
  have hn : ‖Reflection.phase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  unfold bondAt
  change ‖reflectedBond C s u v (Reflection.phase θ)‖ = _
  rw [norm_reflectedBond_eq C D x s hC hn hx hp, diagonalBond_at_angle]
  change ‖(C : ℂ) + (s : ℂ)*(x : ℂ)*Reflection.phase θ + ((s^2*D : ℝ) : ℂ)*(Reflection.phase θ)^2‖ =
    ‖(C : ℂ) + ((s*x : ℝ) : ℂ)*Reflection.phase θ + ((s^2*D : ℝ) : ℂ)*Reflection.phase (2*θ)‖
  have he : (Reflection.phase θ)^2 = Reflection.phase (2*θ) := by
    rw [Reflection.phase_pow]
    norm_num
  rw [he]
  push_cast
  rfl

theorem reflectedRow_selfAdjoint (α C D x y s φ : ℝ) (u v : ℂ) :
    IsSelfAdjoint (reflectedRow α C D x y s φ u v) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have hon : (restoringOnsite α C D x y s φ).adjoint =
      restoringOnsite α C D x y s φ := by
    unfold restoringOnsite
    rw [weightedRowShift_adjoint]
    ext f j
    simp
  simp [reflectedRow, hon, add_comm, add_assoc]

private def modulusForward (α C s φ : ℝ) (u v : ℂ) : RowOperator :=
  weightedRowShift 1 (fun j => (‖bondAt α C s φ u v j‖ : ℂ))
    (‖reflectedConstant C s u v‖ + |s| * ‖u‖ + |s| * ‖v‖)
    (by positivity) (fun j => by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        bondAt_norm_le α C s φ u v j)

/-- Lemma 3.1, Step 1: the rephased operator `J^♯` has the same spectrum and the same
diagonal resolvent entries as the southeast Jacobi operator, with no excluded phases. -/
theorem reflectedRow_spectrum_and_green (α C D x y s φ : ℝ) {u v : ℂ}
    (hC : C ≠ 0) (hx : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ)) :
    let J := reflectedRow α C D x y s φ u v
    let J₀ := diagonalJacobiOperator α (restoringHops C D x y s) (φ : AddCircle PhasePeriod)
    spectrum ℂ J = spectrum ℂ J₀ ∧
      ∀ z : ℂ, z ∉ spectrum ℂ J → ∀ j : ℤ,
        resolvent J z (lp.single 2 j 1) j = resolvent J₀ z (lp.single 2 j 1) j := by
  intro J J₀
  let f := modulusForward α C s φ u v
  let R := f.adjoint + restoringOnsite α C D x y s φ + f
  apply same_moduli_spectrum_and_green (R := R)
    (bondAt α C s φ u v)
    (diagonalBond α (restoringHops C D x y s) (φ : AddCircle PhasePeriod))
    (eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod))
    (bondAt_norm_eq_diagonal α C D x y s φ hC hx hp)
  · exact reflectedRow_apply α C D x y s φ u v
  · exact diagonalJacobiOperator_apply α (restoringHops C D x y s) _
  · intro g j
    simp [R, f, modulusForward, restoringOnsite, weightedRowShift_adjoint,
      sub_eq_add_neg]

end ExtendedHarper
