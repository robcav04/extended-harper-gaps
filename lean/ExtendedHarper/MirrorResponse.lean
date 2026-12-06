import ExtendedHarper.Operator
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! Manuscript Lemma 6.1 (paper.tex 550–558). If the even response to
a central force were zero at the source, negate the entire left half.
Nearest-neighbor range leaves the equations away from zero unchanged,
and odd reflection makes the remaining force at zero vanish. -/

noncomputable section

namespace ExtendedHarper

abbrev Row := lp (fun _ : ℤ => ℂ) 2
abbrev RowOperator := Row →L[ℂ] Row

def rowOrigin : Row := lp.single 2 (0 : ℤ) 1

def reverseSites : ℤ ≃ ℤ where
  toFun j := -j
  invFun j := -j
  left_inv := neg_neg
  right_inv := neg_neg

def rowReflect (f : Row) : Row :=
  ⟨fun j => f (-j), by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    simpa [reverseSites, Function.comp_def] using
      reverseSites.summable_iff.mpr
        ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).1 (lp.memℓp f))⟩

@[simp] theorem rowReflect_apply (f : Row) (j : ℤ) :
    rowReflect f j = f (-j) := rfl

theorem rowReflect_origin : rowReflect rowOrigin = rowOrigin := by
  ext j
  simp [rowOrigin, Pi.single_apply, neg_eq_zero]

def leftFlipSign (j : ℤ) : ℂ := if j < 0 then -1 else 1

def rowLeftFlip (f : Row) : Row :=
  ⟨fun j => leftFlipSign j * f j, by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    have hn (j : ℤ) : ‖leftFlipSign j‖ = 1 := by
      unfold leftFlipSign
      split <;> simp
    simpa only [norm_mul, hn, one_mul] using
      ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).1 (lp.memℓp f))⟩

@[simp] theorem rowLeftFlip_apply (f : Row) (j : ℤ) :
    rowLeftFlip f j = leftFlipSign j * f j := rfl

theorem rowLeftFlip_involutive (f : Row) : rowLeftFlip (rowLeftFlip f) = f := by
  ext j
  simp only [rowLeftFlip_apply, leftFlipSign]
  split <;> simp

/-- The force operator T (in the paper E-J) is nearest-neighbor if it has
this tridiagonal pointwise action. The coefficients may vanish. -/
def IsNearestNeighbor (T : RowOperator) : Prop :=
  ∃ a b c : ℤ → ℂ, ∀ f j, T f j = a j*f (j-1)+b j*f j+c j*f (j+1)

/-- At a resolvent energy, the unique solution of the force equation has
nonzero central response. The proof uses precisely the manuscript's
left-half sign change. -/
theorem central_response_ne_zero (T : RowOperator) (hT : Function.Injective T)
    (hcomm : ∀ f, T (rowReflect f) = rowReflect (T f)) (hnear : IsNearestNeighbor T)
    (f : Row) (hf : T f = rowOrigin) : f 0 ≠ 0 := by
  intro hf0
  have heven : rowReflect f = f := hT (by rw [hcomm, hf, rowReflect_origin])
  have he (j : ℤ) : f (-j) = f j := congrArg (fun u : Row => u j) heven
  let g := rowLeftFlip f
  have hodd : rowReflect g = -g := by
    ext j
    simp only [rowReflect_apply, lp.coeFn_neg, Pi.neg_apply, g, rowLeftFlip_apply, he,
      leftFlipSign]
    rcases lt_trichotomy j 0 with hj | hj | hj
    · have hneg : ¬ -j < 0 := by omega
      simp only [ite_eq_left hj, ite_eq_right hneg, one_mul, neg_one_mul, neg_neg]
    · subst j
      simp [hf0]
    · have hn : -j < 0 := by omega
      simp only [ite_eq_left hn, ite_eq_right hj.not_gt, one_mul, neg_one_mul]
  have hforce_zero : T g = 0 := by
    ext j
    by_cases hj : j = 0
    · subst j
      have hh : rowReflect (T g) = -(T g) := by rw [← hcomm, hodd, map_neg]
      have h₀ := congrArg (fun u : Row => u 0) hh
      simp only [rowReflect_apply, neg_zero, lp.coeFn_neg, Pi.neg_apply] at h₀
      change T g 0 = 0
      linear_combination h₀ / 2
    · obtain ⟨a,b,c,habc⟩ := hnear
      have hfz : T f j = 0 := by
        rw [hf]
        simp [rowOrigin, hj]
      have hfz' := (habc f j).symm.trans hfz
      rw [habc g j]
      change a j * (leftFlipSign (j-1) * f (j-1)) +
        b j * (leftFlipSign j * f j) + c j * (leftFlipSign (j+1) * f (j+1)) = 0
      by_cases hneg : j < 0
      · have hjm : j-1 < 0 := by omega
        have hp : leftFlipSign (j+1) * f (j+1) = -f (j+1) := by
          by_cases hp : j+1 < 0
          · simp [leftFlipSign, hp]
          · have hz : j+1 = 0 := by omega
            simp [hz, hf0]
        rw [hp]
        simp only [leftFlipSign, ite_eq_left hjm, ite_eq_left hneg, neg_mul, one_mul, mul_neg]
        linear_combination -hfz'
      · have hjp : ¬ j+1 < 0 := by omega
        have hm : ¬ j-1 < 0 := by omega
        simpa [leftFlipSign, hneg, hjp, hm] using hfz'
  have hg : g = 0 := hT (by rw [hforce_zero, map_zero])
  have hff : f = 0 := by
    have h := congrArg rowLeftFlip hg
    rw [show rowLeftFlip g = f from rowLeftFlip_involutive f] at h
    refine h.trans ?_
    ext j
    simp
  have ho : rowOrigin = 0 := by rw [← hf, hff, map_zero]
  have hh := congrArg (fun u : Row => u 0) ho
  change rowOrigin 0 = 0 at hh
  simp [rowOrigin] at hh

#print axioms central_response_ne_zero


/-- Lemma 6.1 at the printed resolvent (indeed the nonvanishing argument
works also at complex resolvent energies). -/
theorem mirror_resolvent_at_origin_ne_zero (J : RowOperator)
    (hnear : IsNearestNeighbor J) (hcomm : ∀ f, J (rowReflect f) = rowReflect (J f))
    (z : ℂ) (hz : z ∉ spectrum ℂ J) :
    inner ℂ rowOrigin (resolvent J z rowOrigin) ≠ 0 := by
  let T := algebraMap ℂ RowOperator z - J
  have hres : z ∈ resolventSet ℂ J := by simpa only [spectrum, Set.mem_compl_iff, not_not] using hz
  let u := (spectrum.mem_resolventSet_iff.mp hres).unit
  have hu : (u : RowOperator) = T := (spectrum.mem_resolventSet_iff.mp hres).unit_spec
  have hinj : Function.Injective T := by
    intro f g h
    have he := congrArg (fun v : Row => (↑u⁻¹ : RowOperator) v) h
    change ((↑u⁻¹ : RowOperator) * T) f = ((↑u⁻¹ : RowOperator) * T) g at he
    rw [← hu, Units.inv_mul] at he
    exact he
  have hT (f : Row) (j : ℤ) : T f j = z * f j - J f j := by
    simp only [T, Algebra.algebraMap_eq_smul_one, sub_apply,
      smul_apply, one_apply_eq_self]
    rfl
  have hTc (f : Row) : T (rowReflect f) = rowReflect (T f) := by
    ext j
    calc
      T (rowReflect f) j = z * f (-j) - J f (-j) := by
        rw [hT (rowReflect f) j, hcomm, rowReflect_apply, rowReflect_apply]
      _ = rowReflect (T f) j := by rw [rowReflect_apply, hT]
  have hTn : IsNearestNeighbor T := by
    obtain ⟨a,b,c,habc⟩ := hnear
    refine ⟨fun j => -a j, fun j => z-b j, fun j => -c j, fun f j => ?_⟩
    rw [hT, habc]
    ring
  have hf : T (resolvent J z rowOrigin) = rowOrigin := by
    change (T * resolvent J z) rowOrigin = rowOrigin
    rw [spectrum.resolvent_eq hres, ← hu, Units.mul_inv]
    rfl
  have hn := central_response_ne_zero T hinj hTc hTn _ hf
  change inner ℂ (lp.single 2 (0 : ℤ) (1 : ℂ)) (resolvent J z rowOrigin) ≠ 0
  rw [lp.inner_single_left]
  simpa [RCLike.inner_apply] using hn

#print axioms mirror_resolvent_at_origin_ne_zero

end ExtendedHarper
