import ExtendedHarper.RationalWindingCorners
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! The three east-going labels yield the east circuit. Keep them
separate until the product of wrapped bonds has been formed. -/

noncomputable section
namespace ExtendedHarper
open scoped BigOperators

abbrev eastLabels := ({a : WindingStep // a.1 = 2})

def eastCircuitBond (C D x s r : ℝ) : ℂ :=
  (s*x : ℝ) + C * Reflection.phase (-r) + (s^2*D : ℝ) * Reflection.phase r

def eastCircuitAngle (p : ℤ) (q : ℕ) (φ : ℝ) (j : Fin q) : ℝ :=
  φ+(2*(j.val : ℝ)+1)*Real.pi*rationalFlux p q

private theorem windingX_eq_max {q : ℕ} (a : Fin q → WindingStep) :
    windingX a = (q : ℤ) ↔ ∀ j, (a j).1 = 2 := by
  constructor
  · intro h j
    by_contra hj
    have hle (k : Fin q) : (windingDisplacement (a k)).1 ≤ 1 := by
      unfold windingDisplacement
      have := (a k).1.isLt
      omega
    have hlt : (windingDisplacement (a j)).1 < 1 := by
      unfold windingDisplacement
      have hbj := (a j).1.isLt
      have hv : (a j).1.val ≠ 2 := fun he => hj (Fin.ext he)
      omega
    have hh : windingX a < ∑ _k : Fin q, (1 : ℤ) :=
      Finset.sum_lt_sum (fun k _ => hle k) ⟨j,Finset.mem_univ _,hlt⟩
    simp [h] at hh
  · intro h
    have he (j : Fin q) : (windingDisplacement (a j)).1 = 1 := by
      simp [windingDisplacement,h j]
    simp [windingX,he]

private def allEast (q : ℕ) :
    (Fin q → eastLabels) ≃ {a : Fin q → WindingStep // windingX a = (q : ℤ)} where
  toFun a := ⟨fun j => (a j).val,(windingX_eq_max _).mpr fun j => (a j).property⟩
  invFun a := fun j => ⟨a.val j,(windingX_eq_max _).mp a.property j⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def eastLabelEquiv : Fin 3 ≃ eastLabels where
  toFun a := ⟨(2,a),rfl⟩
  invFun a := a.val.2
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    exact Prod.ext a.property.symm rfl

private theorem eastCircuit_entry_sum (p : ℤ) (q : ℕ) (hq : 0 < q)
    (C D x y s φ : ℝ) (z : ℂ) (j : Fin q) :
    ∑ a : eastLabels, windingEntry p q hq 0 φ (restoringHops C D x y s) z j
      (blockSiteShift q hq 1 j) a.val = -eastCircuitBond C D x s (eastCircuitAngle p q φ j) := by
  rw [← Equiv.sum_comp eastLabelEquiv]
  simp only [eastLabelEquiv,Equiv.coe_fn_mk,Fin.sum_univ_three,windingEntry,
    windingDisplacement,windingWeight,restoringHops]
  unfold rationalBlockHop blockHopPhase eastCircuitBond eastCircuitAngle
  have he : blockIndex q hq ((j.val : ℤ)+1) = blockSiteShift q hq 1 j := rfl
  norm_num [he,Reflection.phase]
  ring

/-- The highest eastward Laurent slice is the signed product of the
east-going bonds, leaving the full transverse phase in each factor. -/
theorem eastCircuit_eq_highest_east (p : ℤ) (q : ℕ) (hq : 0 < q)
    (C D x y s φ : ℝ) (z : ℂ) :
    (∑ v ∈ windingRange q, windingCoefficient p q hq (restoringHops C D x y s) z (q : ℤ) v *
      Reflection.phase ((v : ℝ)*φ)) =
        Equiv.Perm.sign (blockSiteShift q hq 1) •
          ∏ j, -eastCircuitBond C D x s (eastCircuitAngle p q φ j) := by
  classical
  let t := restoringHops C D x y s
  let σ₀ := blockSiteShift q hq 1
  unfold windingCoefficient
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := windingRange q) (t := (Finset.univ : Finset (Equiv.Perm (Fin q))))]
  simp_rw [Finset.sum_comm (s := windingRange q) (t := (Finset.univ : Finset (Fin q → WindingStep)))]
  have hsum (σ : Equiv.Perm (Fin q)) (a : Fin q → WindingStep) :
      (∑ v ∈ windingRange q, (if windingX a = (q : ℤ) ∧ windingY a = v then
        windingTerm p q hq t z σ a else 0) * Reflection.phase ((v : ℝ)*φ)) =
      if windingX a = (q : ℤ) then windingTerm p q hq t z σ a *
        Reflection.phase ((windingY a : ℝ)*φ) else 0 := by
    by_cases hx : windingX a = (q : ℤ)
    · have hy : windingY a ∈ windingRange q := Finset.mem_Icc.mpr (windingY_bounds a)
      rw [Finset.sum_eq_single_of_mem _ hy]
      · simp [hx]
      · intro v _ hv
        simp [Ne.symm hv]
    · simp [hx]
  unfold t at hsum
  simp_rw [hsum]
  rw [Finset.sum_eq_single_of_mem σ₀ (Finset.mem_univ σ₀)]
  · rw [← Finset.sum_filter,← Finset.sum_attach]
    let f (a : {a : Fin q → WindingStep // windingX a = (q : ℤ)}) :=
      windingTerm p q hq t z σ₀ a.val * Reflection.phase ((windingY a.val : ℝ)*φ)
    have hf : (∑ a ∈ (Finset.univ.filter (fun a : Fin q → WindingStep =>
          windingX a = (q : ℤ))).attach, f ⟨a.val,(Finset.mem_filter.mp a.property).2⟩) = ∑ a, f a := by
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun a => by simp) _ _ fun _ => rfl
    change _ = Equiv.Perm.sign σ₀ • _
    rw [hf,← Equiv.sum_comp (allEast q)]
    have hprod (a : Fin q → eastLabels) :
        f (allEast q a) = Equiv.Perm.sign σ₀ •
          ∏ j, windingEntry p q hq 0 φ t z j (σ₀ j) (a j).val := by
      unfold f windingTerm
      rw [smul_mul_assoc]
      simp only [allEast,Equiv.coe_fn_mk,windingEntry_factor p q hq 0 φ,Finset.prod_mul_distrib,
        mul_zero,zero_add]
      rw [phase_sum]
      congr 3
      simp [windingY,Finset.sum_mul]
    simp_rw [hprod]
    rw [← Finset.smul_sum,← Fintype.prod_sum
      (fun (j : Fin q) (a : eastLabels) => windingEntry p q hq 0 φ t z j (σ₀ j) a.val)]
    unfold t σ₀
    simp_rw [eastCircuit_entry_sum]
  · intro σ _ hσ
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : windingX a = (q : ℤ)
    · obtain ⟨j,hj⟩ : ∃ j, σ j ≠ σ₀ j := by
        by_contra! h
        exact hσ (Equiv.ext h)
      have hstep : (windingDisplacement (a j)).1 = 1 := by
        simp [windingDisplacement,(windingX_eq_max _).mp ha j]
      have he : windingEntry p q hq 0 0 t z j (σ j) (a j) = 0 := by
        unfold windingEntry rationalBlockHop
        rw [hstep,ite_eq_right (show blockIndex q hq ((j.val : ℤ)+1) ≠ σ j from Ne.symm hj),mul_zero]
      unfold t at he
      have hp := Finset.prod_eq_zero (f := fun j => windingEntry p q hq 0 0
        (restoringHops C D x y s) z j (σ j) (a j)) (Finset.mem_univ j) he
      simp [ha,windingTerm,hp]
    · simp [ha]

theorem rationalWrapRoot_primitive (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) :
    IsPrimitiveRoot (Reflection.phase (2*Real.pi*rationalFlux p q)) q := by
  have hh : IsCoprime p (q : ℤ) := by
    have h := Int.gcd_eq_gcd_ab p (q : ℤ)
    rw [Int.gcd_comm, hpq, Nat.cast_one] at h
    exact ⟨Int.gcdA p q,Int.gcdB p q,by linear_combination -h⟩
  convert Complex.isPrimitiveRoot_exp_of_isCoprime p q hq.ne' hh using 2
  unfold Reflection.phase rationalFlux
  push_cast
  ring_nf

theorem root_binomial_product {q : ℕ} (hq : 0 < q) {ω : ℂ} (hω : IsPrimitiveRoot ω q)
    (a : ℂ) :
    (∏ j : Fin q, (1+a*ω^j.val)) = 1-(-a)^q := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let f (j : Fin q) := ω^j.val
  have himg : Finset.univ.image f = Polynomial.nthRootsFinset q (1 : ℂ) := by
    ext w
    rw [Finset.mem_image,Polynomial.mem_nthRootsFinset hq]
    constructor
    · rintro ⟨j,_,rfl⟩
      change (ω^j.val)^q = 1
      rw [← pow_mul,mul_comm j.val q,pow_mul,hω.pow_eq_one,one_pow]
    · intro hw
      obtain ⟨j,hj,he⟩ := hω.eq_pow_of_pow_eq_one hw
      exact ⟨⟨j,hj⟩,Finset.mem_univ _,he⟩
  have hpoly := Polynomial.X_pow_sub_one_eq_prod hq hω
  rw [← himg,Finset.prod_image] at hpoly
  swap
  · intro i _ j _ h
    exact Fin.ext (hω.pow_inj i.isLt j.isLt h)
  by_cases ha : a = 0
  · simp [ha,zero_pow hq.ne']
  let b := -a
  have hb : b ≠ 0 := neg_ne_zero.mpr ha
  have he := congrArg (Polynomial.eval b⁻¹) hpoly
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_prod,Polynomial.eval_C] at he
  have hterm (j : Fin q) : b * (b⁻¹ - f j) = 1+a*ω^j.val := by
    rw [mul_sub,mul_inv_cancel₀ hb]
    simp [b,f,sub_eq_add_neg]
  calc
    _ = ∏ j : Fin q, b * (b⁻¹-f j) := by simp_rw [hterm]
    _ = b^q * (b⁻¹^q - 1) := by rw [Finset.prod_mul_distrib, ← he]; simp
    _ = 1-(-a)^q := by rw [mul_sub,← mul_pow,mul_inv_cancel₀ hb,one_pow,mul_one]

#print axioms eastCircuit_eq_highest_east
#print axioms root_binomial_product

end ExtendedHarper
