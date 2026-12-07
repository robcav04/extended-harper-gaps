import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import ExtendedHarper.AmplitudeCofactor

/-! Finite product identities of §3.1: the detunings at the free crossing, the
full-period cofactor, and the factorisation of the forward crossing `L(θ)`. -/

noncomputable section
open scoped BigOperators
namespace ExtendedHarper

/-- Factoring the free scalar energy equation at a retained root. -/
theorem detuning_factor (C E z a b : ℂ) (hz : z ≠ 0)
    (hs : C*(a+b) = E) (hp : a*b = 1) :
    E-C*(z+z⁻¹) = -C*(z-a)*(z-b)/z := by
  field_simp
  linear_combination z * (-hs) + C * hp

/-- The factor at an intermediate mode, in unit-circle bond form. -/
theorem detuning_factor_norm (C : ℝ) (E a b ω : ℂ) (ν h : ℕ)
    (hC : 0 ≤ C) (hν : ν ≤ h) (ha : ‖a‖ = 1) (hω : ‖ω‖ = 1)
    (hb : b = a*ω^h) (hs : (C : ℂ)*(a+b)=E) (hp : a*b=1) :
    let z := a*ω^ν
    ‖E-(C : ℂ)*(z+z⁻¹)‖ = C*‖1-ω^ν‖*‖1-ω^(h-ν)‖ := by
  intro z
  have hz : ‖z‖ = 1 := by simp [z,norm_mul,norm_pow,ha,hω]
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz];norm_num)
  have hza : z-a = -(a*(1-ω^ν)) := by dsimp [z]; ring
  have hzb : z-b = z*(1-ω^(h-ν)) := by
    rw [hb]
    have he : ω^h = ω^ν*ω^(h-ν) := by rw [← pow_add, Nat.add_sub_of_le hν]
    rw [he]
    dsimp [z]
    ring
  rw [detuning_factor _ _ _ _ _ hzne hs hp,hza,hzb,norm_div]
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC,ha,hz,
    one_mul,div_one]

/-- The two lists of detuning factors are reversals of each other, so the
absolute product is the square of the product of cut bonds. -/
theorem detuning_product_norm (C : ℝ) (E a b ω : ℂ) (h : ℕ) (hh : 0 < h)
    (hC : 0 ≤ C) (ha : ‖a‖ = 1) (hω : ‖ω‖ = 1)
    (hb : b = a*ω^h) (hs : (C : ℂ)*(a+b)=E) (hp : a*b=1) :
    (∏ ν ∈ Finset.Ico 1 h,
      ‖E-(C : ℂ)*(a*ω^ν+(a*ω^ν)⁻¹)‖) =
      C^(h-1)*(∏ ν ∈ Finset.Ico 1 h, ‖1-ω^ν‖)^2 := by
  have hrev : (∏ ν ∈ Finset.Ico 1 h, ‖1-ω^(h-ν)‖) =
      ∏ ν ∈ Finset.Ico 1 h, ‖1-ω^ν‖ := by
    simpa only [Nat.add_sub_cancel_left,Nat.add_sub_cancel] using
      (Finset.prod_Ico_reflect (fun ν => ‖1-ω^ν‖) 1 (m := h) (n := h) (Nat.le_succ h))
  calc
    _ = ∏ ν ∈ Finset.Ico 1 h, C*‖1-ω^ν‖*‖1-ω^(h-ν)‖ := by
      apply Finset.prod_congr rfl
      intro ν hν
      exact detuning_factor_norm C E a b ω ν h hC (Finset.mem_Ico.mp hν).2.le ha hω hb hs hp
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Nat.card_Ico,hrev]; ring

/-- The product of the intermediate detunings of the free chain, in the harmonic
indexing of §3.1. -/
theorem row_detuning_product (w C : ℝ) (R : ℤ) (h : ℕ) (hh : 0 < h)
    (hC : 0 ≤ C) :
    let ω := Reflection.phase (2*w)
    let E (ν : ℤ) := rowFreeEnergy w R h C ν
    (∏ ν ∈ Finset.Ico 1 h, |E 0-E ν|) =
      C^(h-1)*(∏ ν ∈ Finset.Ico 1 h, ‖1-ω^ν‖)^2 := by
  intro ω E
  let a := Reflection.phase (harmonicMomentum w R h 0)
  let b := Reflection.phase (harmonicMomentum w R h (h : ℤ))
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hν (ν : ℕ) : a*ω^ν = Reflection.phase (harmonicMomentum w R h (ν : ℤ)) := by
    dsimp [a,ω]
    rw [Reflection.phase_pow,← Reflection.phase_add]
    congr 1
    dsimp [harmonicMomentum]
    push_cast
    ring
  have hprod : a*b = 1 := by
    dsimp [a,b]
    rw [← Reflection.phase_add]
    have he : harmonicMomentum w R h 0+harmonicMomentum w R h (h : ℤ) =
        (R : ℝ)*(2*Real.pi) := by simp [harmonicMomentum]; ring
    rw [he]
    unfold Reflection.phase
    convert Complex.exp_int_mul_two_pi_mul_I R using 2
    push_cast
    ring
  have hb : b = a*ω^h := (hν h).symm
  have hane : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha];norm_num)
  have hinv : a⁻¹ = b := calc
    a⁻¹ = a⁻¹*1 := by simp
    _ = a⁻¹*(a*b) := by rw [hprod]
    _ = b := by rw [←mul_assoc,inv_mul_cancel₀ hane,one_mul]
  have hsum : (C : ℂ)*(a+b) = (E 0 : ℂ) := by
    rw [← hinv]
    dsimp [a,E,rowFreeEnergy]
    rw [Reflection.phase_add_inverse]
    push_cast
    ring
  rw [← detuning_product_norm C (E 0 : ℂ) a b ω h hh hC ha hω hb hsum hprod]
  apply Finset.prod_congr rfl
  intro ν _
  have he : (E (ν : ℤ) : ℂ) =
      (C : ℂ)*(2*(Real.cos (harmonicMomentum w R h (ν : ℤ)) : ℂ)) := by
    dsimp [E,rowFreeEnergy]
    push_cast
    ring
  rw [hν,Reflection.phase_add_inverse,←he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

/-- The stated pair of axial-style factors inside the reflected forward hop. -/
theorem forward_double_factor (u v r₁ r₂ y z : ℂ)
    (hprod : r₁*r₂=u*v) (hsum : r₁+r₂=y)
    (hz : z ≠ 0) (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) :
    y+u*z+v/z = (v/z)*(1+u*z/r₁)*(1+u*z/r₂) := by
  field_simp
  rw [← hsum]
  linear_combination (r₁+r₂+u*z) * z * hprod

/-- On a full reduced period the cut bond product is the period order. -/
theorem cut_bond_product_primitive (q : ℕ) (hq : 0 < q) (ω : ℂ)
    (hω : IsPrimitiveRoot ω q) :
    (∏ ν ∈ Finset.Ico 1 q, ‖1-ω^ν‖) = q := by
  obtain ⟨n,rfl⟩ : ∃ n, q=n+1 := ⟨q-1,by omega⟩
  rw [Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel,add_comm 1]
  rw [← norm_prod, hω.prod_one_sub_pow_eq_order]
  simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (n+1)

theorem one_factor_cancellation (x s : ℝ) (z : ℂ) :
    (s : ℂ)*((x : ℂ)+(x : ℂ)*z) = ((s*x : ℝ) : ℂ)*(1+z) := by
  push_cast
  ring

/-- The formula for the larger quadratic-root modulus. -/
def rootRadius (t p : ℝ) : ℝ :=
  if 0 ≤ t^2-4*p then (|t|+Real.sqrt (t^2-4*p))/2 else Real.sqrt p

theorem rootRadius_mono_abs (p t u : ℝ) (h : |t| ≤ |u|) :
    rootRadius t p ≤ rootRadius u p := by
  have hs : t^2 ≤ u^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) h 2
  unfold rootRadius
  split_ifs with ht hu
  · have hm := Real.sqrt_le_sqrt (show t^2-4*p ≤ u^2-4*p by linarith)
    linarith
  · linarith
  · have : Real.sqrt p ≤ |u|/2 :=
      (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_abs u]⟩)
    linarith [Real.sqrt_nonneg (u^2-4*p)]
  · exact le_rfl

theorem rootRadius_diag (c d : ℝ) :
    rootRadius (c+d) (c*d) = max |c| |d| := by
  have he : (c+d)^2-4*(c*d) = (c-d)^2 := by ring
  rw [rootRadius,he,if_pos (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rcases le_total 0 (c+d) with hsum|hsum <;>
    rcases le_total 0 (c-d) with hdif|hdif
  · rw [abs_of_nonneg hsum,abs_of_nonneg hdif]
    have hc : 0 ≤ c := by linarith
    have hm : |d| ≤ c := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonneg hc,max_eq_left hm]
    ring
  · rw [abs_of_nonneg hsum,abs_of_nonpos hdif]
    have hd : 0 ≤ d := by linarith
    have hm : |c| ≤ d := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonneg hd,max_eq_right hm]
    ring
  · rw [abs_of_nonpos hsum,abs_of_nonneg hdif]
    have hd : d ≤ 0 := by linarith
    have hm : |c| ≤ -d := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonpos hd,max_eq_right hm]
    ring
  · rw [abs_of_nonpos hsum,abs_of_nonpos hdif]
    have hc : c ≤ 0 := by linarith
    have hm : |d| ≤ -c := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonpos hc,max_eq_left hm]
    ring

theorem rootRadius_eq_max_norm (t p : ℝ) (u v : ℂ)
    (ht : u+v = (t : ℂ)) (hp : u*v = (p : ℂ)) :
    rootRadius t p = max ‖u‖ ‖v‖ := by
  have htr : u.re+v.re = t := by simpa using congrArg Complex.re ht
  have hti : u.im+v.im = 0 := by simpa using congrArg Complex.im ht
  have hpr : u.re*v.re-u.im*v.im = p := by simpa only [Complex.mul_re,Complex.ofReal_re] using congrArg Complex.re hp
  have hpi : u.re*v.im+u.im*v.re = 0 := by simpa only [Complex.mul_im,Complex.ofReal_im] using congrArg Complex.im hp
  by_cases hi : u.im = 0
  · have hj : v.im = 0 := by linarith
    have hu : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [hi])
    have hv : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [hj])
    have hh : u.re*v.re = p := by simpa only [hi,zero_mul,sub_zero] using hpr
    calc
      _ = rootRadius (u.re+v.re) (u.re*v.re) := by rw [htr,hh]
      _ = _ := by
        rw [rootRadius_diag]
        nth_rw 2 [hu]
        nth_rw 2 [hv]
        simp [Complex.norm_real,Real.norm_eq_abs]
  · have hji : v.im = -u.im := by linarith
    have he : u.re = v.re := by
      have hz : u.im*(v.re-u.re)=0 := by rw [hji] at hpi; nlinarith only [hpi]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi)).symm
    have hpp : u.re^2+u.im^2 = p := by rw [← he,hji] at hpr; nlinarith only [hpr]
    have hdis : t^2-4*p < 0 := by
      rw [← htr,← he,← hpp]
      nlinarith [sq_pos_of_ne_zero hi]
    have hnu : ‖u‖ = Real.sqrt p := by
      rw [Complex.norm_eq_sqrt_sq_add_sq,hpp]
    have hnv : ‖v‖ = Real.sqrt p := by
      rw [Complex.norm_eq_sqrt_sq_add_sq,← he,hji,neg_sq,hpp]
    rw [rootRadius,if_neg hdis.not_ge,hnu,hnv,max_self]

private theorem rootRadius_abs (t p : ℝ) :
    rootRadius |t| p = rootRadius t p := by
  simp only [rootRadius,sq_abs,abs_abs]

/-- The largest original hopping combination is exactly the one with
maximal quadratic-root radius, including ties and conjugate roots. -/
theorem restoringC_eq_largest_root_radius (t : Hoppings) :
    restoringC t = max (rootRadius t.east (t.southeast*t.northeast))
      (max (rootRadius t.north (t.southeast*t.northeast))
        (rootRadius (t.southeast+t.northeast) (t.southeast*t.northeast))) := by
  let p := t.southeast*t.northeast
  have hm : 0 ≤ magnitude t := (abs_nonneg _).trans (le_max_left _ _)
  have he : restoringC t = rootRadius (magnitude t) p := by
    unfold restoringC rootRadius
    have h := restoring_discriminant_nonneg t
    have hp0 : 0 ≤ (magnitude t)^2-4*p := by dsimp [p]; nlinarith only [h]
    rw [ite_eq_left hp0,abs_of_nonneg hm]
    dsimp [p]
    congr 2
    ring
  have hmax (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      rootRadius (max a b) p = max (rootRadius a p) (rootRadius b p) := by
    rcases le_total a b with h|h
    · rw [max_eq_right h, max_eq_right]
      exact rootRadius_mono_abs p a b (by rwa [abs_of_nonneg ha,abs_of_nonneg hb])
    · rw [max_eq_left h, max_eq_left]
      exact rootRadius_mono_abs p b a (by rwa [abs_of_nonneg hb,abs_of_nonneg ha])
  rw [he]
  change rootRadius (max |t.east| (max |t.north| |t.southeast+t.northeast|)) p = _
  rw [hmax _ _ (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _)),
    hmax _ _ (abs_nonneg _) (abs_nonneg _), rootRadius_abs, rootRadius_abs,
    rootRadius_abs]

/-- The two original-row paths at h=2: the detuned pair of single
hops and the direct northeast hop add to the printed mark. Here η is
the common sign (-1)^R; spelling out the signed sine and cosine makes
the algebra valid even without restricting η to signs. -/
theorem weakReflection_two_routes (C D x y w η : ℝ)
    (hΔ : ((-4*η*C*(Real.sin w)^2 : ℝ) : ℂ) ≠ 0) :
    let Δ : ℂ := ((-4*η*C*(Real.sin w)^2 : ℝ) : ℂ)
    (((y : ℂ)+(η*x : ℝ)*Reflection.phase (-w)) *
      ((y : ℂ)+(η*x : ℝ)*Reflection.phase w))/Δ + ((η*D : ℝ) : ℂ) =
      (((y+η*x*Real.cos w)^2+(x^2-4*C*D)*(η*Real.sin w)^2 : ℝ) : ℂ)/Δ := by
  intro Δ
  apply (eq_div_iff hΔ).2
  rw [add_mul,div_mul_cancel₀ _ hΔ]
  have hsum := Reflection.phase_add_inverse w
  rw [Reflection.phase_inv] at hsum
  have hpair : Reflection.phase w * Reflection.phase (-w) = 1 := by
    rw [← Reflection.phase_add,add_neg_cancel]
    simp [Reflection.phase]
  have htrig := congrArg (fun r : ℝ => (r : ℂ)) (Real.sin_sq_add_cos_sq w)
  simp only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one] at htrig
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  linear_combination ((η : ℂ)*(x : ℂ)*(y : ℂ))*hsum +
    (((η : ℂ)*(x : ℂ))^2)*hpair - (((η : ℂ)*(x : ℂ))^2)*htrig

end ExtendedHarper
