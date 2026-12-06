import ExtendedHarper.RationalEastCircuit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The two binomials in the east circuit and its pure axial
coefficient. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory

theorem eastCircuitBond_factor {C D x s : ℝ} (hC : 0 < C) (u v : ℂ)
    (hs : u+v=(x : ℂ)) (hp : u*v=((C*D : ℝ) : ℂ)) (r : ℝ) :
    eastCircuitBond C D x s r =
      (C : ℂ) * Reflection.phase (-r) *
        (1+(s : ℂ)*u/C*Reflection.phase r) * (1+(s : ℂ)*v/C*Reflection.phase r) := by
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have he : Reflection.phase (-r)*Reflection.phase r = 1 := by
    rw [← Reflection.phase_add,neg_add_cancel]
    simp [Reflection.phase]
  unfold eastCircuitBond
  push_cast at hp ⊢
  symm
  calc
    _ = (C : ℂ)*Reflection.phase (-r) + (s : ℂ)*(u+v)*(Reflection.phase (-r)*Reflection.phase r) +
        ((s : ℂ)^2/C)*(u*v)*Reflection.phase r*(Reflection.phase (-r)*Reflection.phase r) := by
      field_simp
      ring
    _ = _ := by
      rw [he,hs,hp]
      field_simp
      ring

def eastBaseAngle (p : ℤ) (q : ℕ) : ℝ := Real.pi*rationalFlux p q

def eastBinomialPower (p : ℤ) (q : ℕ) (C s : ℝ) (u : ℂ) : ℂ :=
  (-((s : ℂ)*u/C*Reflection.phase (eastBaseAngle p q)))^q

theorem eastCircuit_binomial (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : Int.gcd (q : ℤ) p = 1)
    (C s φ : ℝ) (u : ℂ) :
    (∏ j : Fin q, (1+(s : ℂ)*u/C*Reflection.phase (eastCircuitAngle p q φ j))) =
      1-eastBinomialPower p q C s u*Reflection.phase ((q : ℝ)*φ) := by
  let ω := Reflection.phase (2*Real.pi*rationalFlux p q)
  have hf (j : Fin q) : Reflection.phase (eastCircuitAngle p q φ j) =
      Reflection.phase (eastBaseAngle p q) * Reflection.phase φ * ω^j.val := by
    unfold eastCircuitAngle eastBaseAngle ω
    rw [Reflection.phase_pow,← Reflection.phase_add,← Reflection.phase_add]
    congr 1
    ring
  simp_rw [hf, ← mul_assoc]
  rw [root_binomial_product hq (rationalWrapRoot_primitive p q hq hpq)]
  unfold eastBinomialPower
  rw [← neg_mul, mul_pow, Reflection.phase_pow]

private theorem eastCircuit_prefactor (p : ℤ) (q : ℕ) (φ : ℝ) :
    (∏ j : Fin q, Reflection.phase (-eastCircuitAngle p q φ j)) =
      (∏ j : Fin q, Reflection.phase (-eastCircuitAngle p q 0 j)) *
        Reflection.phase (-(q : ℝ)*φ) := by
  have h (j : Fin q) :
      Reflection.phase (-eastCircuitAngle p q φ j) =
        Reflection.phase (-eastCircuitAngle p q 0 j) * Reflection.phase (-φ) := by
    rw [← Reflection.phase_add]
    unfold eastCircuitAngle
    congr 1
    ring
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Reflection.phase_pow]
  rw [mul_neg,neg_mul]

def eastCircuitPrefactor (p : ℤ) (q : ℕ) (hq : 0 < q) (C : ℝ) : ℂ :=
  Equiv.Perm.sign (blockSiteShift q hq 1) •
    ((-(C : ℂ))^q * ∏ j : Fin q, Reflection.phase (-eastCircuitAngle p q 0 j))

theorem eastCircuitPrefactor_norm (p : ℤ) (q : ℕ) (hq : 0 < q) {C : ℝ} (hC : 0 < C) :
    ‖eastCircuitPrefactor p q hq C‖ = C^q := by
  unfold eastCircuitPrefactor
  rw [Units.smul_def,norm_zsmul (𝕜 := ℝ),Real.norm_eq_abs,← Int.cast_abs,
    Equiv.Perm.sign_abs,Int.cast_one,one_mul,Complex.norm_mul,norm_prod,norm_pow,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  simp [phase_norm]

theorem eastCircuit_highest_explicit (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : Int.gcd (q : ℤ) p = 1)
    {C D x y s : ℝ} (hC : 0 < C) (u v : ℂ) (hs : u+v=(x : ℂ))
    (hp : u*v=((C*D : ℝ) : ℂ)) (φ : ℝ) (z : ℂ) :
    (∑ j ∈ windingRange q, windingCoefficient p q hq (restoringHops C D x y s) z (q : ℤ) j *
      Reflection.phase ((j : ℝ)*φ)) =
      eastCircuitPrefactor p q hq C *
        (Reflection.phase (-(q : ℝ)*φ) - (eastBinomialPower p q C s u+eastBinomialPower p q C s v) +
          eastBinomialPower p q C s u*eastBinomialPower p q C s v*Reflection.phase ((q : ℝ)*φ)) := by
  rw [eastCircuit_eq_highest_east,eastCircuitPrefactor,smul_mul_assoc]
  have he : Reflection.phase (-(q : ℝ)*φ) * Reflection.phase ((q : ℝ)*φ) = 1 := by
    rw [← Reflection.phase_add,neg_mul,neg_add_cancel]
    simp [Reflection.phase]
  simp only [eastCircuitBond_factor hC u v hs hp,← neg_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,eastCircuit_binomial p q hq hpq,eastCircuit_prefactor p q φ]
  congr 1
  linear_combination
    (-(C : ℂ))^q*(∏ j : Fin q, Reflection.phase (-eastCircuitAngle p q 0 j)) *
      (-(eastBinomialPower p q C s u+eastBinomialPower p q C s v) +
        eastBinomialPower p q C s u*eastBinomialPower p q C s v*Reflection.phase ((q : ℝ)*φ)) * he

theorem windingCoefficient_east_exact (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (u v : ℂ)
    (hs : u+v=(x : ℂ)) (hp : u*v=((C*D : ℝ) : ℂ)) (z : ℂ) :
    windingCoefficient p q hq (restoringHops C D x y s) z (q : ℤ) 0 =
      -(eastCircuitPrefactor p q hq C *
        (eastBinomialPower p q C s u + eastBinomialPower p q C s v)) := by
  let a := eastCircuitPrefactor p q hq C
  let b := eastBinomialPower p q C s u
  let c := eastBinomialPower p q C s v
  have h0 : (0 : ℤ) ∈ windingRange q := Finset.mem_Icc.mpr (by omega)
  have hφ (t : ℝ) :
      (∑ j ∈ windingRange q, windingCoefficient p q hq (restoringHops C D x y s) z (q : ℤ) j *
        Reflection.phase ((j : ℝ)*t)) =
        a * Reflection.phase (((-(q : ℤ) : ℤ) : ℝ)*t) +
          (-(a*(b+c))) * Reflection.phase ((↑(0 : ℤ) : ℝ)*t) +
          (a*b*c) * Reflection.phase ((↑(q : ℤ) : ℝ)*t) := by
    rw [eastCircuit_highest_explicit p q hq hpq hC u v hs hp]
    simp only [Int.cast_neg,Int.cast_natCast,Int.cast_zero,zero_mul]
    have h : Reflection.phase 0 = 1 := by simp [Reflection.phase]
    rw [h]
    unfold a b c
    ring
  have he := momentum_extract (windingRange q)
    (windingCoefficient p q hq (restoringHops C D x y s) z (q : ℤ)) 0 h0
  simp only [neg_zero,Int.cast_zero,zero_mul,Reflection.phase,Complex.ofReal_zero,
    Complex.exp_zero,mul_one] at he
  -- Restore the phase notation locally after removing the zero multiplier.
  change (∫ t, ∑ j ∈ windingRange q,
    windingCoefficient p q hq (restoringHops C D x y s) z (q : ℤ) j *
      Reflection.phase ((j : ℝ)*t) ∂freeMomentumMeasure) = _ at he
  rw [← he]
  simp_rw [hφ]
  have ha := windingIntegrable a (-(q : ℤ))
  have hb := windingIntegrable (-(a*(b+c))) 0
  have hc := windingIntegrable (a*b*c) (q : ℤ)
  let fa (t : ℝ) := a * Reflection.phase (((-(q : ℤ) : ℤ) : ℝ)*t)
  let fb (t : ℝ) := (-(a*(b+c))) * Reflection.phase ((↑(0 : ℤ) : ℝ)*t)
  let fc (t : ℝ) := (a*b*c) * Reflection.phase ((↑(q : ℤ) : ℝ)*t)
  change (∫ t, (fa+fb) t+fc t ∂freeMomentumMeasure) = _
  rw [integral_add (show Integrable (fa+fb) freeMomentumMeasure from ha.add hb)
    (show Integrable fc freeMomentumMeasure from hc)]
  change (∫ t, fa t+fb t ∂freeMomentumMeasure) + (∫ t, fc t ∂freeMomentumMeasure) = _
  rw [integral_add (show Integrable fa freeMomentumMeasure from ha)
    (show Integrable fb freeMomentumMeasure from hb)]
  unfold fa fb fc
  simp_rw [integral_const_mul,freeMomentum_character_integral]
  simp [hq.ne',a,b,c]

theorem eastBinomialPower_bound (p : ℤ) (q : ℕ) {C s : ℝ} (hC : 0 < C)
    (u : ℂ) (hu : ‖(s : ℂ)*u‖ ≤ C) :
    ‖eastBinomialPower p q C s u‖ ≤ 1 := by
  simp only [eastBinomialPower,norm_pow,norm_neg,Complex.norm_mul,phase_norm,mul_one,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  have h := (div_le_one hC).mpr hu
  rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  exact pow_le_one₀ (by positivity) h

theorem windingCoefficient_east_bound (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (z : ℂ) :
    ‖windingCoefficient p q hq (restoringHops C D x y s) z (q : ℤ) 0‖ ≤ 2*C^q := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((x : ℂ)^2-4*(C : ℂ)*D) zero_lt_two
  let u : ℂ := ((x : ℂ)+r)/2
  let v : ℂ := ((x : ℂ)-r)/2
  have huv : u+v=(x : ℂ) := by unfold u v; ring
  have hprod : u*v=((C*D : ℝ) : ℂ) := by
    unfold u v
    push_cast
    linear_combination -hr/4
  obtain ⟨hu,hv⟩ := restoring_root_norm_le hC hD hx huv hprod
  rw [windingCoefficient_east_exact p q hq hpq hC u v huv hprod,norm_neg,Complex.norm_mul,
    eastCircuitPrefactor_norm p q hq hC]
  have hroot (r : ℂ) (hr : ‖r‖ ≤ C) : ‖(s : ℂ)*r‖ ≤ C := by
    rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    calc
      s * ‖r‖ ≤ 1 * ‖r‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ ≤ C := by simpa using hr
  have hb := eastBinomialPower_bound p q hC u (hroot u hu)
  have hc := eastBinomialPower_bound p q hC v (hroot v hv)
  calc
    _ ≤ C^q*(1+1) := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb hc)) (by positivity)
    _ = _ := by ring

#print axioms eastCircuit_highest_explicit
#print axioms windingCoefficient_east_bound

end ExtendedHarper
