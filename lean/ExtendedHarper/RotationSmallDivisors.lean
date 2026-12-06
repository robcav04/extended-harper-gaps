import ExtendedHarper.OrbitFejer
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Spacing from a single reduced rational approximation, with no
Diophantine restriction on the limiting frequency. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix
set_option maxHeartbeats 800000

theorem rational_approximant_circle_separation (ω : ℝ) {a : ℤ} {q : ℕ}
    (hq : 0 < q) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    {m : ℤ} (hm : m ≠ 0) (hmq : 2*m.natAbs ≤ q) :
    1/(2*(q : ℝ)) ≤ ‖(((m : ℝ)*ω : ℝ) : UnitAddCircle)‖ := by
  let r : ℤ := round ((m : ℝ)*ω)
  let b : ℤ := m*a-r*q
  have hm' : m.natAbs < q := by omega
  have hqd : ¬ (q : ℤ) ∣ m := fun h => by
    have hh := Int.natAbs_le_of_dvd_ne_zero h hm
    simp only [Int.natAbs_natCast] at hh
    omega
  have hb : b ≠ 0 := by
    intro h
    apply hqd
    apply Int.dvd_of_dvd_mul_right_of_gcd_one _ hc
    use r
    dsimp only [b] at h
    rw [mul_comm] at h
    linarith only [h,show (r : ℤ)*(q : ℤ) = (q : ℤ)*r by ring]
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hb' : 1 ≤ |(b : ℝ)| := by
    have h : (1 : ℤ) ≤ |b| := by have := abs_pos.mpr hb; omega
    exact_mod_cast h
  have he : (b : ℝ) = (q : ℝ)*((m : ℝ)*(a/(q : ℝ))-r) := by
    dsimp only [b]
    push_cast
    field_simp
  rw [he,abs_mul,abs_of_pos hq'] at hb'
  have hlow : (1 : ℝ)/q ≤ |(m : ℝ)*(a/(q : ℝ))-r| :=
    (div_le_iff₀ hq').mpr (by linarith only [hb',show (q : ℝ)*|(m : ℝ)*(a/(q : ℝ))-r| =
      |(m : ℝ)*(a/(q : ℝ))-r| *(q : ℝ) by ring])
  have hmreal : (m.natAbs : ℝ) ≤ (q : ℝ)/2 := by
    have hcast : (2 : ℝ)*(m.natAbs : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmq
    linarith
  have he' : |(m : ℝ)*ω - (m : ℝ)*(a/(q : ℝ))| ≤ 1/(2*(q : ℝ)) := by
    rw [← mul_sub,abs_mul]
    have hab : |(m : ℝ)| = (m.natAbs : ℝ) := by
      obtain ⟨j,rfl | rfl⟩ := m.eq_nat_or_neg <;> simp
    rw [hab]
    calc
      _ ≤ ((q : ℝ)/2)*((q : ℝ)⁻¹^2) :=
        mul_le_mul hmreal hω.le (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have ht : |(m : ℝ)*(a/(q : ℝ))-r| ≤
      |(m : ℝ)*ω-r|+|(m : ℝ)*ω-(m : ℝ)*(a/(q : ℝ))| := by
    have heq : (m : ℝ)*(a/(q : ℝ))-r =
        ((m : ℝ)*ω-r)-((m : ℝ)*ω-(m : ℝ)*(a/(q : ℝ))) := by ring
    rw [heq]
    exact abs_sub _ _
  rw [UnitAddCircle.norm_eq]
  change _ ≤ |(m : ℝ)*ω-r|
  have hv : (1 : ℝ)/(q : ℝ) = 2*(1/(2*(q : ℝ))) := by ring
  linarith only [hlow,he',ht,hv]

theorem rational_approximant_circle_pair_separation (ω : ℝ) {a : ℤ} {q : ℕ}
    (hq : 0 < q) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    {k l : ℤ} (hkl : k ≠ l) (hd : 2*(k-l).natAbs ≤ q) :
    1/(2*(q : ℝ)) ≤ dist (((k : ℝ)*ω : ℝ) : UnitAddCircle) (((l : ℝ)*ω : ℝ) : UnitAddCircle) := by
  rw [dist_eq_norm,← QuotientAddGroup.mk_sub]
  simpa only [Int.cast_sub,sub_mul] using
    (rational_approximant_circle_separation ω hq hc hω (sub_ne_zero.mpr hkl) hd)

#print axioms rational_approximant_circle_pair_separation

theorem phase_character_sub_one_lower (m : ℤ) (ω : ℝ) :
    4 * ‖(((m : ℝ)*ω : ℝ) : UnitAddCircle)‖ ≤
      ‖fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle)) - 1‖ := by
  let u : ℝ := (m : ℝ)*ω
  let r : ℤ := round u
  let e := u-r
  have he : |e| ≤ 1/2 := abs_sub_round u
  have harg : |Real.pi*e| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]
  have hsin := Real.mul_abs_le_abs_sin harg
  rw [abs_mul,abs_of_pos Real.pi_pos] at hsin
  have hs : 2*|e| ≤ |Real.sin (Real.pi*e)| := by
    convert hsin using 1
    field_simp [Real.pi_ne_zero]
  have hchar : fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle)) =
      Complex.exp (Complex.I*((2*Real.pi*u : ℝ) : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    unfold u
    simp only [PhasePeriod,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hchar' : Complex.exp (Complex.I*((2*Real.pi*u : ℝ) : ℂ)) =
      Complex.exp (Complex.I*((2*Real.pi*e : ℝ) : ℂ)) := by
    have hmul : Complex.I*((2*Real.pi*u : ℝ) : ℂ) =
        Complex.I*((2*Real.pi*e : ℝ) : ℂ) + (r : ℂ)*(2*Real.pi*Complex.I) := by
      simp [e,Complex.ofReal_sub]
      ring
    rw [hmul,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [UnitAddCircle.norm_eq,hchar,hchar',Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),show 2*Real.pi*e/2 = Real.pi*e by ring]
  change 4*|e| ≤ 2*|Real.sin (Real.pi*e)|
  linarith

theorem rational_approximant_character_lower (ω : ℝ) {a : ℤ} {q : ℕ}
    (hq : 0 < q) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    {m : ℤ} (hm : m ≠ 0) (hmq : 2*m.natAbs ≤ q) :
    2/(q : ℝ) ≤ ‖fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle)) - 1‖ := by
  have h := mul_le_mul_of_nonneg_left (rational_approximant_circle_separation ω hq hc hω hm hmq)
    (show (0 : ℝ) ≤ 4 by norm_num)
  exact (le_of_eq (by ring : (2 : ℝ)/(q : ℝ) = 4*(1/(2*(q : ℝ))))).trans
    (h.trans (phase_character_sub_one_lower m ω))

#print axioms rational_approximant_character_lower
end ExtendedHarper
