import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Topology.Order.LiminfLimsup
import ExtendedHarper.ScaleContinuedFraction

/-! The golden flux `α = (√5 - 1)/2` of Remark 1.2: irrational, badly approximable, and
in DC. -/

noncomputable section
namespace ExtendedHarper

open Filter Topology GenContFract

def goldenFlux : ℝ := (Real.sqrt 5 - 1)/2

theorem goldenFlux_properties :
    Irrational goldenFlux ∧ 0 < goldenFlux ∧
      goldenFlux < 1 := by
  have he : goldenFlux = Real.goldenRatio-1 := by
    unfold goldenFlux Real.goldenRatio
    ring
  rw [he]
  exact ⟨(by simpa using (irrational_sub_natCast_iff (n := 1)).mpr Real.goldenRatio_irrational),
    by linarith [Real.one_lt_goldenRatio], by linarith [Real.goldenRatio_lt_two]⟩

/-- The quadratic irrational avoids every rational p/q by at least a
constant times q⁻², via the integer norm of the error. -/
theorem goldenFlux_badly_approximable (p : ℤ) (q : ℕ) (hq : 0 < q) :
    1 / (4 * (q : ℝ)^2) ≤ |goldenFlux - (p : ℝ)/(q : ℝ)| := by
  let a := goldenFlux
  let b := Real.goldenRatio
  let x : ℝ := p
  let y : ℝ := q
  let δ := |a-x/y|
  have hy : 0 < y := Nat.cast_pos.mpr hq
  have hy1 : 1 ≤ y := by
    change 1 ≤ (q : ℝ)
    exact_mod_cast (show 1 ≤ q by omega)
  have ha := goldenFlux_properties
  have hb : Irrational b := Real.goldenRatio_irrational
  have hab : b - a = 1 := by dsimp [a,b,goldenFlux,Real.goldenRatio]; ring
  have hprod : a*b = 1 := by
    have hs : (Real.sqrt 5)^2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    dsimp [a,b,goldenFlux,Real.goldenRatio]
    nlinarith
  have hfactor :
      (x-y*a)*(x+y*b) = ((p^2+p*(q : ℤ)-(q : ℤ)^2 : ℤ) : ℝ) := by
    push_cast
    calc
      (x-y*a)*(x+y*b) = x^2+x*y*(b-a)-y^2*(a*b) := by ring
      _ = _ := by rw [hab,hprod]; simp [x,y]
  have ha_ne : x-y*a ≠ 0 := by
    intro hz
    apply ha.1.ne_rational p (q : ℤ)
    push_cast
    apply (eq_div_iff hy.ne').2
    linarith
  have hb_ne : x+y*b ≠ 0 := by
    intro hz
    apply hb.ne_rational (-p) (q : ℤ)
    push_cast
    apply (eq_div_iff hy.ne').2
    linarith
  have hnorm_int : p^2+p*(q : ℤ)-(q : ℤ)^2 ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at hfactor
    exact (mul_ne_zero ha_ne hb_ne) hfactor
  have hnorm : 1 ≤ |x-y*a| * |x+y*b| := by
    rw [← abs_mul, hfactor, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hnorm_int
  have h₁ : |x-y*a| = y*δ := by
    have hh : x-y*a = -(y*(a-x/y)) := by
      field_simp [hy.ne']; ring
    rw [hh, abs_neg, abs_mul, abs_of_pos hy]
  by_cases hδ : δ ≤ 1
  · have h₂ : |x+y*b| ≤ 4*y := calc
      _ = |(x-y*a)+y*(a+b)| := by congr 1; ring
      _ ≤ |x-y*a| + |y*(a+b)| := abs_add_le _ _
      _ ≤ _ := by
        rw [h₁, abs_mul, abs_of_pos hy, abs_of_nonneg (by linarith [ha.2.1, Real.goldenRatio_pos] : 0 ≤ a+b)]
        nlinarith [mul_le_mul_of_nonneg_left hδ hy.le,
          mul_le_mul_of_nonneg_left (show a+b ≤ 3 by linarith [ha.2.2,Real.goldenRatio_lt_two]) hy.le]
    have hbound := hnorm.trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
    rw [h₁] at hbound
    apply (div_le_iff₀ (by positivity : 0 < 4*(q : ℝ)^2)).2
    change 1 ≤ δ*(4*y^2)
    nlinarith
  · have h4 : (1:ℝ) ≤ 4*y^2 := by nlinarith
    change 1/(4*y^2) ≤ δ
    exact ((div_le_one (by positivity)).mpr h4).trans (le_of_lt (lt_of_not_ge hδ))

/-- The golden flux satisfies the DC condition of Remark 1.2: for its continued-fraction
denominators, `limsup log(q[n+1]) / q[n] = 0`. -/
theorem goldenFlux_DC :
    Filter.limsup (fun n : ℕ =>
      Real.log (scaleCFDenominator goldenFlux (n+1) : ℝ) /
        (scaleCFDenominator goldenFlux n : ℝ)) atTop = 0 := by
  let a := goldenFlux
  let q := scaleCFDenominator a
  have ha := goldenFlux_properties.1
  have hn : ¬(GenContFract.of a).Terminates := by
    intro ht
    obtain ⟨r,hr⟩ := GenContFract.exists_rat_eq_of_terminates ht
    exact ha ⟨r,hr.symm⟩
  have hq (n : ℕ) : 0 < (q n : ℝ) := Nat.cast_pos.mpr (scaleCFDenominator_pos a n)
  have hq1 (n : ℕ) : 1 ≤ (q n : ℝ) := by
    exact_mod_cast (show 1 ≤ q n from scaleCFDenominator_pos a n)
  have hratio (n : ℕ) : (q (n+1) : ℝ) ≤ 4*(q n : ℝ) := by
    have hlt := (goldenFlux_badly_approximable (scaleCFNumerator a n)
      (q n) (scaleCFDenominator_pos a n)).trans
      (scaleCF_neighbor_error a n (fun ht => hn ⟨n,ht⟩))
    have hh := (div_le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) (pow_pos (hq n) 2))
      (mul_pos (hq n) (hq (n+1)))).mp hlt
    exact le_of_mul_le_mul_left (by nlinarith only [hh]) (hq n)
  have hqt : Tendsto (fun n : ℕ => (q n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (scaleCF_den_tendsto_of_not_terminates a hn)
  have hlog : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hconst : Tendsto (fun n : ℕ => Real.log 4/(q n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hqt
  have hu : Tendsto (fun n : ℕ => Real.log (4*(q n : ℝ))/(q n : ℝ)) atTop (𝓝 0) := by
    convert (hconst.add (hlog.comp hqt)) using 1
    · ext n
      rw [Real.log_mul (by norm_num) (hq n).ne', add_div]
      rfl
    · simp
  apply Filter.Tendsto.limsup_eq
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => div_nonneg (Real.log_nonneg (hq1 (n+1))) (hq n).le)
    (fun n => div_le_div_of_nonneg_right (Real.log_le_log (hq (n+1)) (hratio n)) (hq n).le)

end ExtendedHarper

