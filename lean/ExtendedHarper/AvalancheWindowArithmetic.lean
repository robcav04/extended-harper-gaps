import ExtendedHarper.AvalancheScaleWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choose the radix and iteration count so the short window spans any
fixed exponential factor. Constants are kept separate from the analytic
estimate to allow smaller scales in the intermediate stages. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

theorem avalanche_radix_eventually {K κ c d B : ℝ}
    (hK : 2 ≤ K) (hd : 0 < d) (hck : 8*d ≤ c*κ) :
    ∃ J : ℕ, ∀ᶠ q : ℕ in atTop,
      ∃ R : ℕ, 2 ≤ R ∧
        ((2*R^2 : ℕ) : ℝ) ≤ Real.exp (c*κ*(q : ℝ)/2) ∧
        Real.exp (B*(q : ℝ)) < ((R^(J+2) : ℕ) : ℝ) ∧
        (22+8*Real.log K)*Real.exp (-c*κ*(q : ℝ)/2) +
          (Real.log (8*K)+5*Real.log K)/(R : ℝ) ≤
          (22+13*Real.log K+Real.log (8*K))*Real.exp (-d*(q : ℝ)/2) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*B/d)
  have hJ' : B < ((J : ℝ)+2)*(d/2) := by
    have h := (div_lt_iff₀ hd).mp hJ
    linarith only [h,hd]
  refine ⟨J,?_⟩
  have ht : Tendsto (fun q : ℕ => Real.exp (d*(q : ℝ)/2)) atTop atTop := by
    have ht' := tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < d/2)
    refine (Real.tendsto_exp_atTop.comp ht').congr (fun q => ?_)
    simp only [Function.comp_def]
    congr 1
    ring
  filter_upwards [ht.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℕ)] with q hq hq₀
  let z := Real.exp (d*(q : ℝ)/2)
  let R := ⌊Real.exp (d*(q : ℝ))⌋₊
  have hz : 2 ≤ z := hq
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq₀
  have hRupper : (R : ℝ) ≤ Real.exp (d*(q : ℝ)) := Nat.floor_le (Real.exp_nonneg _)
  have hzsq : z^2 = Real.exp (d*(q : ℝ)) := by
    dsimp [z]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hzlow : z ≤ (R : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.exp (d*(q : ℝ)))
    change Real.exp (d*(q : ℝ)) < (R : ℝ)+1 at h
    rw [← hzsq] at h
    nlinarith [sq_nonneg (z-2)]
  have hR₂ : 2 ≤ R := by exact_mod_cast hz.trans hzlow
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hL : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hL' : 0 ≤ Real.log (8*K) := Real.log_nonneg (by linarith)
  refine ⟨R,hR₂,?_,?_,?_⟩
  · push_cast
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R) hRupper 2
    have hexp : (Real.exp (d*(q : ℝ)))^2 = Real.exp (2*d*(q : ℝ)) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    have h₂ : 2 ≤ Real.exp (2*d*(q : ℝ)) :=
      hz.trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hd.le hqR.le]))
    calc
      _ ≤ 2*Real.exp (2*d*(q : ℝ)) := mul_le_mul_of_nonneg_left (hsq.trans_eq hexp) (by norm_num)
      _ ≤ Real.exp (2*d*(q : ℝ))*Real.exp (2*d*(q : ℝ)) :=
        mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hck hqR.le]
  · push_cast
    have h := mul_lt_mul_of_pos_right hJ' hqR
    have he : z^(J+2) = Real.exp (((J : ℝ)+2)*(d/2)*(q : ℝ)) := by
      dsimp [z]
      rw [← Real.exp_nat_mul]
      push_cast
      congr 1
      ring
    exact ((Real.exp_lt_exp.mpr h).trans_eq he.symm).trans_le (pow_le_pow_left₀ (by linarith) hzlow _)
  · have ha : Real.exp (-c*κ*(q : ℝ)/2) ≤ Real.exp (-d*(q : ℝ)/2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hck hqR.le, mul_nonneg hd.le hqR.le]
    have hb : (Real.log (8*K)+5*Real.log K)/(R : ℝ) ≤
        (Real.log (8*K)+5*Real.log K)*Real.exp (-d*(q : ℝ)/2) := by
      refine (div_le_div_of_nonneg_left (by positivity) (show 0 < z by linarith) hzlow).trans_eq ?_
      have hneg : -d*(q : ℝ)/2 = -(d*(q : ℝ)/2) := by ring
      rw [hneg,Real.exp_neg]
      exact div_eq_mul_inv .. 
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) hb).trans_eq (by ring)

#print axioms avalanche_radix_eventually

/-- Exponentially small two-scale transfer over any prescribed exponential
window, plus the explicit beginning-to-end scale ratio. -/
theorem finiteGrowth_exponential_short_window {K κ c d B : ℝ} (hK : 2 ≤ K)
    (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1) (hd : 0 < d) (hck : 8*d ≤ c*κ) :
    ∃ W > 0, ∀ᶠ q : ℕ in atTop,
      ∀ (A : JacobiCocycle) (ω : AddCircle PhasePeriod), Continuous A →
      (∀ φ, ‖(A φ).det‖ = 1) → (∀ φ, ‖A φ‖ ≤ K) →
      ∀ {N T : ℕ}, q ≤ N → 2*N ≤ T →
      (T : ℝ) ≤ Real.exp (B*(q : ℝ))*(N : ℝ) →
      100*κ ≤ finiteGrowth A ω N →
      (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N) →
      110*κ ≤ 2*finiteGrowth A ω (N+N)-finiteGrowth A ω N →
      (∀ n ≥ N, (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos).real (badGrowth A ω n κ) ≤
        Real.exp (-c*κ*(q : ℝ))) →
      let e := W*Real.exp (-d*(q : ℝ)/2) +
        2*(Real.log (8*K)+5*Real.log K)*(N : ℝ)/(T : ℝ)
      |finiteGrowth A ω T+finiteGrowth A ω N-2*finiteGrowth A ω (N+N)| ≤ e ∧
      |finiteGrowth A ω (T+T)+finiteGrowth A ω N-2*finiteGrowth A ω (N+N)| ≤ e := by
  obtain ⟨J,hr⟩ := avalanche_radix_eventually hK hd hck (B := B)
  let L := 22+13*Real.log K+Real.log (8*K)
  have hL : 0 < L := by
    have h₁ := Real.log_nonneg (show 1 ≤ K by linarith)
    have h₂ := Real.log_nonneg (show 1 ≤ 8*K by linarith)
    dsimp [L]
    linarith
  let E (q : ℕ) := L*Real.exp (-d*(q : ℝ)/2)
  let W := (6+5*(J : ℝ))*L
  have hW : 0 < W := by dsimp [W]; positivity
  refine ⟨W,hW,?_⟩
  have hdq : Tendsto (fun q : ℕ => d*(q : ℝ)/2) atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < d/2)).congr (fun q => by ring)
  have heq : Tendsto E atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdq).const_mul L
    simpa only [E,Function.comp_def,mul_zero,neg_mul,neg_div] using h
  have hsmall : ∀ᶠ q in atTop, (1+5*(J : ℝ))*E q < 5*κ := by
    have ht := heq.const_mul (1+5*(J : ℝ))
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (by positivity))
  have hqk : ∀ᶠ q : ℕ in atTop, (1 : ℝ) ≤ κ*(q : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hκ).eventually_ge_atTop 1
  filter_upwards [hr,hsmall,hqk,eventually_gt_atTop (0 : ℕ)] with q hq hqε hqκ hq₀
  intro A ω hA hdet hAn N T hN hNT hT hpos hflat hmargin hb
  dsimp only
  obtain ⟨R,hR,hR₁,hR₂,hRε⟩ := hq
  have hN₀ : 0 < N := hq₀.trans_le hN
  have hT₁ : T < R^(J+2)*N := by
    have hr' := mul_lt_mul_of_pos_right hR₂ (Nat.cast_pos.mpr hN₀ : (0 : ℝ) < N)
    exact_mod_cast hT.trans_lt hr'
  have hε : 2*E q ≤ 10*κ := by
    have h₁ : E q ≤ (1+5*(J : ℝ))*E q := le_mul_of_one_le_left (by dsimp [E]; positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) J])
    linarith only [h₁,hqε]
  have hm : 100*κ+(1+5*(J : ℝ))*E q ≤
        2*finiteGrowth A ω (N+N)-finiteGrowth A ω N := by linarith only [hqε,hmargin,hκ]
  have h := finiteGrowth_short_scale_window_with_remainder A ω hA hK hdet hAn hκ hc hc₁ hqκ hN hN₀
    hR hNT hT₁ hR₁ hRε hε hm hpos hflat hb
  simpa only [E,W,mul_assoc] using h

#print axioms finiteGrowth_exponential_short_window
end ExtendedHarper
