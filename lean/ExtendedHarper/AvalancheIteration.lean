import ExtendedHarper.AvalancheScaleStep

/-! Short-range uniform exponential step and the elementary numerical
iteration of its two-scale estimate. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1200000

theorem finiteGrowth_exponential_short_step (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) {K : ℝ} (hK : 2 ≤ K)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) (hA : ∀ φ, ‖A φ‖ ≤ K)
    {κ c : ℝ} (hκ : 0 < κ) (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    {q N m : ℕ} (hq : 1 ≤ κ*(q : ℝ)) (hN : q ≤ N) (hm : 0 < m)
    (hpos : 100*κ ≤ finiteGrowth A ω N)
    (hflat : (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N))
    (hM : ((m : ℝ)+1) ≤ Real.exp (c*κ*(q : ℝ)/2))
    (hb₁ : (μ₀).real (badGrowth A ω N κ) ≤ Real.exp (-c*κ*(q : ℝ)))
    (hb₂ : (μ₀).real (badGrowth A ω (N+N) κ) ≤ Real.exp (-c*κ*(q : ℝ))) :
    |finiteGrowth A ω ((m+1)*N)+finiteGrowth A ω N-2*finiteGrowth A ω (N+N)| ≤
       (22+8*Real.log K)*Real.exp (-c*κ*(q : ℝ)/2) + 4*Real.log K/((m : ℝ)+1) := by
  let t := c*κ*(q : ℝ)/2
  let u := (N : ℝ)*finiteGrowth A ω N/2
  have hq0 : 0 < q := by
    by_contra hn
    have he : q = 0 := by omega
    norm_num [he] at hq
  have hN0 : 0 < N := hq0.trans_le hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hT : 0 ≤ t := by positivity
  have hU : t+16 ≤ u := by
    dsimp [t,u]
    have hN' : (q : ℝ) ≤ N := Nat.cast_le.mpr hN
    have ha := mul_le_mul_of_nonneg_left hN' hκ.le
    have hb := mul_le_mul_of_nonneg_left hc₁ (show 0 ≤ κ*(q : ℝ) by positivity)
    have hd := mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (α := ℝ) N)
    nlinarith only [ha,hb,hd,hq]
  have hsmall : 16*((m : ℝ)+1) ≤ Real.exp u := calc
    _ ≤ 16*Real.exp t := mul_le_mul_of_nonneg_left hM (by norm_num)
    _ ≤ Real.exp 16 * Real.exp t := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (16 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (t+16) := by rw [← Real.exp_add,add_comm]
    _ ≤ _ := Real.exp_le_exp.mpr hU
  have hstep := finiteGrowth_short_scale_step A ω hc hK hdet hA hκ hN0 hm hpos hflat hsmall hb₁ hb₂
  refine hstep.trans ?_
  have hL := Real.log_nonneg (show 1 ≤ K by linarith)
  have hb : 22/(Real.exp u*(N : ℝ)) ≤ 22*Real.exp (-t) := by
    have hp : Real.exp t ≤ Real.exp u*(N : ℝ) :=
      (Real.exp_le_exp.mpr (by linarith : t ≤ u)).trans (le_mul_of_one_le_right (Real.exp_pos _).le hN1)
    exact (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hp).trans_eq
      (by rw [Real.exp_neg,div_eq_mul_inv])
  have hε : (2*(m : ℝ)+1)*Real.exp (-c*κ*(q : ℝ)) ≤ 2*Real.exp (-t) := calc
    _ ≤ (2*Real.exp t)*Real.exp (-c*κ*(q : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hM]) (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; dsimp [t]; ring
  have hε' := mul_le_mul_of_nonneg_left hε (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL)
  change 22/(Real.exp u*(N : ℝ)) + 4*Real.log K*((2*(m : ℝ)+1)*Real.exp (-c*κ*(q : ℝ))) +
    4*Real.log K/((m : ℝ)+1) ≤ (22+8*Real.log K)*Real.exp (-c*κ*(q : ℝ)/2) + 4*Real.log K/((m : ℝ)+1)
  have ht : -t = -c*κ*(q : ℝ)/2 := by dsimp [t]; ring
  rw [ht] at hb hε'
  nlinarith only [hb,hε']

theorem avalanche_iteration_drift (u v : ℕ → ℝ) {ε : ℝ} (_hε : 0 ≤ ε) {J : ℕ}
    (h₁ : ∀ i < J, |u (i+1)+u i-2*v i| ≤ ε)
    (h₂ : ∀ i < J, |v (i+1)+u i-2*v i| ≤ ε) :
    (∀ i < J, |v (i+1)-u (i+1)| ≤ 2*ε) ∧
    (∀ i, i+1 < J → |u (i+2)-u (i+1)| ≤ 5*ε) ∧
    (∀ i < J, |u (i+1)+u 0-2*v 0| ≤ (1+5*(i : ℝ))*ε) := by
  have hflat (i : ℕ) (hi : i < J) : |v (i+1)-u (i+1)| ≤ 2*ε := by
    have he : v (i+1)-u (i+1) =
        (v (i+1)+u i-2*v i)-(u (i+1)+u i-2*v i) := by ring
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add (h₂ i hi) (h₁ i hi)).trans_eq (by ring))
  have hstep (i : ℕ) (hi : i+1 < J) : |u (i+2)-u (i+1)| ≤ 5*ε := by
    have he : u (i+2)-u (i+1) =
        (u (i+2)+u (i+1)-2*v (i+1))+2*(v (i+1)-u (i+1)) := by ring
    rw [he]
    have hother : |2*(v (i+1)-u (i+1))| ≤ 4*ε := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [hflat i (by omega)]
    exact (abs_add_le _ _).trans ((add_le_add (h₁ (i+1) hi) hother).trans_eq (by ring))
  refine ⟨hflat,hstep,?_⟩
  intro i hi
  induction i with
  | zero => simpa using h₁ 0 hi
  | succ i ih =>
    have he : u (i.succ+1)+u 0-2*v 0 =
      (u (i+2)-u (i+1))+(u (i+1)+u 0-2*v 0) := by ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add (hstep i hi) (ih (by omega))).trans_eq (by push_cast;ring))

#print axioms finiteGrowth_exponential_short_step
#print axioms avalanche_iteration_drift
end ExtendedHarper
