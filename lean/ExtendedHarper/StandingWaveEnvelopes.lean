import ExtendedHarper.StandingWaveCutoff

/-! Algebra of the manuscript's exponential envelopes in §3.3. -/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate

def carrierVelocity (C k : ℝ) : ℝ := 2*C*Real.sin k

def rowSkew (α : ℝ) (t : Hoppings) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  diagonalBond α t 0 j * f (j+1) - conj (diagonalBond α t 0 (j-1)) * f (j-1)

theorem carrierVelocity_pos (C k : ℝ) (hC : 0 < C) (hk : 0 < k) (hk' : k < Real.pi) :
    0 < carrierVelocity C k := by
  unfold carrierVelocity
  have hs := Real.sin_pos_of_pos_of_lt_pi hk hk'
  positivity

theorem freeStandingWave_skew (C k : ℝ) (even : Bool) (j : ℤ) :
    (C : ℂ)*(freeStandingWave even k (j+1)-freeStandingWave even k (j-1)) =
      (trialParity even : ℂ)*(carrierVelocity C k : ℂ)*freeStandingWave (!even) k j := by
  have hu : k*((j+1:ℤ) : ℝ) = k*(j : ℝ)+k := by push_cast; ring
  have hd : k*((j-1:ℤ) : ℝ) = k*(j : ℝ)-k := by push_cast; ring
  cases even <;>
    simp only [freeStandingWave,trialParity,carrierVelocity,hu,hd,Bool.false_eq_true,
      Bool.not_true,Bool.not_false,ite_true,ite_false,Complex.ofReal_neg,Complex.ofReal_one,
      Complex.ofReal_mul,Complex.ofReal_ofNat,Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub,
      Complex.ofReal_add,Complex.ofReal_sub] <;> ring

theorem diagonalBond_restoring_sub_bound (α C D x y s : ℝ) (j : ℤ) (hs : |s| ≤ 1) :
    ‖diagonalBond α (restoringHops C D x y s) 0 j-(C : ℂ)‖ ≤ (|x|+|D|)*|s| := by
  rw [(restoring_mirror_coefficients α C D x y s j).1,
    show ∀ a b c : ℂ, a+b+c-a = b+c by intros; ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_pow]
  calc
    _ ≤ |s| * |x| + |s| * |D| := by
      apply add_le_add_right
      have hh : |s|^2 ≤ |s|^1 := abs_pow_order hs (by decide)
      exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using hh) (abs_nonneg _)
    _ = _ := by ring

/-- The physical bond norm is bounded uniformly on the small restoring path. -/
theorem diagonalBond_restoring_norm_le (α C D x y s : ℝ) (j : ℤ) (hs : |s| ≤ 1) :
    ‖diagonalBond α (restoringHops C D x y s) 0 j‖ ≤ |C|+(|x|+|D|) := by
  have h := norm_add_le (diagonalBond α (restoringHops C D x y s) 0 j-(C : ℂ)) (C : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
  calc
    _ ≤ (|x|+|D|)*|s| + |C| :=
      h.trans (add_le_add (diagonalBond_restoring_sub_bound α C D x y s j hs) le_rfl)
    _ ≤ (|x|+|D|) + |C| :=
      add_le_add (mul_le_of_le_one_right (add_nonneg (abs_nonneg x) (abs_nonneg D)) hs) le_rfl
    _ = _ := add_comm _ _

theorem rowSkew_free_comparison (α C D x y s k K : ℝ) (even : Bool) (f : ℤ → ℂ)
    (hs : |s| ≤ 1) (_hK : 0 ≤ K)
    (hf : ∀ j, ‖f j-freeStandingWave even k j‖ ≤ K*|s|) (j : ℤ) :
    ‖rowSkew α (restoringHops C D x y s) f j -
      (trialParity even : ℂ)*(carrierVelocity C k : ℂ)*freeStandingWave (!even) k j‖ ≤
        (2*(|C|+|x|+|D|)*K+2*(|x|+|D|))*|s| := by
  rw [← freeStandingWave_skew]
  let B (i : ℤ) := diagonalBond α (restoringHops C D x y s) 0 i
  let F := freeStandingWave even k
  let U := |x|+|D|
  have hb (i : ℤ) : ‖B i-(C : ℂ)‖ ≤ U*|s| :=
    diagonalBond_restoring_sub_bound α C D x y s i hs
  have hb' (i : ℤ) : ‖B i‖ ≤ |C|+U := diagonalBond_restoring_norm_le α C D x y s i hs
  have hn (i : ℤ) : ‖F i‖ ≤ 1 := norm_freeStandingWave_le_one even k i
  have hm (i : ℤ) : ‖conj (B i)-(C : ℂ)‖ ≤ U*|s| := by
    simpa only [map_sub,Complex.conj_ofReal,Complex.norm_conj] using
      (show ‖conj (B i-(C : ℂ))‖ ≤ _ by simpa only [Complex.norm_conj] using hb i)
  change ‖(B j*f (j+1)-conj (B (j-1))*f (j-1))-(C : ℂ)*(F (j+1)-F (j-1))‖ ≤ _
  rw [show (B j*f (j+1)-conj (B (j-1))*f (j-1))-(C : ℂ)*(F (j+1)-F (j-1)) =
    (B j*(f (j+1)-F (j+1))+(B j-(C : ℂ))*F (j+1)) -
    (conj (B (j-1))*(f (j-1)-F (j-1))+(conj (B (j-1))-(C : ℂ))*F (j-1)) by ring]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
  simp only [norm_mul,Complex.norm_conj]
  have ht₁ := mul_le_mul (hb' j) (hf (j+1)) (norm_nonneg _) (by positivity)
  have ht₂ := mul_le_mul (hb j) (hn (j+1)) (norm_nonneg _) (by positivity)
  have ht₃ := mul_le_mul (hb' (j-1)) (hf (j-1)) (norm_nonneg _) (by positivity)
  have ht₄ := mul_le_mul (hm (j-1)) (hn (j-1)) (norm_nonneg _) (by positivity)
  exact (add_le_add (add_le_add ht₁ ht₂) (add_le_add ht₃ ht₄)).trans_eq
    (by dsimp [U]; ring)

/-- Compare the skew of either perturbed trial with its perturbed
opposite-parity partner. The signed coefficient is the free carrier velocity. -/
theorem rowSkew_partner_comparison (α C D x y s k K : ℝ) (even : Bool) (f g : ℤ → ℂ)
    (hs : |s| ≤ 1) (hK : 0 ≤ K) (hv : 0 ≤ carrierVelocity C k)
    (hf : ∀ j, ‖f j-freeStandingWave even k j‖ ≤ K*|s|)
    (hg : ∀ j, ‖g j-freeStandingWave (!even) k j‖ ≤ K*|s|) (j : ℤ) :
    ‖rowSkew α (restoringHops C D x y s) f j -
      (trialParity even : ℂ)*(carrierVelocity C k : ℂ)*g j‖ ≤
      (2*(|C|+(|x|+|D|))*K+2*(|x|+|D|)+carrierVelocity C k*K)*|s| := by
  let a : ℂ := (trialParity even : ℂ)*(carrierVelocity C k : ℂ)
  let F := freeStandingWave (!even) k j
  let Q := rowSkew α (restoringHops C D x y s) f j
  change ‖Q-a*g j‖ ≤ _
  have hparity : ‖(trialParity even : ℂ)‖ = 1 := by
    cases even <;> simp [trialParity]
  have ha : ‖a‖ = carrierVelocity C k := by
    change ‖(trialParity even : ℂ)*(carrierVelocity C k : ℂ)‖ = carrierVelocity C k
    rw [norm_mul, hparity, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  have hfree := rowSkew_free_comparison α C D x y s k K even f hs hK hf j
  have hpartner : ‖a*(F-g j)‖ ≤ carrierVelocity C k*(K*|s|) := by
    rw [norm_mul, ha, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hg j) hv
  rw [show Q-a*g j = (Q-a*F)+a*(F-g j) by ring]
  exact ((norm_add_le _ _).trans (add_le_add hfree hpartner)).trans_eq (by ring)

#print axioms rowSkew_free_comparison
#print axioms rowSkew_partner_comparison

def envelope (γ : ℝ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  (Real.exp (γ*(j : ℝ)) : ℂ)*f j

def envelopeQuadratic (α : ℝ) (t : Hoppings) (γ : ℝ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  conj (diagonalBond α t 0 (j-1))*((Real.exp (-γ)-1+γ : ℝ) : ℂ)*f (j-1) +
    diagonalBond α t 0 j*((Real.exp γ-1-γ : ℝ) : ℂ)*f (j+1)

/-- Exact identity before making the quadratic Taylor estimate:
the two shifted bonds acquire e^(-γ) and e^γ, and their linear
contribution is precisely γ times the manuscript's skew operator. -/
theorem row_envelope_exact (α : ℝ) (t : Hoppings) (γ E : ℝ) (f : ℤ → ℂ) (j : ℤ) :
    diagonalRowAction α t 0 (envelope γ f) j - (E : ℂ)*envelope γ f j =
      (Real.exp (γ*(j : ℝ)) : ℂ) *
        ((diagonalRowAction α t 0 f j - (E : ℂ)*f j) +
          (γ : ℂ)*rowSkew α t f j + envelopeQuadratic α t γ f j) := by
  have hplus : γ*((j+1 : ℤ) : ℝ) = γ*(j : ℝ)+γ := by push_cast; ring
  have hminus : γ*((j-1 : ℤ) : ℝ) = γ*(j : ℝ)+(-γ) := by push_cast; ring
  unfold diagonalRowAction envelope rowSkew envelopeQuadratic
  rw [hplus,hminus,Real.exp_add,Real.exp_add]
  push_cast
  ring

theorem envelopeQuadratic_norm (α : ℝ) (t : Hoppings) (γ : ℝ) (f : ℤ → ℂ) (j : ℤ)
    (B M : ℝ) (hB : 0 ≤ B) (_hM : 0 ≤ M) (hγ : |γ| ≤ 1)
    (hb : ∀ i, ‖diagonalBond α t 0 i‖ ≤ B) (hf : ∀ i, ‖f i‖ ≤ M) :
    ‖envelopeQuadratic α t γ f j‖ ≤ 2*B*M*γ^2 := by
  have hpos := Real.abs_exp_sub_one_sub_id_le hγ
  have hneg : |Real.exp (-γ)-1+γ| ≤ γ^2 := by
    simpa only [abs_neg,sub_neg_eq_add,neg_sq] using Real.abs_exp_sub_one_sub_id_le
      (x := -γ) (by simpa only [abs_neg] using hγ)
  unfold envelopeQuadratic
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
  have hg : 0 ≤ γ^2 := sq_nonneg _
  exact (add_le_add
    (mul_le_mul (mul_le_mul (hb _) hneg (abs_nonneg _) hB) (hf _) (by positivity) (by positivity))
    (mul_le_mul (mul_le_mul (hb _) hpos (abs_nonneg _) hB) (hf _) (by positivity) (by positivity))).trans_eq
      (by ring)

def standingWaveSeparation (Ef Eg : ℝ) : ℝ := if Eg < Ef then 1 else -1

def envelopeDecay (v df dg : ℝ) : ℝ := Real.sqrt (df*dg)/v

def leftMixA (df dg : ℝ) : ℝ := Real.sqrt (dg/(df+dg))
def leftMixB (df dg : ℝ) : ℝ := Real.sqrt (df/(df+dg))

/-- The two normalized coefficients and decay rate solve the exact
leading two-by-two cancellation equations for the left envelope. -/
theorem envelope_mixture_cancellation (Ef Eg E v : ℝ) (hv : 0 < v)
    (hE : (Eg < E ∧ E < Ef) ∨ (Ef < E ∧ E < Eg)) :
    let df := |E-Ef|
    let dg := |E-Eg|
    let ε := standingWaveSeparation Ef Eg
    let a := leftMixA df dg
    let b := leftMixB df dg
    let γ := envelopeDecay v df dg
    (Ef-E)*a - γ*v*(ε*b) = 0 ∧ γ*v*a + (Eg-E)*(ε*b) = 0 := by
  dsimp only
  let df := |E-Ef|
  let dg := |E-Eg|
  let ε := standingWaveSeparation Ef Eg
  let a := leftMixA df dg
  let b := leftMixB df dg
  let γ := envelopeDecay v df dg
  have hf : 0 < df := by
    dsimp [df]
    apply abs_pos.mpr
    rcases hE with h|h <;> linarith only [h.1,h.2]
  have hg : 0 < dg := by
    dsimp [dg]
    apply abs_pos.mpr
    rcases hE with h|h <;> linarith only [h.1,h.2]
  have hγ : γ*v = Real.sqrt (df*dg) := div_mul_cancel₀ _ hv.ne'
  have ha : γ*v*a = dg*b := by
    rw [hγ,show a = Real.sqrt dg / Real.sqrt (df+dg) from Real.sqrt_div hg.le _,
      show b = Real.sqrt df / Real.sqrt (df+dg) from Real.sqrt_div hf.le _,
      Real.sqrt_mul hf.le,← mul_div_assoc,show Real.sqrt df*Real.sqrt dg*Real.sqrt dg =
        Real.sqrt df*(Real.sqrt dg)^2 by ring,Real.sq_sqrt hg.le,mul_comm (Real.sqrt df),mul_div_assoc]
  have hb : γ*v*b = df*a := by
    rw [hγ,show a = Real.sqrt dg / Real.sqrt (df+dg) from Real.sqrt_div hg.le _,
      show b = Real.sqrt df / Real.sqrt (df+dg) from Real.sqrt_div hf.le _,
      Real.sqrt_mul hf.le,← mul_div_assoc,show Real.sqrt df*Real.sqrt dg*Real.sqrt df =
        (Real.sqrt df)^2*Real.sqrt dg by ring,Real.sq_sqrt hf.le,mul_div_assoc]
  change (Ef-E)*a - γ*v*(ε*b) = 0 ∧ γ*v*a + (Eg-E)*(ε*b) = 0
  have hfb : Ef-E = ε*df := by
    rcases hE with h|h
    · simp [ε,df,standingWaveSeparation,show Eg < Ef by linarith only [h.1,h.2],
        abs_of_neg (sub_neg.mpr h.2)]
    · simp [ε,df,standingWaveSeparation,show ¬ Eg < Ef by linarith only [h.1,h.2],
        abs_of_pos (sub_pos.mpr h.1)]
  have hgb : (Eg-E)*ε = -dg := by
    rcases hE with h|h
    · simp [ε,dg,standingWaveSeparation,show Eg < Ef by linarith only [h.1,h.2],
        abs_of_pos (sub_pos.mpr h.1)]
    · simp [ε,dg,standingWaveSeparation,show ¬ Eg < Ef by linarith only [h.1,h.2],
        abs_of_neg (sub_neg.mpr h.2)]
  constructor
  · rw [hfb,show γ*v*(ε*b) = ε*(γ*v*b) by ring,hb]
    ring
  · rw [ha,← mul_assoc,hgb]
    ring

#print axioms row_envelope_exact
#print axioms envelopeQuadratic_norm
#print axioms envelope_mixture_cancellation

end ExtendedHarper
