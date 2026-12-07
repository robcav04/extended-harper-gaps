import ExtendedHarper.JMDichotomyResolvent

/-! A determinant-normalized Jacobi transfer differs from the physical
divided transfer by a scalar whose modulus is a telescoping coboundary.
Uniform forward/backward decay is therefore unchanged up to constants. -/

noncomputable section
namespace ExtendedHarper
open scoped ComplexConjugate Matrix

/-- Dichotomy for an arbitrary sequence of transfer maps on solution
states. Both propagators are defined with their projections included. -/
structure JMStepDichotomy (step : ℤ → (ℂ × ℂ) → ℂ × ℂ) where
  stable : ℤ → ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)
  unstable : ℤ → ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)
  stable_step : ∀ n m z, stable (n+1) m z = step n (stable n m z)
  unstable_step : ∀ n m z, unstable (n+1) m z = step n (unstable n m z)
  split : ∀ m z, stable m m z + unstable m m z = z
  gamma : ℝ
  constant : ℝ
  gamma_pos : 0 < gamma
  constant_nonneg : 0 ≤ constant
  stable_bound : ∀ n m, m ≤ n → ‖stable n m‖ ≤ constant * expDecay gamma (n-m)
  unstable_bound : ∀ n m, n ≤ m → ‖unstable n m‖ ≤ constant * expDecay gamma (n-m)

/-- A scalar cocycle on the integer orbit has a primitive, built in both
directions from the origin. -/
private def jmScalarPrimitive (q : ℤ → ℂ) : ℤ → ℂ
  | .ofNat n => Nat.rec (1 : ℂ) (fun k x => q (k : ℤ) * x) n
  | .negSucc n => Nat.rec ((q (-1))⁻¹) (fun k x => (q (Int.negSucc (k+1)))⁻¹ * x) n

private theorem jmScalarPrimitive_step (q : ℤ → ℂ) (hq : ∀ n, q n ≠ 0)
    (n : ℤ) :
    jmScalarPrimitive q (n+1) = q n * jmScalarPrimitive q n := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact (mul_inv_cancel₀ (hq (-1))).symm
    | succ n =>
      change _ = q (Int.negSucc (n+1)) *
        ((q (Int.negSucc (n+1)))⁻¹ * jmScalarPrimitive q (Int.negSucc n))
      rw [← mul_assoc, mul_inv_cancel₀ (hq _), one_mul]
      rfl

private theorem jmScalarPrimitive_norm (q : ℤ → ℂ) (hq : ∀ n, q n ≠ 0)
    (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (hstep : ∀ n, ‖q n‖*w n = w (n+1))
    (n : ℤ) : ‖jmScalarPrimitive q n‖ = w n / w 0 := by
  induction n using Int.induction_on with
  | zero =>
    change ‖(1 : ℂ)‖ = w 0 / w 0
    rw [norm_one, div_self (hw 0).ne']
  | succ n ih =>
    rw [jmScalarPrimitive_step q hq, norm_mul, ih, ← mul_div_assoc, hstep]
  | pred n ih =>
    have h := jmScalarPrimitive_step q hq (-(n : ℤ)-1)
    rw [sub_add_cancel] at h
    have h' := congrArg norm h
    rw [norm_mul, ih] at h'
    have hs := hstep (-(n : ℤ)-1)
    rw [sub_add_cancel] at hs
    apply (mul_left_cancel₀ (norm_ne_zero_iff.mpr (hq (-(n : ℤ)-1))))
    rw [← h', ← mul_div_assoc, hs]

/-- Multiply each step by a scalar whose norm telescopes. The exponentially
decaying propagators are multiplied by the ratio of the scalar primitives
at the two ends, not by a bound raised to the length of the interval. -/
def jmStepDichotomy_scalar {T : ℤ → (ℂ × ℂ) → ℂ × ℂ}
    (hT : ∀ n (a : ℂ) z, T n (a • z) = a • T n z)
    (D : JMStepDichotomy T) (q : ℤ → ℂ) (hq : ∀ n, q n ≠ 0)
    (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (hstep : ∀ n, ‖q n‖*w n = w (n+1))
    (K : ℝ) (hK : 0 ≤ K) (hratio : ∀ n m, w n / w m ≤ K) :
    JMStepDichotomy (fun n z => q n • T n z) := by
  let f := jmScalarPrimitive q
  let g (n m : ℤ) := f n / f m
  have hg_step (n m : ℤ) : g (n+1) m = q n * g n m := by
    dsimp [g, f]
    rw [jmScalarPrimitive_step q hq, mul_div_assoc]
  have hf_norm : ∀ n, ‖f n‖ = w n / w 0 := jmScalarPrimitive_norm q hq w hw hstep
  have hf_ne (n : ℤ) : f n ≠ 0 := by
    apply norm_ne_zero_iff.mp
    exact (by rw [hf_norm]; exact div_pos (hw n) (hw 0) : 0 < ‖f n‖).ne'
  have hg_self (n : ℤ) : g n n = 1 := div_self (hf_ne n)
  have hg_bound (n m : ℤ) : ‖g n m‖ ≤ K := by
    rw [show g n m = f n / f m from rfl, norm_div, hf_norm, hf_norm, div_div_div_cancel_right₀ (hw 0).ne']
    exact hratio n m
  refine
    { stable := fun n m => g n m • D.stable n m
      unstable := fun n m => g n m • D.unstable n m
      stable_step := ?_
      unstable_step := ?_
      split := ?_
      gamma := D.gamma
      constant := K * D.constant
      gamma_pos := D.gamma_pos
      constant_nonneg := mul_nonneg hK D.constant_nonneg
      stable_bound := ?_
      unstable_bound := ?_ }
  · intro n m z
    simp only [smul_apply, hT, hg_step, D.stable_step, mul_smul]
  · intro n m z
    simp only [smul_apply, hT, hg_step, D.unstable_step, mul_smul]
  · intro m z
    simpa only [smul_apply, hg_self, one_smul] using D.split m z
  · intro n m hn
    rw [norm_smul, mul_assoc]
    exact mul_le_mul (hg_bound n m) (D.stable_bound n m hn) (norm_nonneg _) hK
  · intro n m hn
    rw [norm_smul, mul_assoc]
    exact mul_le_mul (hg_bound n m) (D.unstable_bound n m hn) (norm_nonneg _) hK

/-- The determinant-normalized action on the solution state, where the
chosen square root is sampled along the real orbit. -/
def jmNormalizedStep (b V d : ℤ → ℂ) (E : ℝ) (n : ℤ)
    (z : ℂ × ℂ) : ℂ × ℂ :=
  ((b n) / d n) • jmDividedStep b V E n z

/-- On the real axis, the ratio between the divided and determinant-one
steps has modulus `sqrt(|b (n-1)|) / sqrt(|b n|)`. -/
theorem jm_normalizing_ratio_norm (b d : ℤ → ℂ)
    (hb : ∀ n, b n ≠ 0) (hd : ∀ n, d n ^ 2 = b n * conj (b (n-1))) (n : ℤ) :
    ‖d n / b n‖ = Real.sqrt ‖b (n-1)‖ / Real.sqrt ‖b n‖ := by
  have hN := congrArg norm (hd n)
  rw [norm_pow, norm_mul, Complex.norm_conj] at hN
  have hdNorm : ‖d n‖ = Real.sqrt ‖b n‖ * Real.sqrt ‖b (n-1)‖ := by
    have heq : ‖d n‖ ^ 2 = (Real.sqrt ‖b n‖ * Real.sqrt ‖b (n-1)‖)^2 := by
      rw [hN, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
    rw [← Real.sqrt_sq (norm_nonneg (d n)), heq, Real.sqrt_sq (by positivity)]
  have hs : 0 < Real.sqrt ‖b n‖ := Real.sqrt_pos_of_pos (norm_pos_iff.mpr (hb n))
  rw [norm_div, hdNorm]
  calc
    _ = (Real.sqrt ‖b n‖ * Real.sqrt ‖b (n-1)‖) / (Real.sqrt ‖b n‖)^2 :=
      congrArg (fun r : ℝ => (Real.sqrt ‖b n‖ * Real.sqrt ‖b (n-1)‖) / r)
        (Real.sq_sqrt (norm_nonneg (b n))).symm
    _ = _ := by field_simp [hs.ne']

private theorem jmDividedStep_smul (b V : ℤ → ℂ) (E : ℝ) (n : ℤ)
    (a : ℂ) (z : ℂ × ℂ) :
    jmDividedStep b V E n (a • z) = a • jmDividedStep b V E n z := by
  apply Prod.ext
  · simp [jmDividedStep]
    ring
  · rfl

/-- Transfer a determinant-one dichotomy to the physical divided row.
The square-root values need only be given along the real orbit: either
analytic square-root branch (including on a double cover) works. -/
def jmDichotomy_of_detNormalized (b V d : ℤ → ℂ) (E : ℝ)
    (L U : ℝ) (hL : 0 < L) (hLower : ∀ n, L ≤ ‖b n‖) (hUpper : ∀ n, ‖b n‖ ≤ U)
    (hd : ∀ n, d n ^ 2 = b n * conj (b (n-1)))
    (D : JMStepDichotomy (jmNormalizedStep b V d E)) :
    JMDichotomy b V E := by
  have hb (n : ℤ) : b n ≠ 0 := norm_pos_iff.mp (hL.trans_le (hLower n))
  have hd_ne (n : ℤ) : d n ≠ 0 := by
    intro hz
    have hh := hd n
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
    exact (mul_ne_zero (hb n) (by simpa using hb (n-1))) hh.symm
  let w (n : ℤ) := (Real.sqrt ‖b (n-1)‖)⁻¹
  let q (n : ℤ) := d n / b n
  have hw (n : ℤ) : 0 < w n :=
    inv_pos.mpr (Real.sqrt_pos_of_pos (norm_pos_iff.mpr (hb (n-1))))
  have hq (n : ℤ) : q n ≠ 0 := div_ne_zero (hd_ne n) (hb n)
  have hqw (n : ℤ) : ‖q n‖ * w n = w (n+1) := by
    dsimp [q, w]
    rw [jm_normalizing_ratio_norm b d hb hd, add_sub_cancel_right]
    have hn := (Real.sqrt_pos_of_pos (norm_pos_iff.mpr (hb n))).ne'
    have hm := (Real.sqrt_pos_of_pos (norm_pos_iff.mpr (hb (n-1)))).ne'
    field_simp [hn, hm]
  let K := Real.sqrt U / Real.sqrt L
  have hK : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hratio (n m : ℤ) : w n / w m ≤ K := by
    dsimp [w, K]
    rw [inv_div_inv]
    exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hUpper (m-1)))
      (Real.sqrt_pos_of_pos hL) (Real.sqrt_le_sqrt (hLower (n-1)))
  have hlinear (n : ℤ) (a : ℂ) (z : ℂ × ℂ) :
      jmNormalizedStep b V d E n (a • z) =
        a • jmNormalizedStep b V d E n z := by
    simp only [jmNormalizedStep, jmDividedStep_smul]
    exact smul_comm _ _ _
  have heq : (fun n z => q n • jmNormalizedStep b V d E n z) =
      jmDividedStep b V E := by
    funext n z
    rw [jmNormalizedStep, smul_smul]
    have hf : q n * (b n / d n) = 1 := by
      dsimp [q]
      field_simp [hb n, hd_ne n]
    rw [hf, one_smul]
  let G := heq ▸ jmStepDichotomy_scalar hlinear D q hq w hw hqw K hK hratio
  exact { stable := G.stable
          unstable := G.unstable
          stable_step := G.stable_step
          unstable_step := G.unstable_step
          split := G.split
          gamma := G.gamma
          constant := G.constant
          gamma_pos := G.gamma_pos
          constant_nonneg := G.constant_nonneg
          stable_bound := G.stable_bound
          unstable_bound := G.unstable_bound }

/-- The usual matrix written with the undivided transfer numerator. -/
def jmDetNormalizedMatrix (b V d : ℤ → ℂ) (E : ℝ) (n : ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (d n)⁻¹ • !![(E : ℂ) - V n, -conj (b (n-1)); b n, 0]

theorem jmNormalizedStep_eq_mulVec (b V d : ℤ → ℂ) (E : ℝ) (n : ℤ)
    (hn : b n ≠ 0) (z : ℂ × ℂ) :
    let M := jmDetNormalizedMatrix b V d E n
    let v := M *ᵥ ![z.1, z.2]
    jmNormalizedStep b V d E n z = (v 0, v 1) := by
  dsimp only
  apply Prod.ext
  · simp [jmNormalizedStep, jmDividedStep, jmDetNormalizedMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
    field_simp [hn]
    ring
  · simp [jmNormalizedStep, jmDividedStep, jmDetNormalizedMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

end ExtendedHarper
