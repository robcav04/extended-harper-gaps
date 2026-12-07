import ExtendedHarper.ExponentialSchur
import ExtendedHarper.DiagonalSpectrum

/-! A real nonsingular Jacobi row with an exponential dichotomy has a
resolvent. The two half-line propagators give the Green column directly;
the only jump is the source. This is the spectral implication used in
the positive-regular JM obstruction, not the Avila regularity theorem. -/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate

/-- Advance the solution state `(ψ n, ψ (n-1))` by one site. -/
def jmDividedStep (b V : ℤ → ℂ) (E : ℝ) (n : ℤ)
    (z : ℂ × ℂ) : ℂ × ℂ :=
  ((((E : ℂ) - V n)*z.1 - conj (b (n-1))*z.2) / b n, z.1)

/-- Stable and unstable propagators, with the projections already
included. The forward and backward estimates only concern their
respective half-lines. -/
structure JMDichotomy (b V : ℤ → ℂ) (E : ℝ) where
  stable : ℤ → ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)
  unstable : ℤ → ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)
  stable_step : ∀ n m z, stable (n+1) m z = jmDividedStep b V E n (stable n m z)
  unstable_step : ∀ n m z, unstable (n+1) m z = jmDividedStep b V E n (unstable n m z)
  split : ∀ m z, stable m m z + unstable m m z = z
  gamma : ℝ
  constant : ℝ
  gamma_pos : 0 < gamma
  constant_nonneg : 0 ≤ constant
  stable_bound : ∀ n m, m ≤ n → ‖stable n m‖ ≤ constant * expDecay gamma (n-m)
  unstable_bound : ∀ n m, n ≤ m → ‖unstable n m‖ ≤ constant * expDecay gamma (n-m)

/-- State across a unit source at site `p`, for the equation
`(E-J)ψ = δ_p`. The state at `p+1` acquires `(-1/b p,0)`. -/
private def jmGreenState {b V : ℤ → ℂ} {E : ℝ} (D : JMDichotomy b V E)
    (p n : ℤ) : ℂ × ℂ :=
  let z := (-(b p)⁻¹, 0)
  if p < n then D.stable n (p+1) z else -D.unstable n (p+1) z

private theorem jmDividedStep_neg (b V : ℤ → ℂ) (E : ℝ) (n : ℤ)
    (z : ℂ × ℂ) :
    jmDividedStep b V E n (-z) = -jmDividedStep b V E n z := by
  apply Prod.ext
  · simp [jmDividedStep, mul_neg]
    ring
  · rfl

private theorem jmGreenState_step {b V : ℤ → ℂ} {E : ℝ}
    (D : JMDichotomy b V E) (p n : ℤ) :
    jmGreenState D p (n+1) =
      jmDividedStep b V E n (jmGreenState D p n) +
        (if n = p then (-(b p)⁻¹, 0) else 0) := by
  rcases lt_trichotomy n p with hp | rfl | hp
  · simp only [jmGreenState, ite_eq_right hp.not_gt,
      ite_eq_right (show ¬ p < n+1 by omega), ite_eq_right hp.ne, add_zero,
      D.unstable_step, jmDividedStep_neg]
  · simp only [jmGreenState, lt_add_iff_pos_right, Int.zero_lt_one, ite_true,
      lt_self_iff_false, ite_false, jmDividedStep_neg, ← D.unstable_step]
    linear_combination D.split (n+1) (-(b n)⁻¹, 0)
  · simp only [jmGreenState, ite_eq_left hp, ite_eq_left (show p < n+1 by omega),
      ite_eq_right hp.ne', add_zero, D.stable_step]

private theorem jmGreenState_snd {b V : ℤ → ℂ} {E : ℝ}
    (D : JMDichotomy b V E) (p n : ℤ) :
    (jmGreenState D p n).2 = (jmGreenState D p (n-1)).1 := by
  have h := congrArg Prod.snd (jmGreenState_step D p (n-1))
  rw [sub_add_cancel] at h
  by_cases hp : n-1 = p <;> simpa [hp, jmDividedStep] using h

private def jmGreenKernel {b V : ℤ → ℂ} {E : ℝ}
    (D : JMDichotomy b V E) (n p : ℤ) : ℂ :=
  (jmGreenState D p n).1

private theorem jmGreenKernel_source {b V : ℤ → ℂ} {E : ℝ}
    (D : JMDichotomy b V E) (hb : ∀ n, b n ≠ 0) (n p : ℤ) :
    (E : ℂ)*jmGreenKernel D n p -
      (conj (b (n-1))*jmGreenKernel D (n-1) p +
        V n*jmGreenKernel D n p + b n*jmGreenKernel D (n+1) p) =
      if n = p then 1 else 0 := by
  have h := congrArg Prod.fst (jmGreenState_step D p n)
  change jmGreenKernel D (n+1) p =
    (((E : ℂ)-V n)*jmGreenKernel D n p -
      conj (b (n-1))*(jmGreenState D p n).2) / b n +
      (if n = p then (-(b p)⁻¹, 0) else (0 : ℂ × ℂ)).1 at h
  rw [jmGreenState_snd] at h
  change _ = (((E : ℂ)-V n)*jmGreenKernel D n p -
      conj (b (n-1))*jmGreenKernel D (n-1) p) / b n +
      (if n = p then (-(b p)⁻¹, 0) else (0 : ℂ × ℂ)).1 at h
  by_cases hp : n = p
  · subst p
    simp only [ite_true]
    rw [h]
    simp only [ite_true]
    field_simp [hb n]
    ring
  · simp only [ite_eq_right hp]
    rw [h]
    simp only [ite_eq_right hp, Prod.fst_zero, add_zero]
    field_simp [hb n]
    ring

private theorem jm_expDecay_shift_le (γ : ℝ) (hγ : 0 < γ) (n p : ℤ) :
    expDecay γ (n-(p+1)) ≤ Real.exp γ * expDecay γ (n-p) := by
  rw [expDecay, expDecay, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have h := abs_add_le ((n-(p+1) : ℤ) : ℝ) (1 : ℝ)
  simp only [Int.cast_sub, Int.cast_add, Int.cast_one, abs_one] at h
  have ha : |(n : ℝ) - ((p : ℝ)+1) + 1| = |(n : ℝ)-(p : ℝ)| := by
    congr 1
    ring
  rw [ha] at h
  nlinarith only [mul_le_mul_of_nonneg_left h hγ.le]

private theorem jmGreenKernel_bound {b V : ℤ → ℂ} {E : ℝ}
    (D : JMDichotomy b V E) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n, ‖(b n)⁻¹‖ ≤ B) (n p : ℤ) :
    ‖jmGreenKernel D n p‖ ≤
      (D.constant * B * Real.exp D.gamma) * expDecay D.gamma (n-p) := by
  let z : ℂ × ℂ := (-(b p)⁻¹, 0)
  have hz : ‖z‖ ≤ B := by
    simpa [z, Prod.norm_def, max_le_iff, hB] using hb p
  have hle : ‖jmGreenKernel D n p‖ ≤ ‖jmGreenState D p n‖ :=
    norm_fst_le _
  apply hle.trans
  have hstate : ‖jmGreenState D p n‖ ≤
      (D.constant * expDecay D.gamma (n-(p+1))) * B := by
    by_cases hn : p < n
    · change ‖(if p < n then D.stable n (p+1) z else -D.unstable n (p+1) z)‖ ≤ _
      rw [ite_eq_left hn]
      exact ((D.stable n (p+1)).le_opNorm z).trans
        (mul_le_mul (D.stable_bound n (p+1) (by omega)) hz (norm_nonneg _)
          (mul_nonneg D.constant_nonneg (Real.exp_pos _).le))
    · change ‖(if p < n then D.stable n (p+1) z else -D.unstable n (p+1) z)‖ ≤ _
      rw [ite_eq_right hn, norm_neg]
      exact ((D.unstable n (p+1)).le_opNorm z).trans
        (mul_le_mul (D.unstable_bound n (p+1) (by omega)) hz (norm_nonneg _)
          (mul_nonneg D.constant_nonneg (Real.exp_pos _).le))
  apply hstate.trans
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (jm_expDecay_shift_le D.gamma D.gamma_pos n p) D.constant_nonneg) hB
  convert h using 1
  ring

private theorem jm_isUnit_of_rightInverse (A G : RowOperator) (hA : IsSelfAdjoint A)
    (hG : A*G = 1) : IsUnit A := by
  have hL : star G*A = 1 := by
    simpa only [star_mul, hA.star_eq, star_one] using congrArg star hG
  have hGL : star G = G := by
    calc
      star G = star G*(A*G) := by rw [hG, mul_one]
      _ = G := by rw [← mul_assoc, hL, one_mul]
  exact ⟨⟨A,G,hG,hGL ▸ hL⟩,rfl⟩

/-- The single resolvent direction needed in the JM spectral obstruction.
The operator hypothesis merely identifies the Jacobi coefficients. -/
theorem jm_not_mem_spectrum_of_dichotomy
    (J : RowOperator) (hJ : IsSelfAdjoint J) (b V : ℤ → ℂ) (E : ℝ)
    (hJ_apply : ∀ (f : Row) (n : ℤ),
      J f n = conj (b (n-1))*f (n-1) + V n*f n + b n*f (n+1))
    (hb : ∀ n, b n ≠ 0) (B : ℝ) (hB : 0 ≤ B)
    (hB_inv : ∀ n, ‖(b n)⁻¹‖ ≤ B)
    (D : JMDichotomy b V E) : (E : ℂ) ∉ spectrum ℂ J := by
  let A : RowOperator := algebraMap ℂ RowOperator (E : ℂ) - J
  let K := jmGreenKernel D
  let M := D.constant * B * Real.exp D.gamma
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg D.constant_nonneg hB) (Real.exp_pos _).le
  have hK : ∀ n p, ‖K n p‖ ≤ M * expDecay D.gamma (n-p) :=
    jmGreenKernel_bound D B hB hB_inv
  let G := exponentialKernelOperator K D.gamma M hM hK
  have hAG : A*G = 1 := by
    apply lp.ext_continuousLinearMap (p := 2) (by norm_num)
    intro p
    apply ContinuousLinearMap.ext
    intro z
    apply Subtype.ext
    funext n
    have hp (i : ℤ) : G (lp.single 2 p z) i = K i p * z :=
      exponentialKernelOperator_single _ _ _ D.gamma_pos hM hK p z i
    change (E : ℂ)*G (lp.single 2 p z) n - J (G (lp.single 2 p z)) n =
      (lp.single 2 p z : Row) n
    rw [hJ_apply]
    simp only [hp]
    have h := congrArg (fun w : ℂ => w*z) (jmGreenKernel_source D hb n p)
    change ((E : ℂ)*K n p -
      (conj (b (n-1))*K (n-1) p + V n*K n p + b n*K (n+1) p))*z = _ at h
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, ← sub_mul, h]
    by_cases hn : n = p
    · subst n
      simp
    · rw [ite_eq_right hn, zero_mul, lp.single_apply_ne (E := fun _ : ℤ => ℂ) _ _ _ hn]
  have hEA : IsSelfAdjoint (algebraMap ℂ RowOperator (E : ℂ)) :=
    IsSelfAdjoint.algebraMap RowOperator (show IsSelfAdjoint (E : ℂ) from by simp [IsSelfAdjoint])
  have hA : IsSelfAdjoint A := by
    change IsSelfAdjoint (algebraMap ℂ RowOperator (E : ℂ) - J)
    rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hEA hJ ⊢
    rw [map_sub, hEA, hJ]
  exact fun hm => hm (jm_isUnit_of_rightInverse A G hA hAG)

end ExtendedHarper
