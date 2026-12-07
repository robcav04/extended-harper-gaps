import ExtendedHarper.ResponseSpliceError

/-! Quantitative source-force and central quotient comparisons for the
leading resonant waves. The normalization uses the full splice force,
including the left residual, even if a central amplitude vanishes. -/

noncomputable section
namespace ExtendedHarper

private theorem response_product_error {a b a₀ b₀ : ℂ} {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (ha : ‖a‖ ≤ M) (hb₀ : ‖b₀‖ ≤ M)
    (hda : ‖a-a₀‖ ≤ η) (hdb : ‖b-b₀‖ ≤ η) :
    ‖a*b-a₀*b₀‖ ≤ 2*M*η := by
  calc
    _ = ‖a*(b-b₀)+(a-a₀)*b₀‖ := by congr 1; ring
    _ ≤ ‖a*(b-b₀)‖+‖(a-a₀)*b₀‖ := norm_add_le _ _
    _ ≤ M*η+η*M := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul ha hdb (norm_nonneg _) hM)
        (mul_le_mul hda hb₀ (norm_nonneg _) hη)
    _ = _ := by ring

/-- Exact error estimate for the force from the four carrier values, one
bond, and the residual at the left source. Here the left wave is `L=U⁻`
and the right wave is `R=U⁺`, with `E−J` as the source convention. -/
theorem response_force_near_leading (β V L R : ℤ → ℂ) (E C v p q X Y ε ρ : ℂ)
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hgroup : C*(p-q) = Complex.I*v)
    (hC : ‖C‖ ≤ M) (hβ : ‖β 0-C‖ ≤ η)
    (hL₀ : ‖L 0‖ ≤ M) (hL₁ : ‖L 1‖ ≤ M)
    (hR₀ : ‖R 0‖ ≤ M) (hR₁ : ‖R 1‖ ≤ M)
    (hL₁₀ : ‖p+ρ*(ε*(X-Complex.I*Y))*q‖ ≤ M)
    (hR₁₀ : ‖p+ρ*(ε*(X+Complex.I*Y))*q‖ ≤ M)
    (hdL₀ : ‖L 0-(1+ρ*(ε*(X-Complex.I*Y)))‖ ≤ η)
    (hdR₀ : ‖R 0-(1+ρ*(ε*(X+Complex.I*Y)))‖ ≤ η)
    (hdL₁ : ‖L 1-(p+ρ*(ε*(X-Complex.I*Y))*q)‖ ≤ η)
    (hdR₁ : ‖R 1-(p+ρ*(ε*(X+Complex.I*Y))*q)‖ ≤ η)
    (hres : ‖waveDefect β V E L 0‖ ≤ η) :
    ‖waveDefect β V E (splicedWave L R) 0 - (-2*ε*v*ρ*Y)‖ ≤
      (6*M^2+M)*η := by
  let c := R 0 * L 1 - L 0 * R 1
  let c₀ := (1+ρ*(ε*(X+Complex.I*Y)))*(p+ρ*(ε*(X-Complex.I*Y))*q) -
    (1+ρ*(ε*(X-Complex.I*Y)))*(p+ρ*(ε*(X+Complex.I*Y))*q)
  have hforce : C*c₀ = -2*ε*v*ρ*Y := response_leading_force X Y ε ρ C v p q hgroup
  have hc : ‖c‖ ≤ 2*M^2 := by
    calc
      _ ≤ ‖R 0 * L 1‖ + ‖L 0 * R 1‖ := norm_sub_le _ _
      _ ≤ M*M + M*M := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul hR₀ hL₁ (norm_nonneg _) hM)
          (mul_le_mul hL₀ hR₁ (norm_nonneg _) hM)
      _ = _ := by ring
  have hdc : ‖c-c₀‖ ≤ 4*M*η := by
    let a := (1+ρ*(ε*(X+Complex.I*Y)))*(p+ρ*(ε*(X-Complex.I*Y))*q)
    let b := (1+ρ*(ε*(X-Complex.I*Y)))*(p+ρ*(ε*(X+Complex.I*Y))*q)
    have ha : ‖R 0 * L 1-a‖ ≤ 2*M*η :=
      response_product_error hM hη hR₀ hL₁₀ hdR₀ hdL₁
    have hb : ‖L 0 * R 1-b‖ ≤ 2*M*η :=
      response_product_error hM hη hL₀ hR₁₀ hdL₀ hdR₁
    calc
      _ = ‖(R 0 * L 1-a)-(L 0 * R 1-b)‖ := by congr 1; dsimp only [c,c₀,a,b]; ring
      _ ≤ ‖R 0 * L 1-a‖ + ‖L 0 * R 1-b‖ := norm_sub_le _ _
      _ ≤ 2*M*η + 2*M*η := add_le_add ha hb
      _ = _ := by ring
  rw [splicedWave_defect_at_zero, ← hforce]
  change ‖β 0*c + R 0*waveDefect β V E L 0-C*c₀‖ ≤ _
  calc
    _ = ‖((β 0-C)*c+C*(c-c₀)) + R 0*waveDefect β V E L 0‖ := by congr 1; ring
    _ ≤ (‖(β 0-C)*c‖+‖C*(c-c₀)‖)+‖R 0*waveDefect β V E L 0‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (η*(2*M^2)+M*(4*M*η))+M*η := by
      simp only [norm_mul]
      exact add_le_add (add_le_add (mul_le_mul hβ hc (norm_nonneg _) hη)
        (mul_le_mul hC hdc (norm_nonneg _) hM))
        (mul_le_mul hR₀ hres (norm_nonneg _) hM)
    _ = _ := by ring

/-- The quantitative consequence of the leading source force: uniform
nonvanishing and convergence of the normalized central displacement
to the complex Green profile. Neither central wave is divided by. -/
theorem response_source_profile_of_force (β V L R : ℤ → ℂ) (E X Y ε ρ : ℂ)
    {v y₀ M η K : ℝ} (hv : 0 < v) (hy₀ : 0 < y₀) (hY : y₀ ≤ ‖Y‖)
    (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hXY : X^2+Y^2 = 1) (hε : ε^2 = 1) (hρ : ‖ρ‖ = 1)
    (hR : ‖R 0‖ ≤ M)
    (hR₀ : ‖1+ρ*(ε*(X+Complex.I*Y))‖ ≤ M)
    (hL₀ : ‖1+ρ*(ε*(X-Complex.I*Y))‖ ≤ M)
    (hdR : ‖R 0-(1+ρ*(ε*(X+Complex.I*Y)))‖ ≤ η)
    (hdL : ‖L 0-(1+ρ*(ε*(X-Complex.I*Y)))‖ ≤ η)
    (hforce : ‖waveDefect β V E (splicedWave L R) 0 -
      (-2*ε*(v : ℂ)*ρ*Y)‖ ≤ K*η)
    (hsmall : K*η ≤ v*y₀) :
    let F := waveDefect β V E (splicedWave L R) 0
    let f₀ := v*y₀
    f₀ ≤ ‖F‖ ∧ F ≠ 0 ∧
      ‖splicedWave L R 0/F - (-(X+ε*(ρ.re : ℂ))/((v : ℂ)*Y))‖ ≤
        (2*M/f₀+M^2/f₀^2)*(K+1)*η := by
  intro F f₀
  let F₀ := -2*ε*(v : ℂ)*ρ*Y
  have hf₀ : 0 < f₀ := mul_pos hv hy₀
  have hεn : ‖ε‖ = 1 := by
    have h := congrArg norm hε
    rw [norm_pow, norm_one] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)
  have hnorm : ‖F₀‖ = 2*v*‖Y‖ := by
    simp [F₀,hρ,hεn,abs_of_pos hv]
  have hF₀ : 2*f₀ ≤ ‖F₀‖ := by
    rw [hnorm]
    simpa only [f₀, mul_assoc] using
      mul_le_mul_of_nonneg_left hY (show 0 ≤ 2*v by positivity)
  have hF : f₀ ≤ ‖F‖ := by
    have hh := norm_add_le F (F₀-F)
    rw [add_sub_cancel, norm_sub_rev] at hh
    have hdist : ‖F-F₀‖ ≤ K*η := hforce
    change K*η ≤ f₀ at hsmall
    linarith only [hh, hdist, hsmall, hF₀]
  have hY₀ : Y ≠ 0 := norm_pos_iff.mp (hy₀.trans_le hY)
  have hρ₀ : ρ ≠ 0 := norm_ne_zero_iff.mp (hρ ▸ one_ne_zero)
  have hv₀ : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  refine ⟨hF,norm_pos_iff.mp (hf₀.trans_le hF),?_⟩
  have hη₁ : η ≤ (K+1)*η := by nlinarith only [mul_nonneg hK hη]
  have hηK : K*η ≤ (K+1)*η := by nlinarith only [hη]
  have h₀ : f₀ ≤ ‖F₀‖ := (by linarith [hf₀] : f₀ ≤ 2*f₀).trans hF₀
  have h := responseSplice_ratio_error
    (s := (K+1)*η) (a := R 0) (b := L 0) (F := F) (F₀ := F₀)
    (by positivity) hf₀ hF h₀ hR hR₀ hL₀ (hdR.trans hη₁) (hdL.trans hη₁)
    (hforce.trans hηK)
  change ‖R 0*L 0/F-((1+ρ*(ε*(X+Complex.I*Y)))*(1+ρ*(ε*(X-Complex.I*Y))))/
    (-2*ε*(v : ℂ)*ρ*Y)‖ ≤ _ at h
  rw [response_leading_green X Y ε ρ (v : ℂ) hXY hε hY₀ hρ₀ hv₀,
    response_unit_phase_cosine hρ] at h
  simpa only [splicedWave, le_rfl, ite_true, mul_assoc] using h

/-- The source algebra at phase `φ`. The four wave estimates use `ρ = exp(i m φ)` with
signed `m`; the result is the corresponding cosine profile, not the phase-zero value. -/
theorem response_splice_source_profile (β V L R : ℤ → ℂ) (E C p q X Y ε : ℂ)
    (m : ℤ) (φ : ℝ) {v y₀ M η : ℝ} (hv : 0 < v) (hy₀ : 0 < y₀) (hY : y₀ ≤ ‖Y‖)
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hXY : X^2+Y^2 = 1) (hε : ε^2 = 1)
    (hgroup : C*(p-q) = Complex.I*(v : ℂ)) (hC : ‖C‖ ≤ M) (hβ : ‖β 0-C‖ ≤ η)
    (hL₀ : ‖L 0‖ ≤ M) (hL₁ : ‖L 1‖ ≤ M)
    (hR₀ : ‖R 0‖ ≤ M) (hR₁ : ‖R 1‖ ≤ M)
    (hres : ‖waveDefect β V E L 0‖ ≤ η)
    (hsmall : (6*M^2+M)*η ≤ v*y₀) :
    let ρ := Complex.exp ((((m : ℝ)*φ : ℝ) : ℂ)*Complex.I)
    let a₀ := 1+ρ*(ε*(X+Complex.I*Y))
    let b₀ := 1+ρ*(ε*(X-Complex.I*Y))
    let a₁ := p+ρ*(ε*(X+Complex.I*Y))*q
    let b₁ := p+ρ*(ε*(X-Complex.I*Y))*q
    ‖a₀‖ ≤ M → ‖b₀‖ ≤ M → ‖a₁‖ ≤ M → ‖b₁‖ ≤ M →
    ‖R 0-a₀‖ ≤ η → ‖L 0-b₀‖ ≤ η → ‖R 1-a₁‖ ≤ η → ‖L 1-b₁‖ ≤ η →
    let F := waveDefect β V E (splicedWave L R) 0
    let f₀ := v*y₀
    ‖F-(-2*ε*(v : ℂ)*ρ*Y)‖ ≤ (6*M^2+M)*η ∧
    f₀ ≤ ‖F‖ ∧ F ≠ 0 ∧
      ‖splicedWave L R 0/F -
          (-(X+ε*(Real.cos ((m : ℝ)*φ) : ℂ))/((v : ℂ)*Y))‖ ≤
        (2*M/f₀+M^2/f₀^2)*(6*M^2+M+1)*η := by
  intro ρ a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ hda₀ hdb₀ hda₁ hdb₁ F f₀
  have hnorm : ‖ρ‖ = 1 := by simp [ρ,Complex.norm_exp,Complex.mul_re]
  have hphase : ρ.re = Real.cos ((m : ℝ)*φ) := Complex.exp_ofReal_mul_I_re _
  have hforce := response_force_near_leading β V L R E C (v : ℂ) p q X Y ε ρ
    hM hη hgroup hC hβ hL₀ hL₁ hR₀ hR₁ hb₁ ha₁ hdb₀ hda₀ hdb₁ hda₁ hres
  refine ⟨hforce,?_⟩
  have h := response_source_profile_of_force β V L R E X Y ε ρ hv hy₀ hY
    hη (by positivity) hXY hε hnorm hR₀ ha₀ hb₀ hda₀ hdb₀ hforce hsmall
  rw [hphase] at h
  exact h

end ExtendedHarper
