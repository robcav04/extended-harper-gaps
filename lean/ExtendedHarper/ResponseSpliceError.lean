import ExtendedHarper.ExponentialTails
import ExtendedHarper.RowResponse

/-! The point-force response estimate: lose only one resolvent-column
norm when pairing the splice defect, not the full resolvent norm. -/

noncomputable section
namespace ExtendedHarper

open scoped InnerProductSpace

/-- The exact splice estimates and the self-adjoint resolvent column
give an order-`s` correction when the defect is order `s μ` and the
decay and spectral distances are both order `μ`. This works also at
complex energies and uniformly over every choice of lifted profiles
meeting the displayed bounds. -/
theorem responseSplice_source_error {J : RowOperator} (hself : IsSelfAdjoint J)
    (β V L R : ℤ → ℂ) (E F : ℂ) {μ b s M c f₀ η K W : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hM : 0 ≤ M) (hc : 0 < c) (hb : c*μ ≤ b)
    (hf₀ : 0 < f₀) (hF : f₀ ≤ ‖F‖) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hηK : η ≤ K*s*μ) (hW : 0 ≤ W)
    (hE : E ∉ spectrum ℂ J) (hres : ‖resolvent J E‖ ≤ W/μ)
    (hJ : ∀ (u : Row) (j : ℤ), J u j =
      (starRingEnd ℂ) (β (j-1)) * u (j-1) + V j * u j + β j * u (j+1))
    (hL : ∀ j ≤ 0, ‖L j‖ ≤ M*exponentialTail b j)
    (hR : ∀ j ≥ 0, ‖R j‖ ≤ M*exponentialTail b j)
    (hdL : ∀ j < 0, ‖waveDefect β V E L j‖ ≤ η*exponentialTail b j)
    (hdR : ∀ j > 0, ‖waveDefect β V E R j‖ ≤ η*exponentialTail b j)
    (hforce : waveDefect β V E (splicedWave L R) 0 = F) :
    ‖(resolvent J E rowOrigin) 0 - splicedWave L R 0/F‖ ≤
      ((M^2/f₀)*(M*K/f₀)+W*(M*K/f₀)^2)*(1+1/c)*s := by
  have hb₀ : 0 < b := (mul_pos hc hμ).trans_le hb
  have hF₀ : 0 < ‖F‖ := hf₀.trans_le hF
  obtain ⟨f,d,hf,-,he,hfSq,hdSq⟩ :=
    splicedWave_row_equation β V L R E F hb₀ hM hη
      (norm_pos_iff.mp hF₀) hJ hL hR hdL hdR hforce
  let r := Real.sqrt (1+1/b)
  have hwall : 0 ≤ 1+1/b := by positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrSq : r^2 = 1+1/b := Real.sq_sqrt hwall
  have hfb : ‖f‖ ≤ (M^2 / ‖F‖)*r := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow, hrSq]
  have hdb : ‖d‖ ≤ (M*η / ‖F‖)*r := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow, hrSq]
  have hfb' : ‖f‖ ≤ (M^2/f₀)*r :=
    hfb.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hf₀ hF) hr)
  have hdb' : ‖d‖ ≤ (M*K/f₀)*s*μ*r := by
    refine hdb.trans (mul_le_mul_of_nonneg_right ?_ hr)
    calc
      _ ≤ M*η/f₀ := div_le_div_of_nonneg_left (by positivity) hf₀ hF
      _ ≤ M*(K*s*μ)/f₀ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hηK hM) hf₀.le
      _ = _ := by ring
  have hdec : μ*r^2 ≤ 1+1/c := by
    rw [hrSq, mul_add, mul_one, mul_one_div]
    have hd : μ/b ≤ 1/c := by
      rw [div_le_div_iff₀ hb₀ hc, one_mul, mul_comm μ c]
      exact hb
    exact add_le_add hμ₁ hd
  have he := response_splice_green_error hself hE he
  have hcol (q : Row) : inner ℂ rowOrigin q = q 0 := by
    simp [rowOrigin, lp.inner_single_left]
  rw [hcol,hcol,hf] at he
  refine he.trans ?_
  let A := M^2/f₀
  let B := M*K/f₀
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnorm : ‖f‖ + ‖resolvent J E‖*‖d‖ ≤ A*r+(W/μ)*(B*s*μ*r) :=
    add_le_add hfb' (mul_le_mul hres hdb' (norm_nonneg _) (by positivity))
  calc
    _ ≤ (A*r+(W/μ)*(B*s*μ*r)) * (B*s*μ*r) :=
      mul_le_mul hnorm hdb' (norm_nonneg _) (by positivity)
    _ = (A*B+W*B^2*s)*(μ*r^2)*s := by field_simp
    _ ≤ (A*B+W*B^2)*(1+1/c)*s := by
      apply mul_le_mul_of_nonneg_right _ hs
      apply mul_le_mul _ hdec (by positivity) (by positivity)
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hs₁)

/-- Turning the two central amplitudes and the nonzero force into the
source displacement loses only a constant on a uniform lower bound for
the force; neither central amplitude is in a denominator. -/
theorem responseSplice_ratio_error {a b a₀ b₀ F F₀ : ℂ} {s M f₀ : ℝ}
    (hs : 0 ≤ s) (hf₀ : 0 < f₀)
    (hF : f₀ ≤ ‖F‖) (hF₀ : f₀ ≤ ‖F₀‖)
    (ha : ‖a‖ ≤ M) (ha₀ : ‖a₀‖ ≤ M) (hb₀ : ‖b₀‖ ≤ M)
    (hda : ‖a-a₀‖ ≤ s) (hdb : ‖b-b₀‖ ≤ s) (hdF : ‖F-F₀‖ ≤ s) :
    ‖a*b/F-a₀*b₀/F₀‖ ≤ (2*M/f₀+M^2/f₀^2)*s := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  have hn : F ≠ 0 := norm_pos_iff.mp (hf₀.trans_le hF)
  have hn₀ : F₀ ≠ 0 := norm_pos_iff.mp (hf₀.trans_le hF₀)
  have hab : ‖a*b-a₀*b₀‖ ≤ 2*M*s := by
    calc
      _ = ‖a*(b-b₀)+(a-a₀)*b₀‖ := by congr 1; ring
      _ ≤ ‖a*(b-b₀)‖+‖(a-a₀)*b₀‖ := norm_add_le _ _
      _ ≤ M*s + s*M := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul ha hdb (norm_nonneg _) hM)
          (mul_le_mul hda hb₀ (norm_nonneg _) hs)
      _ = _ := by ring
  have hleft : ‖(a*b-a₀*b₀)/F‖ ≤ 2*M/f₀*s := by
    rw [norm_div, show 2*M/f₀*s = (2*M*s)/f₀ by ring]
    exact div_le_div_of_nonneg_right hab (norm_nonneg _) |>.trans
      (div_le_div_of_nonneg_left (by positivity) hf₀ hF)
  have hright : ‖(a₀*b₀)*(F₀-F)/(F*F₀)‖ ≤ M^2/f₀^2*s := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_sub_rev,
      show M^2/f₀^2*s = (M^2*s)/f₀^2 by ring]
    have htop : ‖a₀‖*‖b₀‖*‖F-F₀‖ ≤ M^2*s :=
      mul_le_mul (by simpa only [pow_two] using
        (mul_le_mul ha₀ hb₀ (norm_nonneg _) hM)) hdF (norm_nonneg _) (sq_nonneg _)
    have hbot : f₀^2 ≤ ‖F‖*‖F₀‖ := by
      simpa only [pow_two] using mul_le_mul hF hF₀ hf₀.le (norm_nonneg _)
    exact (div_le_div_of_nonneg_right htop (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hf₀) hbot)
  calc
    _ = ‖(a*b-a₀*b₀)/F+(a₀*b₀)*(F₀-F)/(F*F₀)‖ := by congr 1; field_simp; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hleft hright)
    _ = _ := by ring

end ExtendedHarper
