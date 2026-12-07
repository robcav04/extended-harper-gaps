import ExtendedHarper.ResponseWaveBasis
import ExtendedHarper.ResponseLiftBounds

/-! Match the scaled wave basis and cone constants on one small-strength
interval, independently of phase and the inner real energy coordinate. -/

noncomputable section
namespace ExtendedHarper

open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ComplexConjugate

/-- Both one-site exponentials have the prescribed growing and decaying moduli; their
inverse factors at the preceding site cost only the size of the complex offset. -/
theorem responseGrowth_offsets (t μ v Y : ℝ)
    (hsmall : |t| + |μ*Y/v| ≤ 1) :
    let a := complexCarrier (responseOffset t μ v (Y : ℂ) false) 1
    let d := complexCarrier (responseOffset t μ v (Y : ℂ) true) 1
    let b := μ*Y/v
    a ≠ 0 ∧ d ≠ 0 ∧ ‖a‖ = Real.exp b ∧ ‖d‖ = Real.exp (-b) ∧
      ‖a⁻¹-1‖ ≤ 2*(|t| + |b|) ∧ ‖d⁻¹-1‖ ≤ 2*(|t| + |b|) := by
  intro a d b
  have hTm : responseOffset t μ v (Y : ℂ) false = (t : ℂ)-Complex.I*(b : ℂ) := by
    change (t : ℂ)-Complex.I*(μ : ℂ)*(Y : ℂ)/(v : ℂ) = _
    push_cast [b]
    ring
  have hTp : responseOffset t μ v (Y : ℂ) true = (t : ℂ)+Complex.I*(b : ℂ) := by
    change (t : ℂ)+Complex.I*(μ : ℂ)*(Y : ℂ)/(v : ℂ) = _
    push_cast [b]
    ring
  have he (X : ℂ) : complexCarrier X 1 = Complex.exp (X*Complex.I) := by
    simp [complexCarrier]
  have ham : a = Complex.exp ((t : ℂ)*Complex.I + (b : ℂ)) := by
    dsimp only [a]
    rw [he, hTm]
    congr 1
    linear_combination -(b : ℂ)*Complex.I_sq
  have hdp : d = Complex.exp ((t : ℂ)*Complex.I - (b : ℂ)) := by
    dsimp only [d]
    rw [he, hTp]
    congr 1
    linear_combination (b : ℂ)*Complex.I_sq
  have hn₁ : ‖(t : ℂ)*Complex.I+(b : ℂ)‖ ≤ |t| + |b| := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_add_le ((t : ℂ)*Complex.I) (b : ℂ)
  have hn₂ : ‖(t : ℂ)*Complex.I-(b : ℂ)‖ ≤ |t| + |b| := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_sub_le ((t : ℂ)*Complex.I) (b : ℂ)
  refine ⟨ham ▸ Complex.exp_ne_zero _,hdp ▸ Complex.exp_ne_zero _,?_,?_,?_,?_⟩
  · rw [ham, Complex.norm_exp]
    simp [Complex.mul_re]
  · rw [hdp, Complex.norm_exp]
    simp [Complex.mul_re]
  · rw [ham, ← Complex.exp_neg]
    exact (Complex.norm_exp_sub_one_le (by rw [norm_neg]; exact hn₁.trans hsmall)).trans
      (mul_le_mul_of_nonneg_left (by rw [norm_neg]; exact hn₁) (by norm_num))
  · rw [hdp, ← Complex.exp_neg]
    exact (Complex.norm_exp_sub_one_le (by rw [norm_neg]; exact hn₂.trans hsmall)).trans
      (mul_le_mul_of_nonneg_left (by rw [norm_neg]; exact hn₂) (by norm_num))

/-- Choose one basis cap and one rate error constant at all bounded
inner coordinates. The cone smallness is the extra factor of strength
between the defect and the exponential splitting. -/
theorem responseGrowth_scales {P Z F M₀ D βmin b₀ : ℝ} {h : ℕ}
    (hP : 0 ≤ P) (hZ : 0 ≤ Z) (hF : 0 ≤ F) (hM₀ : 0 ≤ M₀)
    (hD : 0 < D) (hβ : 0 < βmin) (hb₀ : 0 < b₀) :
    ∃ K H : ℝ, 1 ≤ K ∧ 0 ≤ H ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ M b : ℝ, 0 ≤ M → M ≤ M₀ → b₀*s^h ≤ b →
        let η := P*s
        let ζ := Z*s
        let σ := F*s^(h+1)
        let e := η+ζ*(M+η)
        2*e*(2*M+e) ≤ D/2 ∧
        max 1 (max (8*(M+e)) (16*(M+e)/D)) ≤ K ∧
        K*σ/βmin ≤ H*s^(h+1) ∧ 4*(H*s^(h+1)) ≤ 1 ∧ 4*(H*s^(h+1)) ≤ b := by
  let E (s : ℝ) := P*s+Z*s*(M₀+P*s)
  let K := max 1 (max (8*(M₀+1)) (16*(M₀+1)/D))
  let H := K*F/βmin
  have hK : 1 ≤ K := le_max_left _ _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hE : Continuous E := by dsimp [E]; fun_prop
  let G (s : ℝ) := 2*E s*(2*M₀+E s)
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hlim (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : f 0 = 0) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≤ r := by
    have h := (hf.continuousAt (x := (0 : ℝ))).tendsto
    rw [hf₀] at h
    exact (h.eventually (eventually_le_nhds hr)).filter_mono nhdsWithin_le_nhds
  have h₁ := hlim E hE (by simp [E]) zero_lt_one
  have h₂ := hlim G hG (by simp [G,E]) (half_pos hD)
  have h₃ := hlim (fun s => 4*(H*s^(h+1))) (by fun_prop) (by simp) zero_lt_one
  have h₄ := hlim (fun s => 4*H*s) (by fun_prop) (by simp) hb₀
  refine ⟨K,H,hK,hH,?_⟩
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  filter_upwards [hp,h₁,h₂,h₃,h₄] with s hs h1 h2 h3 h4 M b hM hMM hb
  dsimp only
  let e := P*s+Z*s*(M+P*s)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hge : e ≤ E s := by
    dsimp only [e,E]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hMM le_rfl) (by positivity))
  have htop : M+e ≤ M₀+1 := add_le_add hMM (hge.trans h1)
  refine ⟨?_,?_ ,?_,h3,?_⟩
  · exact (mul_le_mul ((mul_le_mul_of_nonneg_left hge (by norm_num)))
      (add_le_add (mul_le_mul_of_nonneg_left hMM (by norm_num)) hge)
      (by positivity) (by positivity)).trans h2
  · exact max_le_max le_rfl (max_le_max (mul_le_mul_of_nonneg_left htop (by norm_num))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htop (by norm_num)) hD.le))
  · dsimp [H]
    exact le_of_eq (by ring)
  · calc
      _ = (4*H*s)*s^h := by rw [pow_succ]; ring
      _ ≤ b₀*s^h := mul_le_mul_of_nonneg_right h4 (pow_nonneg hs.le _)
      _ ≤ _ := hb

end ExtendedHarper
