import ExtendedHarper.TransferTrial

/-! Scale inequalities for the collapsing interior region of the weak-gap estimates
(Appendix A.1). The residual is a hypothesis here. -/

noncomputable section
namespace ExtendedHarper

/-- The three contributions to the transfer error, divided by the decay
clearance `μ Y`, have exactly the scales printed in the appendix. -/
theorem waveResidual_div_clearance (μ s Y v : ℝ)
    (hμ : 0 < μ) (hY : 0 < Y) (hv : 0 < v) :
    let γ := μ*Y/v
    (μ*s^2+s*|γ|+|γ|^2)/Y/(μ*Y) =
      (s/Y)^2+(s/Y)/v+μ/v^2 := by
  dsimp
  rw [abs_of_nonneg (by positivity : 0 ≤ μ*Y/v)]
  field_simp
  <;> ring

/-- A single fixed enlargement of the angular cutoff controls the error all
the way down to `Y ≥ L s`, rather than only on a compact interior window. -/
theorem waveResidual_nearEdge_small (K v : ℝ) (hK : 0 ≤ K) (hv : 0 < v) :
    ∃ L > 0, ∃ μ₀ > 0, ∀ μ s Y : ℝ, 0 < μ → μ ≤ μ₀ →
      0 < s → L*s ≤ Y →
      let γ := μ*Y/v
      K*((μ*s^2+s*|γ|+|γ|^2)/Y/(μ*Y)) ≤ 1/4 := by
  let M := max 1 K
  let V := max 1 (1/v)
  let L := 24*M*V
  let μ₀ := v^2/(24*M)
  have hM : 1 ≤ M := le_max_left _ _
  have hV : 1 ≤ V := le_max_left _ _
  have hpM : 0 < M := zero_lt_one.trans_le hM
  have hpV : 0 < V := zero_lt_one.trans_le hV
  have hL : 0 < L := by dsimp [L]; positivity
  have hμ₀ : 0 < μ₀ := by dsimp [μ₀]; positivity
  refine ⟨L,hL,μ₀,hμ₀,?_⟩
  intro μ s Y hμ hμ1 hs hcut
  have hY : 0 < Y := (mul_pos hL hs).trans_le hcut
  dsimp only
  rw [waveResidual_div_clearance μ s Y v hμ hY hv]
  let q := s/Y
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqL : q ≤ 1/L := by
    dsimp [q]
    rw [div_le_div_iff₀ hY hL,one_mul,mul_comm s L]
    exact hcut
  have hL1 : 1 ≤ L := by
    dsimp [L]
    calc
      1 ≤ 24*1*1 := by norm_num
      _ ≤ 24*M*V := mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hV
        (by norm_num) (by positivity)
  have hq1 : q ≤ 1 := hqL.trans ((div_le_iff₀ hL).mpr (by simpa using hL1))
  have hVM : 1/v ≤ V := le_max_right _ _
  have hKM : K ≤ M := le_max_right _ _
  have hqV : q*V ≤ 1/(24*M) := by
    apply (le_div_iff₀ (by positivity : 0 < 24*M)).mpr
    have hb := (le_div_iff₀ hL).mp hqL
    unfold L at hb
    nlinarith only [hb]
  have hq2 : q^2 ≤ q*V := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hq1.trans hV) hq
  have hqv : q/v ≤ q*V := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hVM hq
  have hmv : μ/v^2 ≤ 1/(24*M) := by
    apply (div_le_iff₀ (by positivity : 0 < v^2)).mpr
    simpa [μ₀,div_eq_mul_inv,mul_comm] using hμ1
  change K*(q^2+q/v+μ/v^2) ≤ _
  have hsum : 0 ≤ q^2+q/v+μ/v^2 := by positivity
  calc
    _ ≤ M*(q^2+q/v+μ/v^2) := mul_le_mul_of_nonneg_right hKM hsum
    _ ≤ M*(3*(1/(24*M))) := mul_le_mul_of_nonneg_left
      (by linarith [hq2.trans hqV,hqv.trans hqV,hmv]) hpM.le
    _ ≤ (1/4 : ℝ) := by
      have hh : M*(3*(1/(24*M))) = 1/8 := by field_simp <;> ring
      rw [hh]
      norm_num

/-- The angular cutoff leaves a distance only `L² s²` from the limiting
scaled energies. This is the inner contribution to the edge error. -/
theorem waveExclusion_innerEdge_error (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ 1-Real.sqrt (1-p^2) ∧ 1-Real.sqrt (1-p^2) ≤ p^2 := by
  have hn : 0 ≤ 1-p^2 := by nlinarith
  have hq : (Real.sqrt (1-p^2))^2 = 1-p^2 := Real.sq_sqrt hn
  have hq₀ := Real.sqrt_nonneg (1-p^2)
  have hq₁ : Real.sqrt (1-p^2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1-p^2 ≤ 1 by linarith [sq_nonneg p])
  exact ⟨by linarith, by nlinarith [mul_nonneg hq₀ (sub_nonneg.mpr hq₁)]⟩

end ExtendedHarper
