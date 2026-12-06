import ExtendedHarper.NearRationalGrowth
import ExtendedHarper.NonsingularZeroContinuity

/-! The terminal continued-fraction case: at exact rational frequency the
phase displacement is zero and one can take the long step to infinity. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1100000

theorem finiteGrowth_detOne_tendsto (A : JacobiCocycle) (ω : 𝕋) (hc : Continuous A)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) :
    Tendsto (finiteGrowth A ω) atTop (𝓝 (cocycleLyapunov A ω)) := by
  have hd (φ : 𝕋) : (A φ).det ≠ 0 := norm_ne_zero_iff.mp (by rw [hdet]; norm_num)
  have hdi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ := by
    simp only [hdet,Real.log_one]
    exact integrable_const _
  obtain ⟨l,hl⟩ := shiftedCocycle_growth_limit A ω hc (Eventually.of_forall hd) hdi
  have he := hl.limUnder_eq
  change cocycleLyapunov A ω = l at he
  rw [he]
  exact hl

theorem finiteGrowth_rational_terminal (A : JacobiCocycle) (x : ℝ)
    {D : ℕ} (hP : ∀ i j, PhasePolynomial D (fun θ => A θ i j))
    (hA : Continuous A) (hn : ∀ θ, (A θ).det ≠ 0)
    {K : ℝ} (hK : 2 ≤ K) (hAn : ∀ θ, ‖avalancheNormalize (A θ)‖ ≤ K)
    {a : ℤ} {q N : ℕ} (hq : 0 < q) (hd : q ∣ N) (hN : 0 < N)
    (hx : x = (a : ℝ)/(q : ℝ))
    {κ ε : ℝ} (hκ : 0 < κ) :
    let B := avalancheNormalize ∘ A
    let ω := longitudinalRotation x 1
    let l := finiteGrowth B ω N
    let l₂ := finiteGrowth B ω (N+N)
    100*κ ≤ l → (9/10 : ℝ)*l ≤ l₂ → 2048 ≤ Real.exp ((N : ℝ)*l/2) →
    (μ₀).real (badGrowth B ω N κ) ≤ ε →
    (μ₀).real (badGrowth B ω (N+N) κ) ≤ ε →
    |cocycleLyapunov B ω+l-2*l₂| ≤
      200/(Real.exp ((N : ℝ)*l/2)*(N : ℝ)) + 8*Real.log K*ε := by
  dsimp only
  intro hp hf hm hb₁ hb₂
  let B := avalancheNormalize ∘ A
  let ω := longitudinalRotation x 1
  let l := finiteGrowth B ω N
  let l₂ := finiteGrowth B ω (N+N)
  let e := 200/(Real.exp ((N : ℝ)*l/2)*(N : ℝ)) + 8*Real.log K*ε
  have hB := continuous_avalancheNormalize_comp hA hn
  have hdet (θ : 𝕋) : ‖(B θ).det‖ = 1 := avalancheNormalize_det_norm _ (hn θ)
  let M (s : ℕ) := 3^(s+1)
  have hM₂ (s : ℕ) : 2 ≤ M s := by
    dsimp [M]
    rw [pow_succ']
    have hpw : 0 < (3 : ℕ)^s := by positivity
    omega
  have hMtop : Tendsto M atTop atTop := by
    apply tendsto_atTop_mono (f := fun s : ℕ => s) _ tendsto_id
    intro s
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      have hs : M (s+1) = 3*M s := by simp only [M,pow_succ']
      rw [hs]
      have hh := hM₂ s
      omega
  have hMNtop : Tendsto (fun s => M s*N) atTop atTop :=
    tendsto_atTop_mono (fun s => by rw [mul_comm]; exact Nat.le_mul_of_pos_left _ hN) hMtop
  have hLc := (finiteGrowth_detOne_tendsto B ω hB hdet).comp hMNtop
  have hleft : Tendsto (fun s => |finiteGrowth B ω (M s*N)+l-2*l₂|) atTop
      (𝓝 |cocycleLyapunov B ω+l-2*l₂|) :=
    ((hLc.add_const l).sub_const (2*l₂)).abs
  have hRc : Tendsto (fun s => ((M s : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hMtop
  have hright : Tendsto (fun s => e+4*Real.log K/((M s : ℕ) : ℝ)) atTop (𝓝 e) := by
    simpa only [div_eq_mul_inv,mul_zero,add_zero,Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp hRc).const_mul (4*Real.log K)).const_add e
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards with s
  let m := M s-1
  have hm₀ : 0 < m := by have := hM₂ s; dsimp [m]; omega
  have hmM : m+1 = M s := by have := hM₂ s; dsimp [m]; omega
  have hmR : (m : ℝ)+1 = (M s : ℝ) := by exact_mod_cast hmM
  have hlong := finiteGrowth_nearRational_long_scale A x hP hA hn hK hAn hq hd hN hm₀ (s := s+1) (t := 1)
    (Or.inl rfl) (by rw [hmM]; simp [M]) hκ (δ := 0) le_rfl (by rw [hx,sub_self,abs_zero,mul_zero])
    hp hf hm hb₁ hb₂
  rw [hmM,hmR] at hlong
  simpa only [mul_zero,zero_div,add_zero,show 4*Real.log K*(2*ε) = 8*Real.log K*ε by ring,
    e,l,l₂,B,ω] using hlong

#print axioms finiteGrowth_rational_terminal
end ExtendedHarper
