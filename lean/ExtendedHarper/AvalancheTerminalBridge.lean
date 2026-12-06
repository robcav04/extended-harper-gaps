import ExtendedHarper.AvalancheGapBridge
import ExtendedHarper.AvalancheRationalTerminal

/-! A finite denominator chain can end before crossing its next target.
Use one aligned short window and then take the exact rational limit. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1200000

theorem finiteGrowth_terminal_bridge {K κ c d : ℝ} (hK : 2 ≤ K)
    (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hd : 0 < d) (hd₁ : d ≤ 1/32) (hck : 8*d ≤ c*κ)
    (D G M : ℕ) (hG : 0 < G) :
    ∃ W > 0, ∀ᶠ q₀ : ℕ in atTop,
      ∀ (A : JacobiCocycle) (x : ℝ),
      (∀ i j, PhasePolynomial D (fun θ => A θ i j)) → Continuous A →
      (∀ θ, (A θ).det ≠ 0) → (∀ θ, ‖avalancheNormalize (A θ)‖ ≤ K) →
      ∀ {a : ℤ} {q N : ℕ}, q₀ ≤ q → (q : ℝ) ≤ Real.exp (q₀ : ℝ) →
      q₀ ≤ N → (N : ℝ) ≤ (M : ℝ)*(q₀ : ℝ) → x = (a : ℝ)/(q : ℝ) →
      let B := avalancheNormalize ∘ A
      let ω := longitudinalRotation x 1
      let L := finiteGrowth B ω
      100*κ ≤ L N → (9/10 : ℝ)*L N ≤ L (N+N) →
      120*κ ≤ avalancheScaleCenter L N →
      (∀ n ≥ N, (μ₀).real (badGrowth B ω n κ) ≤ Real.exp (-c*κ*(q₀ : ℝ))) →
      (∀ n ≥ G*q, (μ₀).real (badGrowth B ω n κ) ≤ Real.exp (-c*κ*(q : ℝ))) →
      |cocycleLyapunov B ω-avalancheScaleCenter L N| ≤ W*Real.exp (-d*(q₀ : ℝ)/2) := by
  obtain ⟨W,hW,hw⟩ := finiteGrowth_exponential_short_window hK hκ hc hc₁ hd hck (B := 12)
  let R := Real.log (8*K)+5*Real.log K
  let C := 200+8*Real.log K
  have hlog := Real.log_nonneg (show 1 ≤ K by linarith)
  have hlog' := Real.log_nonneg (show 1 ≤ 8*K by linarith)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f (q : ℕ) := Real.exp (-d*(q : ℝ)/2)
  let W' := W+2*R
  have hW' : 0 < W' := by dsimp [W']; linarith
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun q : ℕ => d*(q : ℝ)/2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < d/2)).congr (fun _ => by ring)
    simpa only [f,Function.comp_def,neg_div,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  have hsmall : ∀ᶠ q in atTop, W'*f q ≤ κ := by
    have ht' := ht.const_mul W'
    rw [mul_zero] at ht'
    exact (ht'.eventually (gt_mem_nhds hκ)).mono (fun _ h => h.le)
  have h42 : ∀ᶠ q : ℕ in atTop, 42 ≤ κ*(q : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hκ).eventually_ge_atTop 42
  refine ⟨C+3*W',by positivity,?_⟩
  filter_upwards [avalanche_huge_gap_first_scale G M hG hd hd₁,hw,hsmall,h42,
    eventually_gt_atTop (0 : ℕ)] with q₀ hfirst hw hsmall h42 hq₀
  intro A x hP hA hn hnorm a q N hq hqexp hN hNM hx
  dsimp only
  intro hpos hflat hcenter hbad₀ hbad
  let B := avalancheNormalize ∘ A
  let ω := longitudinalRotation x 1
  let L := finiteGrowth B ω
  let e := W'*f q₀
  have he : e ≤ κ := hsmall
  have hB := continuous_avalancheNormalize_comp hA hn
  have hdet (φ : 𝕋) : ‖(B φ).det‖ = 1 := avalancheNormalize_det_norm _ (hn φ)
  obtain ⟨T,hqT,hGT,h2T,hTupper,_,hTlow⟩ := hfirst hq hqexp hN hNM
  have hNpos : 0 < N := hq₀.trans_le hN
  have hqpos : 0 < q := hq₀.trans_le hq
  have hTpos : 0 < T := hNpos.trans_le (by omega)
  have hT₁ : (T : ℝ) ≤ Real.exp (12*(q₀ : ℝ))*(N : ℝ) := hTupper.trans
    ((Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) q₀])).trans
      (le_mul_of_one_le_right (Real.exp_nonneg _) (by exact_mod_cast hNpos)))
  have hc₀ : 110*κ ≤ avalancheScaleCenter L N := by
    change 120*κ ≤ avalancheScaleCenter L N at hcenter
    linarith only [hcenter,hκ]
  have h := avalanche_bridge_of_pair (hw B ω hB hdet hnorm hN h2T hT₁ hpos hflat hc₀ hbad₀)
  have hR' : 2*R*(N : ℝ)/(T : ℝ) ≤ 2*R*f q₀ := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hTlow.trans (Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) q₀)]))) (by positivity)
  have hE' : W*f q₀+2*R*(N : ℝ)/(T : ℝ) ≤ e :=
    (add_le_add le_rfl hR').trans_eq (by dsimp [e,W']; ring)
  have hbT : AvalancheScaleBridge L N T e := ⟨h.1.trans hE',h.2.trans hE'⟩
  have hcenterT : 100*κ+e ≤ avalancheScaleCenter L N := by linarith only [hcenter,he,hκ]
  have hguard := hbT.guard (κ := κ) (by linarith only [he,hκ]) hcenterT
  have hTq : q ≤ T := (Nat.le_mul_of_pos_left _ hG).trans hGT
  have hTq₀ : (q₀ : ℝ) ≤ T := Nat.cast_le.mpr (hq.trans hTq)
  let u := (T : ℝ)*L T/2
  have hu : 50*κ*(q₀ : ℝ) ≤ u := by
    have h₁ := mul_le_mul_of_nonneg_left hTq₀ hκ.le
    have h₂ := mul_le_mul_of_nonneg_left hguard.1 (Nat.cast_nonneg (α := ℝ) T)
    dsimp [u]
    nlinarith only [h₁,h₂]
  have hmass : 2048 ≤ Real.exp u := by linarith only [hu,h42,Real.add_one_le_exp u]
  have hterm := finiteGrowth_rational_terminal A x hP hA hn hK hnorm hqpos hqT hTpos hx hκ
    hguard.1 hguard.2 hmass (hbad T hGT) (hbad (T+T) (by omega))
  have hlong : Real.exp (-c*κ*(q : ℝ)) ≤ f q₀ := by
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg (α := ℝ) q)
    have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq : (q₀ : ℝ) ≤ q) hd.le
    nlinarith only [h₁,h₂,mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) q₀)]
  have hfrac : 200/(Real.exp u*(T : ℝ)) ≤ 200*f q₀ := by
    have hu' : d*(q₀ : ℝ)/2 ≤ u := by
      have h₁ := mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg (α := ℝ) q₀)
      have h₂ := mul_le_mul_of_nonneg_right hc₁ (mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) q₀))
      nlinarith only [h₁,h₂,hu,h42]
    have hu'' : Real.exp (d*(q₀ : ℝ)/2) ≤ Real.exp u*(T : ℝ) := (Real.exp_le_exp.mpr hu').trans
      (le_mul_of_one_le_right (Real.exp_nonneg u) (by exact_mod_cast hTpos))
    exact (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hu'').trans_eq (by
      dsimp [f]
      rw [show -d*(q₀ : ℝ)/2 = -(d*(q₀ : ℝ)/2) by ring,Real.exp_neg,div_eq_mul_inv])
  have hlimit : |cocycleLyapunov B ω-avalancheScaleCenter L T| ≤ C*f q₀ := by
    have hh := (add_le_add hfrac (mul_le_mul_of_nonneg_left hlong (show 0 ≤ 8*Real.log K by positivity))).trans_eq
      (show 200*f q₀+8*Real.log K*f q₀=C*f q₀ by dsimp [C]; ring)
    convert hterm.trans hh using 2
    unfold avalancheScaleCenter
    ring
  change |cocycleLyapunov B ω-avalancheScaleCenter L N| ≤ _
  rw [show cocycleLyapunov B ω-avalancheScaleCenter L N =
    (cocycleLyapunov B ω-avalancheScaleCenter L T)+(avalancheScaleCenter L T-avalancheScaleCenter L N) by ring]
  exact (abs_add_le ..).trans ((add_le_add hlimit hbT.center_le).trans_eq (by dsimp [e,f]; ring))

#print axioms finiteGrowth_terminal_bridge
end ExtendedHarper
