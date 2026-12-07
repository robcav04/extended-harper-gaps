import ExtendedHarper.AnalyticAvalancheGapBridge
import ExtendedHarper.AvalancheInductionChain
import ExtendedHarper.AvalancheGapBridge
import ExtendedHarper.AvalancheRationalTerminal
import ExtendedHarper.ScaleContinuedFraction

/-! Across denominator gaps and at exact rational endpoints, polynomial
approximations of finite products suffice for positive finite growth. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology GenContFract
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1600000

private theorem proxy_badGrowth_mono (B : JacobiCocycle) (ω : 𝕋) (n : ℕ)
    {κ : ℝ} (hκ : 0 < κ) :
    (μ₀).real (badGrowth B ω n κ) ≤ (μ₀).real (badGrowth B ω n (κ/4)) := by
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro φ hφ
  change κ/4 ≤ |pointGrowth B ω n φ-finiteGrowth B ω n|
  change κ ≤ |pointGrowth B ω n φ-finiteGrowth B ω n| at hφ
  linarith

private theorem proxy_badGrowth_measurable {B : JacobiCocycle} (hB : Continuous B)
    (ω : 𝕋) (hdet : ∀ φ, ‖(B φ).det‖ = 1) (n : ℕ) (κ : ℝ) :
    MeasurableSet (badGrowth B ω n κ) := by
  have hc (m : ℕ) : Continuous (jacobiCocycleProduct B ω m) := by
    induction m with
    | zero => exact continuous_const
    | succ m ih => exact (hB.comp (continuous_id.add continuous_const)).mul ih
  have hne (p : 𝕋) : ‖jacobiCocycleProduct B ω n p‖ ≠ 0 := by
    intro hz
    have hh := norm_det_cocycleProduct_one B ω hdet n p
    rw [norm_eq_zero.mp hz,Matrix.det_zero,norm_zero] at hh
    norm_num at hh
  have hl : Continuous (fun θ => pointGrowth B ω n θ - finiteGrowth B ω n) :=
    (((hc n).norm.log hne).div_const (n : ℝ)).sub continuous_const
  exact (isClosed_le continuous_const hl.abs).measurableSet

theorem finiteGrowth_rational_terminal_detOne (B : JacobiCocycle) (x : ℝ)
    (hB : Continuous B) (hdet : ∀ θ, ‖(B θ).det‖ = 1)
    {K : ℝ} (hK : 2 ≤ K) (hAn : ∀ θ, ‖B θ‖ ≤ K)
    {a : ℤ} {q N : ℕ} (hq : 0 < q) (hd : q ∣ N) (hN : 0 < N)
    (hx : x = (a : ℝ)/(q : ℝ))
    {κ ε : ℝ} (hκ : 0 < κ) :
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
  let ω := longitudinalRotation x 1
  let l := finiteGrowth B ω N
  let l₂ := finiteGrowth B ω (N+N)
  let e := 200/(Real.exp ((N : ℝ)*l/2)*(N : ℝ)) + 8*Real.log K*ε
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
  let E := badGrowth B ω N κ ∪ badGrowth B ω (N+N) κ
  have hE : MeasurableSet E := (proxy_badGrowth_measurable hB ω hdet N κ).union
    (proxy_badGrowth_measurable hB ω hdet (N+N) κ)
  have hε : (μ₀).real E ≤ 2*ε :=
    (measureReal_union_le _ _).trans (by linarith)
  have hphase (φ : 𝕋) (k : ℕ) : φ+(k*N) • ω = φ := by
    have hω : ω = (((PhasePeriod*x : ℝ)) : 𝕋) := by
      unfold ω longitudinalRotation
      norm_num [PhasePeriod]
    rw [hω,nearRational_phase_orbit x hq hd k φ,hx,sub_self,mul_zero,AddCircle.coe_zero,add_zero]
  have hlong := finiteGrowth_long_scale_step B ω hB hK hdet hAn hκ hN hm₀ (s := s+1) (t := 1)
    (Or.inl rfl) (by rw [hmM]; simp [M]) hp hf hm hE hε
    (fun φ hφ k _ => by rw [hphase]; exact le_of_lt (lt_of_not_ge (fun h => hφ (Or.inl h))))
    (fun φ hφ k _ => by rw [hphase]; exact le_of_lt (lt_of_not_ge (fun h => hφ (Or.inr h))))
  rw [hmM,hmR] at hlong
  simpa only [show 4*Real.log K*(2*ε) = 8*Real.log K*ε by ring,e,l,l₂,ω] using hlong

theorem finiteGrowth_terminal_bridge_detOne {K κ c d : ℝ} (hK : 2 ≤ K)
    (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hd : 0 < d) (hd₁ : d ≤ 1/32) (hck : 8*d ≤ c*κ)
    (G M : ℕ) (hG : 0 < G) :
    ∃ W > 0, ∀ᶠ q₀ : ℕ in atTop,
      ∀ (B : JacobiCocycle) (x : ℝ), Continuous B →
      (∀ θ, ‖(B θ).det‖ = 1) → (∀ θ, ‖B θ‖ ≤ K) →
      ∀ {a : ℤ} {q N : ℕ}, q₀ ≤ q → (q : ℝ) ≤ Real.exp (q₀ : ℝ) →
      q₀ ≤ N → (N : ℝ) ≤ (M : ℝ)*(q₀ : ℝ) → x = (a : ℝ)/(q : ℝ) →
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
  intro B x hB hdet hnorm a q N hq hqexp hN hNM hx
  dsimp only
  intro hpos hflat hcenter hbad₀ hbad
  let ω := longitudinalRotation x 1
  let L := finiteGrowth B ω
  let e := W'*f q₀
  have he : e ≤ κ := hsmall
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
  have hterm := finiteGrowth_rational_terminal_detOne B x hB hdet hK hnorm hqpos hqT hTpos hx hκ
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

theorem positive_finiteGrowth_approximation_of_matrix_proxy {K κ c d : ℝ} (hK : 2 ≤ K)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hd : 0 < d) (hd₁ : d ≤ 1/32) (hck : 8*d ≤ c*κ)
    (D G M : ℕ) (hG : 0 < G) (hGM : G ≤ M) :
    ∃ W > 0, ∀ᶠ q₀ : ℕ in atTop,
      ∀ (B : JacobiCocycle) (x : ℝ), Continuous B →
      (∀ θ, ‖(B θ).det‖ = 1) → (∀ θ, ‖B θ‖ ≤ K) →
      let ω := longitudinalRotation x 1
      let L := finiteGrowth B ω
      (∀ n > 0, ∃ P : JacobiCocycle, Continuous P ∧
        (∀ i j, PhasePolynomial (D*n) (fun θ => P θ i j)) ∧ (∀ θ, (P θ).det ≠ 0) ∧
        ∀ θ, |pointGrowth B ω n θ-determinantNormalizedLog (P θ) n| ≤ κ/4) →
      (∀ i > 0, q₀ ≤ scaleCFDenominator x i →
        ∀ n ≥ G*scaleCFDenominator x i, (μ₀).real (badGrowth B ω n (κ/4)) ≤
          Real.exp (-c*κ*(scaleCFDenominator x i : ℝ))) →
      ∀ {i N : ℕ}, 0 < i → scaleCFDenominator x i = q₀ → G*q₀ ≤ N → N ≤ M*q₀ →
      100*κ ≤ L N → (9/10 : ℝ)*L N ≤ L (N+N) → 121*κ ≤ avalancheScaleCenter L N →
      |cocycleLyapunov B ω-avalancheScaleCenter L N| ≤ W*Real.exp (-d*(q₀ : ℝ)/2) := by
  obtain ⟨W₁,hW₁,hmod⟩ := finiteGrowth_moderateGap_bridge hK hκ hc hc₁ hd (by linarith) hck G M hG
  obtain ⟨W₂,hW₂,hbig⟩ := finiteGrowth_largeGap_bridge_of_matrix_proxy hK hκ hκ₁ hc hc₁ hd hd₁ hck D G M hG
  obtain ⟨W₃,hW₃,hterm⟩ := finiteGrowth_terminal_bridge_detOne hK hκ hc hc₁ hd hd₁ hck G M hG
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp hmod
  obtain ⟨m₂,hm₂⟩ := eventually_atTop.mp hbig
  obtain ⟨m₃,hm₃⟩ := eventually_atTop.mp hterm
  obtain ⟨m₄,hm₄⟩ := eventually_atTop.mp (scale_linear_le_exp_eventually (M : ℝ) 1 zero_lt_one)
  let W := W₁+W₂+W₃
  let r := Real.exp (-d/2)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hW : 0 < W := by dsimp [W]; linarith
  let ε (q : ℕ) := Real.exp (-d*(q : ℝ)/2)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h : Tendsto (fun q : ℕ => d*(q : ℝ)/2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < d/2)).congr (fun _ => by ring)
    simpa only [ε,Function.comp_def,neg_div,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  let C := 3*W/(1-r)
  have hC : 0 < C := by dsimp [C]; positivity
  have he : ∀ᶠ q in atTop, C*ε q ≤ κ := by
    have hh := hε.const_mul C
    rw [mul_zero] at hh
    exact (hh.eventually (gt_mem_nhds hκ)).mono (fun _ h => h.le)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop m₁,eventually_ge_atTop m₂,eventually_ge_atTop m₃,
    eventually_ge_atTop m₄] with q₀ he h₁ h₂ h₃ h₄
  intro B x hB hdet hnorm
  dsimp only
  intro hproxy hdev i₀ N₀ hi₀ hq₀ hN₀ hN₀' hp₀ hf₀ hc₀
  let ω := longitudinalRotation x 1
  let L := finiteGrowth B ω
  let Valid (q N : ℕ) := ∃ i > 0, scaleCFDenominator x i = q ∧ G*q ≤ N ∧ N ≤ M*q
  let δ := W*ε q₀
  have hδ : 0 ≤ δ := by dsimp [δ,ε]; positivity
  have hbudget : 3*δ/(1-r) ≤ κ := by
    convert he using 1
    dsimp [δ,C]; ring
  have hL := finiteGrowth_detOne_tendsto B ω hB hdet
  have hrate (q : ℕ) (hq : q₀ ≤ q) : W*ε q = δ*r^(q-q₀) := by
    dsimp [ε,δ,r]
    rw [mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
    rw [Nat.cast_sub hq]
    congr 2
    ring
  have hstep (q N : ℕ) (hq : q₀ ≤ q) (hval : Valid q N)
      (hp : 100*κ ≤ L N) (hf : (9/10 : ℝ)*L N ≤ L (N+N))
      (hcenter : 120*κ ≤ avalancheScaleCenter L N) :
      |cocycleLyapunov B ω-avalancheScaleCenter L N| ≤ δ*r^(q-q₀) ∨
      ∃ p > q, ∃ T > N, Valid p T ∧ AvalancheScaleBridge L N T (δ*r^(q-q₀)) := by
    obtain ⟨i,hi,hiQ,hN,hN'⟩ := hval
    have hqN : q ≤ N := (Nat.le_mul_of_pos_left _ hG).trans hN
    have hNexp : (N : ℝ) ≤ Real.exp (q : ℝ) := (by exact_mod_cast hN' : (N : ℝ) ≤ (M : ℝ)*(q : ℝ)).trans
      (by simpa only [one_mul] using hm₄ q (h₄.trans hq))
    have hiExp : (scaleCFDenominator x i : ℝ) ≤ Real.exp (q : ℝ) := by
      rw [hiQ]; exact (Nat.cast_le.mpr hqN).trans hNexp
    have hbad₀ : ∀ n ≥ N, (μ₀).real (badGrowth B ω n (κ/4)) ≤ Real.exp (-c*κ*(q : ℝ)) := by
      intro n hn'
      rw [← hiQ] at hq hN ⊢
      exact hdev i hi hq n (hN.trans hn')
    have hN'R : (N : ℝ) ≤ (M : ℝ)*(q : ℝ) := by exact_mod_cast hN'
    rw [← hrate q hq]
    rcases scaleCF_select_after x hiExp with ⟨j,hij,hj,hprev,hnt⟩ | ⟨j,hij,hj,hjterm⟩
    · right
      let p := scaleCFDenominator x j
      have hpQ : q < p := Nat.cast_lt.mp (show (q : ℝ) < p by rw [← hiQ]; exact hiExp.trans_lt hj)
      have hNlt : N < G*p := by
        have hh : (N : ℝ) < (p : ℝ) := hNexp.trans_lt hj
        exact (Nat.cast_lt.mp hh).trans_le (Nat.le_mul_of_pos_left _ hG)
      refine ⟨p,hpQ,G*p,hNlt,⟨j,hi.trans hij,rfl,le_rfl,Nat.mul_le_mul_right _ hGM⟩,?_⟩
      by_cases hsmall : (p : ℝ) ≤ Real.exp (10*(q : ℝ))
      · have h := hm₁ q (h₁.trans hq) B ω hB hdet hnorm hqN hN'R hj hsmall hp hf
          (by linarith only [hcenter,hκ]) (fun n hn => (proxy_badGrowth_mono B ω n hκ).trans (hbad₀ n hn))
        exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (Real.exp_nonneg _)),
          h.2.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (Real.exp_nonneg _))⟩
      · let j' := j-1
        have hij' : i ≤ j' := by dsimp [j']; omega
        let Q := scaleCFDenominator x j'
        have hQ : q ≤ Q := hiQ ▸ scaleCFDenominator_mono x hij'
        have happ : |x-(scaleCFNumerator x j' : ℝ)/(Q : ℝ)| ≤ 1/((Q : ℝ)*(p : ℝ)) := by
          have eq : j'+1=j := by dsimp [j']; omega
          simpa only [eq] using scaleCF_neighbor_error x j' hnt
        have hbad : ∀ n ≥ G*Q, (μ₀).real (badGrowth B ω n (κ/4)) ≤ Real.exp (-c*κ*(Q : ℝ)) :=
          hdev j' (hi.trans_le hij') (hq.trans hQ)
        have h := hm₂ q (h₂.trans hq) B x hB hdet hnorm hQ hprev hqN hN'R (lt_of_not_ge hsmall)
          happ hp hf hcenter hproxy hbad₀ hbad
        exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (Real.exp_nonneg _)),
          h.2.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (Real.exp_nonneg _))⟩
    · left
      let p := scaleCFDenominator x j
      have hpQ : q ≤ p := hiQ ▸ scaleCFDenominator_mono x hij
      have hbad : ∀ n ≥ G*p, (μ₀).real (badGrowth B ω n (κ/4)) ≤ Real.exp (-c*κ*(p : ℝ)) :=
        hdev j (hi.trans_le hij) (hq.trans hpQ)
      exact (hm₃ q (h₃.trans hq) B x hB hdet hnorm hpQ hj hqN hN'R
        (scaleCF_terminal_eq x j hjterm) hp hf hcenter
        (fun n hn => (proxy_badGrowth_mono B ω n hκ).trans (hbad₀ n hn))
        (fun n hn => (proxy_badGrowth_mono B ω n hκ).trans (hbad n hn))).trans
        (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (Real.exp_nonneg _))
  have h := avalanche_induction_chain hL hκ hδ hr.le hr₁ hbudget hp₀ hf₀ hc₀
    Valid ⟨i₀,hi₀,hq₀,hN₀,hN₀'⟩ hstep
  change |cocycleLyapunov B ω-avalancheScaleCenter L N₀| ≤ C*ε q₀
  convert h using 1
  dsimp [δ,C]
  ring

end ExtendedHarper
