import ExtendedHarper.AvalancheInductionChain
import ExtendedHarper.AvalancheTerminalBridge
import ExtendedHarper.ScaleContinuedFraction

/-! Assemble the two denominator transitions into the positive finite-scale
approximation to the Lyapunov exponent. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology GenContFract
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1500000

theorem positive_finiteGrowth_approximation {K κ c d : ℝ} (hK : 2 ≤ K)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hd : 0 < d) (hd₁ : d ≤ 1/32) (hck : 8*d ≤ c*κ)
    (D G M : ℕ) (hG : 0 < G) (hGM : G ≤ M) :
    ∃ W > 0, ∀ᶠ q₀ : ℕ in atTop,
      ∀ (A : JacobiCocycle) (x : ℝ),
      (∀ i j, PhasePolynomial D (fun θ => A θ i j)) → Continuous A →
      (∀ θ, (A θ).det ≠ 0) → (∀ θ, ‖avalancheNormalize (A θ)‖ ≤ K) →
      let B := avalancheNormalize ∘ A
      let ω := longitudinalRotation x 1
      let L := finiteGrowth B ω
      (∀ i > 0, q₀ ≤ scaleCFDenominator x i →
        ∀ n ≥ G*scaleCFDenominator x i, (μ₀).real (badGrowth B ω n κ) ≤
          Real.exp (-c*κ*(scaleCFDenominator x i : ℝ))) →
      ∀ {i N : ℕ}, 0 < i → scaleCFDenominator x i = q₀ → G*q₀ ≤ N → N ≤ M*q₀ →
      100*κ ≤ L N → (9/10 : ℝ)*L N ≤ L (N+N) → 121*κ ≤ avalancheScaleCenter L N →
      |cocycleLyapunov B ω-avalancheScaleCenter L N| ≤ W*Real.exp (-d*(q₀ : ℝ)/2) := by
  obtain ⟨W₁,hW₁,hmod⟩ := finiteGrowth_moderateGap_bridge hK hκ hc hc₁ hd (by linarith) hck G M hG
  obtain ⟨W₂,hW₂,hbig⟩ := finiteGrowth_largeGap_bridge hK hκ hκ₁ hc hc₁ hd hd₁ hck D G M hG
  obtain ⟨W₃,hW₃,hterm⟩ := finiteGrowth_terminal_bridge hK hκ hc hc₁ hd hd₁ hck D G M hG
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
  intro A x hP hA hn hnorm
  dsimp only
  intro hdev i₀ N₀ hi₀ hq₀ hN₀ hN₀' hp₀ hf₀ hc₀
  let B := avalancheNormalize ∘ A
  let ω := longitudinalRotation x 1
  let L := finiteGrowth B ω
  let Valid (q N : ℕ) := ∃ i > 0, scaleCFDenominator x i = q ∧ G*q ≤ N ∧ N ≤ M*q
  let δ := W*ε q₀
  have hδ : 0 ≤ δ := by dsimp [δ,ε]; positivity
  have hbudget : 3*δ/(1-r) ≤ κ := by
    convert he using 1
    dsimp [δ,C]; ring
  have hB := continuous_avalancheNormalize_comp hA hn
  have hdet (φ : 𝕋) : ‖(B φ).det‖ = 1 := avalancheNormalize_det_norm _ (hn φ)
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
    have hbad₀ : ∀ n ≥ N, (μ₀).real (badGrowth B ω n κ) ≤ Real.exp (-c*κ*(q : ℝ)) := by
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
          (by linarith only [hcenter,hκ]) hbad₀
        exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (Real.exp_nonneg _)),
          h.2.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (Real.exp_nonneg _))⟩
      · let j' := j-1
        have hij' : i ≤ j' := by dsimp [j']; omega
        let Q := scaleCFDenominator x j'
        have hQ : q ≤ Q := hiQ ▸ scaleCFDenominator_mono x hij'
        have happ : |x-(scaleCFNumerator x j' : ℝ)/(Q : ℝ)| ≤ 1/((Q : ℝ)*(p : ℝ)) := by
          have eq : j'+1=j := by dsimp [j']; omega
          simpa only [eq] using scaleCF_neighbor_error x j' hnt
        have hbad : ∀ n ≥ G*Q, (μ₀).real (badGrowth B ω n κ) ≤ Real.exp (-c*κ*(Q : ℝ)) :=
          hdev j' (hi.trans_le hij') (hq.trans hQ)
        have h := hm₂ q (h₂.trans hq) A x hP hA hn hnorm hQ hprev hqN hN'R (lt_of_not_ge hsmall)
          happ hp hf hcenter hbad₀ hbad
        exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (Real.exp_nonneg _)),
          h.2.trans (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (Real.exp_nonneg _))⟩
    · left
      let p := scaleCFDenominator x j
      have hpQ : q ≤ p := hiQ ▸ scaleCFDenominator_mono x hij
      have hbad : ∀ n ≥ G*p, (μ₀).real (badGrowth B ω n κ) ≤ Real.exp (-c*κ*(p : ℝ)) :=
        hdev j (hi.trans_le hij) (hq.trans hpQ)
      exact (hm₃ q (h₃.trans hq) A x hP hA hn hnorm hpQ hj hqN hN'R
        (scaleCF_terminal_eq x j hjterm) hp hf hcenter hbad₀ hbad).trans
        (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (Real.exp_nonneg _))
  have h := avalanche_induction_chain hL hκ hδ hr.le hr₁ hbudget hp₀ hf₀ hc₀
    Valid ⟨i₀,hi₀,hq₀,hN₀,hN₀'⟩ hstep
  change |cocycleLyapunov B ω-avalancheScaleCenter L N₀| ≤ C*ε q₀
  convert h using 1
  dsimp [δ,C]
  ring

#print axioms positive_finiteGrowth_approximation
end ExtendedHarper
