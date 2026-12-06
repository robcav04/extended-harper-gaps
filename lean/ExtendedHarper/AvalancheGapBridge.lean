import ExtendedHarper.AvalancheGapArithmetic
import ExtendedHarper.NearRationalGrowth
import ExtendedHarper.AvalancheScaleInduction

/-! The intermediate near-rational bridge and its two endpoints
in the huge denominator gap case. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter
open Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1150000

theorem avalanche_bridge_of_pair {L : ℕ → ℝ} {N T : ℕ} {e : ℝ}
    (h : |L T+L N-2*L (N+N)| ≤ e ∧ |L (T+T)+L N-2*L (N+N)| ≤ e) :
    AvalancheScaleBridge L N T e := by
  unfold AvalancheScaleBridge avalancheScaleCenter
  constructor
  · convert h.1 using 2 <;> ring
  · convert h.2 using 2 <;> ring

theorem finiteGrowth_hugeGap_bridge (A : JacobiCocycle) (x : ℝ) {D : ℕ}
    (hP : ∀ i j, PhasePolynomial D (fun θ => A θ i j))
    (hA : Continuous A) (hn : ∀ θ, (A θ).det ≠ 0)
    {K : ℝ} (hK : 2 ≤ K) (hAn : ∀ θ, ‖avalancheNormalize (A θ)‖ ≤ K)
    {a : ℤ} {q q' N : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (h8 : (8 : ℝ) ≤ q) (hd : q ∣ N) (hN : q ≤ N)
    {κ c : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hqκ : 42 ≤ κ*(q : ℝ))
    (happrox : |x-(a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*(q' : ℝ)))
    (hshort : (N : ℝ) ≤ Real.exp ((q : ℝ)/8))
    (hgap : Real.exp (4*(q : ℝ)) < (q' : ℝ)) :
    let B := avalancheNormalize ∘ A
    let ω := longitudinalRotation x 1
    let L := finiteGrowth B ω
    100*κ ≤ L N → (9/10 : ℝ)*L N ≤ L (N+N) →
    (μ₀).real (badGrowth B ω N κ) ≤ Real.exp (-c*κ*(q : ℝ)) →
    (μ₀).real (badGrowth B ω (N+N) κ) ≤ Real.exp (-c*κ*(q : ℝ)) →
    ∃ P : ℕ, N ≤ P ∧ (q' : ℝ) ≤ Real.exp (3*(q : ℝ))*(P : ℝ) ∧
      (P : ℝ) ≤ Real.exp (-2*(q : ℝ))*(q' : ℝ) ∧
      AvalancheScaleBridge L N P ((200+4*Real.log K*(3+96*(D : ℝ)))*Real.exp (-c*κ*(q : ℝ))) := by
  dsimp only
  intro hpos hflat hb₁ hb₂
  obtain ⟨b,hb,hbl,_,hdouble,hend,hend'⟩ := avalanche_huge_gap_middle_scale h8 (hq.trans_le hN) hshort hgap
  let P : ℕ := 3^b*N
  have hP' : N ≤ P := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨P,hP',hend,hend',avalanche_bridge_of_pair ?_⟩
  have hceil : Real.exp (c*κ*(q : ℝ)) ≤ Real.exp (q : ℝ) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) ((mul_le_mul_of_nonneg_right hc₁ hκ.le).trans
      (by simpa only [one_mul] using hκ₁)))
  have hPow : 1 < (3 : ℕ)^b := Nat.one_lt_pow hb.ne' (by decide)
  have hstep (t : ℕ) (ht : t = 1 ∨ t = 2) :
      |finiteGrowth (avalancheNormalize ∘ A) (longitudinalRotation x 1) ((3^b*t)*N) +
       finiteGrowth (avalancheNormalize ∘ A) (longitudinalRotation x 1) N -
       2*finiteGrowth (avalancheNormalize ∘ A) (longitudinalRotation x 1) (N+N)| ≤
        (200+4*Real.log K*(3+96*(D : ℝ)))*Real.exp (-c*κ*(q : ℝ)) := by
    let m := 3^b*t-1
    have ht₁ : 1 ≤ t := by rcases ht with rfl | rfl <;> decide
    have hm' : 3^b ≤ 3^b*t := Nat.le_mul_of_pos_right _ (by omega)
    have hm : 0 < m := by dsimp [m]; omega
    have hlen : m+1 = 3^b*t := by dsimp [m]; omega
    have hmR : (m : ℝ)+1 = (3 : ℝ)^b*(t : ℝ) := by exact_mod_cast hlen
    have hlow : Real.exp (c*κ*(q : ℝ)) ≤ (m : ℝ)+1 := by
      rw [hmR]
      exact ((hceil.trans hbl).trans (le_mul_of_one_le_right (by positivity) (show (1 : ℝ) ≤ t by exact_mod_cast ht₁)))
    have hwind : (m : ℝ)*(N : ℝ) ≤ Real.exp (-3*(q : ℝ)/2)*(q' : ℝ) := by
      apply le_trans _ hdouble
      change (m : ℝ)*(N : ℝ) ≤ 2*(P : ℝ)
      have hmt : (m : ℝ) ≤ (3 : ℝ)^b*2 := by
        have ht₂ : (t : ℝ) ≤ 2 := by rcases ht with rfl | rfl <;> norm_num
        have hh := mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ (3 : ℝ)^b by positivity)
        linarith only [hh,hmR]
      have hh := mul_le_mul_of_nonneg_right hmt (Nat.cast_nonneg (α := ℝ) N)
      push_cast [P]
      linarith only [hh]
    have h := finiteGrowth_exponential_nearRational_long_scale A x hP hA hn hK hAn hq hq' hd hN hm ht hlen
      hκ hκ₁ hc hc₁ hqκ happrox hshort hwind hlow hpos hflat hb₁ hb₂
    rwa [hlen] at h
  refine ⟨by simpa [P] using hstep 1 (Or.inl rfl),?_⟩
  have he : (3^b*2)*N = P+P := by dsimp [P]; ring
  simpa only [he] using hstep 2 (Or.inr rfl)

#print axioms finiteGrowth_hugeGap_bridge

/-- Case I: a single fixed-approximant window reaches the next denominator
when its size is at most exponential in the previous denominator. -/
theorem finiteGrowth_moderateGap_bridge {K κ c d : ℝ} (hK : 2 ≤ K)
    (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1) (hd : 0 < d) (hd₁ : d ≤ 1) (hck : 8*d ≤ c*κ)
    (G M : ℕ) (hG : 0 < G) :
    ∃ W > 0, ∀ᶠ q : ℕ in atTop,
      ∀ (A : JacobiCocycle) (ω : 𝕋), Continuous A →
      (∀ φ, ‖(A φ).det‖ = 1) → (∀ φ, ‖A φ‖ ≤ K) →
      ∀ {q' N : ℕ}, q ≤ N → (N : ℝ) ≤ (M : ℝ)*(q : ℝ) →
      Real.exp (q : ℝ) < (q' : ℝ) → (q' : ℝ) ≤ Real.exp (10*(q : ℝ)) →
      100*κ ≤ finiteGrowth A ω N →
      (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N) →
      110*κ ≤ avalancheScaleCenter (finiteGrowth A ω) N →
      (∀ n ≥ N, (μ₀).real (badGrowth A ω n κ) ≤ Real.exp (-c*κ*(q : ℝ))) →
      AvalancheScaleBridge (finiteGrowth A ω) N (G*q') (W*Real.exp (-d*(q : ℝ)/2)) := by
  obtain ⟨W,hW,hw⟩ := finiteGrowth_exponential_short_window hK hκ hc hc₁ hd hck (B := 12)
  let L := Real.log (8*K)+5*Real.log K
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
  refine ⟨W+2*L,by linarith,?_⟩
  filter_upwards [hw,avalanche_moderate_gap_scale G M hG] with q hqWin hqAr
  intro A ω hA hdet hAn q' N hqN hN hgap hgap' hp hf hh hbad
  obtain ⟨hT,hT',hsize⟩ := hqAr hqN hN hgap hgap'
  have hg := avalanche_bridge_of_pair (hqWin A ω hA hdet hAn hqN hT hT' hp hf hh hbad)
  have he : Real.exp (-(q : ℝ)/2) ≤ Real.exp (-d*(q : ℝ)/2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hd₁ (Nat.cast_nonneg (α := ℝ) q)
    linarith only [h]
  have hR : 2*L*(N : ℝ)/((G*q' : ℕ) : ℝ) ≤ 2*L*Real.exp (-d*(q : ℝ)/2) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hsize.trans he) (by positivity)
  have hF : W*Real.exp (-d*(q : ℝ)/2)+2*L*(N : ℝ)/((G*q' : ℕ) : ℝ) ≤
      (W+2*L)*Real.exp (-d*(q : ℝ)/2) :=
    (add_le_add le_rfl hR).trans_eq (by ring)
  exact ⟨hg.1.trans hF,hg.2.trans hF⟩

#print axioms finiteGrowth_moderateGap_bridge

/-- Case II: align to the predecessor denominator, cross the long window
when necessary, then use the new short window at the predecessor. -/
theorem finiteGrowth_largeGap_bridge {K κ c d : ℝ} (hK : 2 ≤ K)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hd : 0 < d) (hd₁ : d ≤ 1/32) (hck : 8*d ≤ c*κ)
    (D G M : ℕ) (hG : 0 < G) :
    ∃ W > 0, ∀ᶠ q₀ : ℕ in atTop,
      ∀ (A : JacobiCocycle) (x : ℝ),
      (∀ i j, PhasePolynomial D (fun θ => A θ i j)) → Continuous A →
      (∀ θ, (A θ).det ≠ 0) → (∀ θ, ‖avalancheNormalize (A θ)‖ ≤ K) →
      ∀ {a : ℤ} {q q' N : ℕ}, q₀ ≤ q → (q : ℝ) ≤ Real.exp (q₀ : ℝ) →
      q₀ ≤ N → (N : ℝ) ≤ (M : ℝ)*(q₀ : ℝ) →
      Real.exp (10*(q₀ : ℝ)) < (q' : ℝ) →
      |x-(a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*(q' : ℝ)) →
      let B := avalancheNormalize ∘ A
      let ω := longitudinalRotation x 1
      let L := finiteGrowth B ω
      100*κ ≤ L N → (9/10 : ℝ)*L N ≤ L (N+N) →
      120*κ ≤ avalancheScaleCenter L N →
      (∀ n ≥ N, (μ₀).real (badGrowth B ω n κ) ≤ Real.exp (-c*κ*(q₀ : ℝ))) →
      (∀ n ≥ G*q, (μ₀).real (badGrowth B ω n κ) ≤ Real.exp (-c*κ*(q : ℝ))) →
      AvalancheScaleBridge L N (G*q') (W*Real.exp (-d*(q₀ : ℝ)/2)) := by
  obtain ⟨W,hW,hw⟩ := finiteGrowth_exponential_short_window hK hκ hc hc₁ hd hck (B := 12)
  let R := Real.log (8*K)+5*Real.log K
  let C := 200+4*Real.log K*(3+96*(D : ℝ))
  have hlog := Real.log_nonneg (show 1 ≤ K by linarith)
  have hlog' := Real.log_nonneg (show 1 ≤ 8*K by linarith)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let W' := W+2*R+C
  have hW' : 0 < W' := by dsimp [W']; linarith
  let η (q : ℕ) := Real.exp (-d*(q : ℝ)/2)
  have hη : Tendsto η atTop (𝓝 0) := by
    have hu : Tendsto (fun q : ℕ => d*(q : ℝ)/2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < d/2)).congr (fun q => by ring)
    simpa only [η,Function.comp_def,neg_div,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hu
  have hsmall : ∀ᶠ q in atTop, W'*η q ≤ κ/4 := by
    have ht := hη.const_mul W'
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds (by positivity))).mono (fun _ h => h.le)
  obtain ⟨k,hk⟩ := eventually_atTop.mp hw
  have hG' := (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop)).eventually_ge_atTop (G : ℝ)
  have h42' : ∀ᶠ q : ℕ in atTop, (42 : ℝ) ≤ κ*(q : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hκ).eventually_ge_atTop 42
  refine ⟨13*W',by positivity,?_⟩
  filter_upwards [avalanche_huge_gap_first_scale G M hG hd hd₁,hsmall,eventually_ge_atTop k,
    hG',h42',eventually_ge_atTop (8 : ℕ)] with q₀ hfirst hsmall hq₀ hGexp h42 h8
  intro A x hP hA hn hnorm a q q' N hq hqexp hN hNM hgap happrox
  dsimp only
  intro hpos hflat hcenter hbad₀ hbad
  let B := avalancheNormalize ∘ A
  let ω := longitudinalRotation x 1
  let L := finiteGrowth B ω
  let e := W'*η q₀
  have hE : 0 ≤ e := by dsimp [e,η]; positivity
  have hE₁ : e ≤ κ/4 := hsmall
  have hB := continuous_avalancheNormalize_comp hA hn
  have hdet (φ : 𝕋) : ‖(B φ).det‖ = 1 := avalancheNormalize_det_norm _ (hn φ)
  have hqR : (q₀ : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hqnon : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  have hq₀pos : 0 < q₀ := by omega
  have hqpos : 0 < q := hq₀pos.trans_le hq
  have hq'pos : 0 < q' := Nat.cast_pos.mp ((Real.exp_pos _).trans hgap)
  obtain ⟨T,hqT,hGT,h2T,hTupper,hTsmall,hTlow⟩ := hfirst hq hqexp hN hNM
  have hNpos : 0 < N := hq₀pos.trans_le hN
  have hBR (q₁ P U : ℕ) (hq₁ : q₀ ≤ q₁) (hPN : q₁ ≤ P)
      (hU : 2*P ≤ U) (hUu : (U : ℝ) ≤ Real.exp (12*(q₁ : ℝ))*(P : ℝ))
      (hUl : (P : ℝ)/(U : ℝ) ≤ η q₀)
      (hPp : 100*κ ≤ L P) (hPf : (9/10 : ℝ)*L P ≤ L (P+P))
      (hPc : 110*κ ≤ avalancheScaleCenter L P)
      (hb : ∀ n ≥ P, (μ₀).real (badGrowth B ω n κ) ≤ Real.exp (-c*κ*(q₁ : ℝ))) :
      AvalancheScaleBridge L P U e := by
    have hh := avalanche_bridge_of_pair (hk q₁ (hq₀.trans hq₁) B ω hB hdet hnorm hPN hU hUu hPp hPf hPc hb)
    have he : η q₁ ≤ η q₀ := by
      apply Real.exp_le_exp.mpr
      have hq₁' : (q₀ : ℝ) ≤ q₁ := Nat.cast_le.mpr hq₁
      nlinarith only [mul_le_mul_of_nonneg_left hq₁' hd.le]
    have hsum := add_le_add (mul_le_mul_of_nonneg_left he hW.le)
      (mul_le_mul_of_nonneg_left hUl (show 0 ≤ 2*R by positivity))
    have h₁ : W*η q₁+2*R*(P : ℝ)/(U : ℝ) ≤ e := by
      rw [mul_div_assoc]
      exact hsum.trans (by dsimp [e,W']; nlinarith only [mul_nonneg hC (Real.exp_nonneg (-d*(q₀ : ℝ)/2))])
    exact ⟨hh.1.trans h₁,hh.2.trans h₁⟩
  have he₀ : Real.exp (-d*(q₀ : ℝ)) ≤ η q₀ :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hd.le hqnon])
  have hT₁ : (T : ℝ) ≤ Real.exp (12*(q₀ : ℝ))*(N : ℝ) := hTupper.trans
    ((Real.exp_le_exp.mpr (by linarith only [hqnon])).trans (le_mul_of_one_le_right (Real.exp_nonneg _)
      (by exact_mod_cast hNpos)))
  have hBT : AvalancheScaleBridge L N T e :=
    hBR q₀ N T le_rfl hN h2T hT₁ (hTlow.trans he₀) hpos hflat
      (by change 120*κ ≤ avalancheScaleCenter L N at hcenter; linarith) hbad₀
  have hcenterT : 100*κ+e ≤ avalancheScaleCenter L N := by
    change 120*κ ≤ avalancheScaleCenter L N at hcenter
    linarith
  have hguardT := hBT.guard (by linarith) hcenterT
  have hqT' : q ≤ T := (Nat.le_mul_of_pos_left q hG).trans hGT
  have h8R : (8 : ℝ) ≤ q := (show (8 : ℝ) ≤ q₀ by exact_mod_cast h8).trans hqR
  have h42q : (42 : ℝ) ≤ κ*(q : ℝ) := h42.trans (mul_le_mul_of_nonneg_left hqR hκ.le)
  have hchoice :
      ∃ P : ℕ, T ≤ P ∧ AvalancheScaleBridge L N P (4*e) ∧
        (((P : ℝ) ≤ Real.exp (2*(q₀ : ℝ)) ∧ (q' : ℝ) ≤ Real.exp (4*(q : ℝ))) ∨
         ((P : ℝ) ≤ Real.exp (-2*(q : ℝ))*(q' : ℝ) ∧
           (q' : ℝ) ≤ Real.exp (3*(q : ℝ))*(P : ℝ))) := by
    by_cases hh : (q' : ℝ) ≤ Real.exp (4*(q : ℝ))
    · exact ⟨T,le_rfl,⟨hBT.1.trans (by linarith),hBT.2.trans (by linarith)⟩,Or.inl ⟨hTupper,hh⟩⟩
    · obtain ⟨P,hTP,hPlo,hPhi,hBP⟩ := finiteGrowth_hugeGap_bridge A x hP hA hn hK hnorm
        hqpos hq'pos h8R hqT hqT' hκ hκ₁ hc hc₁ h42q happrox hTsmall (lt_of_not_ge hh)
        hguardT.1 hguardT.2 (hbad T hGT) (hbad (T+T) (by omega))
      have hlong : C*Real.exp (-c*κ*(q : ℝ)) ≤ e := by
        have hC' : C ≤ W' := by dsimp [W']; linarith
        apply mul_le_mul hC' _ (Real.exp_nonneg _) hW'.le
        apply Real.exp_le_exp.mpr
        have h₁ := mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg (α := ℝ) q)
        have h₂ := mul_le_mul_of_nonneg_left hqR hd.le
        nlinarith only [h₁,h₂,mul_nonneg hd.le hqnon]
      have hbP : AvalancheScaleBridge L T P e := ⟨hBP.1.trans hlong,hBP.2.trans hlong⟩
      refine ⟨P,hTP,?_,Or.inr ⟨hPhi,hPlo⟩⟩
      simpa only [show e+3*e=4*e by ring] using hBT.trans hbP
  obtain ⟨P,hTP,hBP,hcase⟩ := hchoice
  have hGexpq : (G : ℝ) ≤ Real.exp (q : ℝ) := hGexp.trans (Real.exp_le_exp.mpr hqR)
  obtain ⟨hU,hUu,hUl⟩ := avalanche_huge_gap_last_scale hG (by exact_mod_cast hq₀pos) hq hGexpq
    (hqpos.trans_le (hqT'.trans hTP)) hgap hcase
  have heLast : Real.exp (-(q₀ : ℝ)) ≤ η q₀ := by
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right hd₁ hqnon
    linarith only [h₁,hqnon]
  have hcontr := (abs_le.mp hBP.center_le).1
  have hcenter₀ : 120*κ ≤ avalancheScaleCenter L N := hcenter
  have hguardP := hBP.guard (κ := κ) (by linarith only [hE₁,hκ]) (by
    linarith only [hcenter₀,hE₁,hκ])
  have hPc : 110*κ ≤ avalancheScaleCenter L P := by
    linarith only [hcenter₀,hE₁,hcontr,hκ]
  have hUbridge := hBR q P (G*q') hq (hqT'.trans hTP) hU hUu (hUl.trans heLast)
    hguardP.1 hguardP.2 hPc (fun n hn' => hbad n (hGT.trans (hTP.trans hn')))
  simpa only [show e+3*(4*e)=13*e by ring,e,η,mul_assoc] using hBP.trans hUbridge

#print axioms finiteGrowth_largeGap_bridge
end ExtendedHarper
