import ExtendedHarper.AnalyticGrowthEndpointProxy
import ExtendedHarper.AvalancheGapBridge

/-! Large denominator gaps with polynomial approximations of finite products. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1300000

theorem finiteGrowth_exponential_nearRational_long_scale_of_matrix_proxy
    (B : JacobiCocycle) (x : ℝ) {D : ℕ}
    (hB : Continuous B) (hdet : ∀ θ, ‖(B θ).det‖ = 1)
    {K : ℝ} (hK : 2 ≤ K) (hAn : ∀ θ, ‖B θ‖ ≤ K)
    {a : ℤ} {q q' N m s t : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hd : q ∣ N) (hN : q ≤ N) (hm : 0 < m) (ht : t = 1 ∨ t = 2) (hlen : m+1 = 3^s*t)
    {κ c : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (_hc : 0 < c) (hc₁ : c ≤ 1)
    (hqκ : 42 ≤ κ*(q : ℝ))
    (happrox : |x-(a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*(q' : ℝ)))
    (hshort : (N : ℝ) ≤ Real.exp ((q : ℝ)/8))
    (hwindow : (m : ℝ)*(N : ℝ) ≤ Real.exp (-3*(q : ℝ)/2)*(q' : ℝ))
    (hlong : Real.exp (c*κ*(q : ℝ)) ≤ (m : ℝ)+1) :
    let ω := longitudinalRotation x 1
    let l := finiteGrowth B ω N
    let l₂ := finiteGrowth B ω (N+N)
    100*κ ≤ l → (9/10 : ℝ)*l ≤ l₂ →
    (∀ n ∈ ({N,N+N} : Set ℕ), ∃ P : JacobiCocycle, Continuous P ∧
      (∀ i j, PhasePolynomial (D*n) (fun θ => P θ i j)) ∧ (∀ θ, (P θ).det ≠ 0) ∧
      ∀ θ, |pointGrowth B ω n θ-determinantNormalizedLog (P θ) n| ≤ κ/4) →
    (μ₀).real (badGrowth B ω N (κ/4)) ≤ Real.exp (-c*κ*(q : ℝ)) →
    (μ₀).real (badGrowth B ω (N+N) (κ/4)) ≤ Real.exp (-c*κ*(q : ℝ)) →
    |finiteGrowth B ω ((m+1)*N)+l-2*l₂| ≤
      (200+4*Real.log K*(3+96*(D : ℝ)))*Real.exp (-c*κ*(q : ℝ)) := by
  dsimp only
  intro hpos hflat hproxy hb₁ hb₂
  let ω := longitudinalRotation x 1
  let l := finiteGrowth B ω N
  let v := c*κ*(q : ℝ)
  let u := (N : ℝ)*l/2
  let δ := PhasePeriod*(m : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)|
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hN₀ : 0 < N := hq.trans_le hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN₀
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq'p : 0 < (q' : ℝ) := Nat.cast_pos.mpr hq'
  have hv : v ≤ (q : ℝ) := by
    dsimp [v]
    exact mul_le_of_le_one_left hqp.le (by nlinarith [mul_le_mul_of_nonneg_right hc₁ hκ.le])
  have hu : 50*κ*(q : ℝ) ≤ u := by
    have h' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN : (q : ℝ) ≤ N) hκ.le
    change 100*κ ≤ l at hpos
    have h'' := mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (α := ℝ) N)
    dsimp [u]
    nlinarith only [h',h'']
  have hvu : v ≤ u := by
    have h' := mul_le_mul_of_nonneg_right hc₁ (show 0 ≤ κ*(q : ℝ) by positivity)
    dsimp [v]
    nlinarith only [h',hu,hqκ]
  have hmass : 2048 ≤ Real.exp u := by
    linarith only [Real.add_one_le_exp u,hu,hqκ]
  have hmain := finiteGrowth_nearRational_long_scale_of_matrix_proxy B x hB hdet hK hAn hq hd hN₀ hm ht hlen
    hκ hδ₀ (le_refl δ) hpos hflat hmass hproxy hb₁ hb₂
  have hstep₁ : 200/(Real.exp u*(N : ℝ)) ≤ 200*Real.exp (-v) := by
    have hu' : Real.exp v ≤ Real.exp u*(N : ℝ) :=
      (Real.exp_le_exp.mpr hvu).trans (le_mul_of_one_le_right (Real.exp_nonneg _) hN₁)
    exact (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hu').trans_eq
      (by rw [Real.exp_neg,div_eq_mul_inv])
  have hstep₂ : (48*D*N : ℕ)*(2*δ/PhasePeriod) ≤ 96*(D : ℝ)*Real.exp (-v) := by
    have hd' : δ/PhasePeriod = (m : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)| := by
      dsimp only [δ]
      field_simp [phasePeriod_pos.out.ne']
    have hwin : (m : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)| ≤ Real.exp (-3*(q : ℝ)/2) := calc
      _ ≤ (Real.exp (-3*(q : ℝ)/2)*(q' : ℝ))*(1/((q : ℝ)*(q' : ℝ))) :=
        mul_le_mul hwindow happrox (abs_nonneg _) (by positivity)
      _ = Real.exp (-3*(q : ℝ)/2)/(q : ℝ) := by field_simp
      _ ≤ Real.exp (-3*(q : ℝ)/2) := div_le_self (Real.exp_nonneg _) hq₁
    have hwin' := mul_le_mul hshort hwin (by positivity : 0 ≤ (m : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)|)
      (Real.exp_nonneg _)
    rw [← Real.exp_add] at hwin'
    have he : (q : ℝ)/8-3*(q : ℝ)/2 ≤ -v := by linarith only [hv,hqp]
    have hwin'' := hwin'.trans (Real.exp_le_exp.mpr (by linarith only [he] :
      (q : ℝ)/8 + (-3*(q : ℝ)/2) ≤ -v))
    have h := mul_le_mul_of_nonneg_left hwin'' (show 0 ≤ 96*(D : ℝ) by positivity)
    rw [show 2*δ/PhasePeriod = 2*(δ/PhasePeriod) by ring,hd']
    push_cast
    nlinarith only [h]
  have hL : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hstep₃ : 4*Real.log K/((m : ℝ)+1) ≤ 4*Real.log K*Real.exp (-v) :=
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hlong).trans_eq
      (by rw [Real.exp_neg,div_eq_mul_inv])
  have hsum := add_le_add hstep₁ (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (2*Real.exp (-v))) hstep₂) (show 0 ≤ 4*Real.log K by positivity))
  have he' : -v = -c*κ*(q : ℝ) := by dsimp [v]; ring
  refine hmain.trans ?_
  simpa only [he',u,l,ω] using
    ((add_le_add hsum hstep₃).trans_eq (by ring :
      (200*Real.exp (-v)+4*Real.log K*(2*Real.exp (-v)+96*(D : ℝ)*Real.exp (-v)))+
        4*Real.log K*Real.exp (-v) = (200+4*Real.log K*(3+96*(D : ℝ)))*Real.exp (-v)))

theorem finiteGrowth_hugeGap_bridge_of_matrix_proxy (B : JacobiCocycle) (x : ℝ) {D : ℕ}
    (hB : Continuous B) (hdet : ∀ θ, ‖(B θ).det‖ = 1)
    {K : ℝ} (hK : 2 ≤ K) (hAn : ∀ θ, ‖B θ‖ ≤ K)
    {a : ℤ} {q q' N : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (h8 : (8 : ℝ) ≤ q) (hd : q ∣ N) (hN : q ≤ N)
    {κ c : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hqκ : 42 ≤ κ*(q : ℝ))
    (happrox : |x-(a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*(q' : ℝ)))
    (hshort : (N : ℝ) ≤ Real.exp ((q : ℝ)/8))
    (hgap : Real.exp (4*(q : ℝ)) < (q' : ℝ)) :
    let ω := longitudinalRotation x 1
    let L := finiteGrowth B ω
    100*κ ≤ L N → (9/10 : ℝ)*L N ≤ L (N+N) →
    (∀ n ∈ ({N,N+N} : Set ℕ), ∃ P : JacobiCocycle, Continuous P ∧
      (∀ i j, PhasePolynomial (D*n) (fun θ => P θ i j)) ∧ (∀ θ, (P θ).det ≠ 0) ∧
      ∀ θ, |pointGrowth B ω n θ-determinantNormalizedLog (P θ) n| ≤ κ/4) →
    (μ₀).real (badGrowth B ω N (κ/4)) ≤ Real.exp (-c*κ*(q : ℝ)) →
    (μ₀).real (badGrowth B ω (N+N) (κ/4)) ≤ Real.exp (-c*κ*(q : ℝ)) →
    ∃ P : ℕ, N ≤ P ∧ (q' : ℝ) ≤ Real.exp (3*(q : ℝ))*(P : ℝ) ∧
      (P : ℝ) ≤ Real.exp (-2*(q : ℝ))*(q' : ℝ) ∧
      AvalancheScaleBridge L N P ((200+4*Real.log K*(3+96*(D : ℝ)))*Real.exp (-c*κ*(q : ℝ))) := by
  dsimp only
  intro hpos hflat hproxy hb₁ hb₂
  obtain ⟨b,hb,hbl,_,hdouble,hend,hend'⟩ := avalanche_huge_gap_middle_scale h8 (hq.trans_le hN) hshort hgap
  let P : ℕ := 3^b*N
  have hP' : N ≤ P := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨P,hP',hend,hend',avalanche_bridge_of_pair ?_⟩
  have hceil : Real.exp (c*κ*(q : ℝ)) ≤ Real.exp (q : ℝ) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) ((mul_le_mul_of_nonneg_right hc₁ hκ.le).trans
      (by simpa only [one_mul] using hκ₁)))
  have hPow : 1 < (3 : ℕ)^b := Nat.one_lt_pow hb.ne' (by decide)
  have hstep (t : ℕ) (ht : t = 1 ∨ t = 2) :
      |finiteGrowth B (longitudinalRotation x 1) ((3^b*t)*N) +
       finiteGrowth B (longitudinalRotation x 1) N -
       2*finiteGrowth B (longitudinalRotation x 1) (N+N)| ≤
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
    have h := finiteGrowth_exponential_nearRational_long_scale_of_matrix_proxy B x hB hdet hK hAn hq hq' hd hN hm ht hlen
      hκ hκ₁ hc hc₁ hqκ happrox hshort hwind hlow hpos hflat hproxy hb₁ hb₂
    rwa [hlen] at h
  refine ⟨by simpa [P] using hstep 1 (Or.inl rfl),?_⟩
  have he : (3^b*2)*N = P+P := by dsimp [P]; ring
  simpa only [he] using hstep 2 (Or.inr rfl)

theorem finiteGrowth_largeGap_bridge_of_matrix_proxy {K κ c d : ℝ} (hK : 2 ≤ K)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hd : 0 < d) (hd₁ : d ≤ 1/32) (hck : 8*d ≤ c*κ)
    (D G M : ℕ) (hG : 0 < G) :
    ∃ W > 0, ∀ᶠ q₀ : ℕ in atTop,
      ∀ (B : JacobiCocycle) (x : ℝ), Continuous B →
      (∀ θ, ‖(B θ).det‖ = 1) → (∀ θ, ‖B θ‖ ≤ K) →
      ∀ {a : ℤ} {q q' N : ℕ}, q₀ ≤ q → (q : ℝ) ≤ Real.exp (q₀ : ℝ) →
      q₀ ≤ N → (N : ℝ) ≤ (M : ℝ)*(q₀ : ℝ) →
      Real.exp (10*(q₀ : ℝ)) < (q' : ℝ) →
      |x-(a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*(q' : ℝ)) →
      let ω := longitudinalRotation x 1
      let L := finiteGrowth B ω
      100*κ ≤ L N → (9/10 : ℝ)*L N ≤ L (N+N) →
      120*κ ≤ avalancheScaleCenter L N →
      (∀ n > 0, ∃ P : JacobiCocycle, Continuous P ∧
        (∀ i j, PhasePolynomial (D*n) (fun θ => P θ i j)) ∧ (∀ θ, (P θ).det ≠ 0) ∧
        ∀ θ, |pointGrowth B ω n θ-determinantNormalizedLog (P θ) n| ≤ κ/4) →
      (∀ n ≥ N, (μ₀).real (badGrowth B ω n (κ/4)) ≤ Real.exp (-c*κ*(q₀ : ℝ))) →
      (∀ n ≥ G*q, (μ₀).real (badGrowth B ω n (κ/4)) ≤ Real.exp (-c*κ*(q : ℝ))) →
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
  intro B x hB hdet hnorm a q q' N hq hqexp hN hNM hgap happrox
  dsimp only
  intro hpos hflat hcenter hproxy hbad₀ hbad
  let ω := longitudinalRotation x 1
  let L := finiteGrowth B ω
  let e := W'*η q₀
  have hE : 0 ≤ e := by dsimp [e,η]; positivity
  have hE₁ : e ≤ κ/4 := hsmall
  have hqR : (q₀ : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hqnon : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  have hq₀pos : 0 < q₀ := by omega
  have hqpos : 0 < q := hq₀pos.trans_le hq
  have hq'pos : 0 < q' := Nat.cast_pos.mp ((Real.exp_pos _).trans hgap)
  obtain ⟨T,hqT,hGT,h2T,hTupper,hTsmall,hTlow⟩ := hfirst hq hqexp hN hNM
  have hNpos : 0 < N := hq₀pos.trans_le hN
  have hdev_mono (n : ℕ) : (μ₀).real (badGrowth B ω n κ) ≤ (μ₀).real (badGrowth B ω n (κ/4)) := by
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro φ hφ
    change κ/4 ≤ |pointGrowth B ω n φ-finiteGrowth B ω n|
    change κ ≤ |pointGrowth B ω n φ-finiteGrowth B ω n| at hφ
    linarith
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
      (by change 120*κ ≤ avalancheScaleCenter L N at hcenter; linarith) (fun n hn => (hdev_mono n).trans (hbad₀ n hn))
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
    · obtain ⟨P,hTP,hPlo,hPhi,hBP⟩ := finiteGrowth_hugeGap_bridge_of_matrix_proxy B x hB hdet hK hnorm
        hqpos hq'pos h8R hqT hqT' hκ hκ₁ hc hc₁ h42q happrox hTsmall (lt_of_not_ge hh)
        hguardT.1 hguardT.2
        (fun n hn => hproxy n (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hn; rcases hn with rfl | rfl <;> omega))
        (hbad T hGT) (hbad (T+T) (by omega))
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
    hguardP.1 hguardP.2 hPc (fun n hn' => (hdev_mono n).trans (hbad n (hGT.trans (hTP.trans hn'))))
  simpa only [show e+3*(4*e)=13*e by ring,e,η,mul_assoc] using hBP.trans hUbridge

#print axioms finiteGrowth_largeGap_bridge_of_matrix_proxy
end ExtendedHarper
