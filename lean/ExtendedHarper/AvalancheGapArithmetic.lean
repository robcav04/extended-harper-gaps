import ExtendedHarper.AvalancheWindowArithmetic

/-! Elementary scale choices for the intermediate steps of the large
continued-fraction gap case. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology
set_option maxHeartbeats 1000000

theorem avalanche_aligned_scale (q : ℕ) (hq : 0 < q) (x : ℝ) :
    ∃ N : ℕ, q ∣ N ∧ x ≤ (N : ℝ) ∧ (N : ℝ) < max 0 x+(q : ℝ) := by
  let r := ⌈x/(q : ℝ)⌉₊
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨q*r,dvd_mul_right ..,?_,?_⟩
  · have hr := (div_le_iff₀ hp).mp (Nat.le_ceil (x/(q : ℝ)))
    push_cast
    simpa only [r,mul_comm] using hr
  · have hr := Nat.ceil_lt_add_one (show 0 ≤ max 0 x/(q : ℝ) by positivity)
    have hrc : r ≤ ⌈max 0 x/(q : ℝ)⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right (le_max_right ..) hp.le)
    have h := mul_lt_mul_of_pos_right ((Nat.cast_le.mpr hrc).trans_lt hr) hp
    push_cast
    rwa [add_mul,div_mul_cancel₀ _ hp.ne',one_mul,mul_comm (r : ℝ)] at h

theorem exists_power_three_near (X : ℝ) (hX : 1 ≤ X) :
    ∃ b : ℕ, X/3 < (3 : ℝ)^b ∧ (3 : ℝ)^b ≤ X := by
  let k := ⌊X⌋₊
  let b := Nat.log 3 k
  have hk : 0 < k := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hX)
  have hlo := Nat.pow_log_le_self 3 hk.ne'
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 3) k
  refine ⟨b,?_,?_⟩
  · have he : X < (k : ℝ)+1 := Nat.lt_floor_add_one X
    have hle : k+1 ≤ 3^(b+1) := hhi
    have hle' : (k : ℝ)+1 ≤ (3 : ℝ)^(b+1) := by exact_mod_cast hle
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    simpa only [pow_succ] using he.trans_le hle'
  · exact (Nat.cast_le.mpr hlo : ((3^b : ℕ) : ℝ) ≤ k).trans (Nat.floor_le (by linarith)) |>
      (fun h => by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h)

/-- In the huge-gap case choose the middle scale (3^b N) near
(e^{-2q}q'). The same choice is admissible at its double. -/
theorem avalanche_huge_gap_middle_scale {q q' N : ℕ} (hq : (8 : ℝ) ≤ q)
    (hN : 0 < N) (hN' : (N : ℝ) ≤ Real.exp ((q : ℝ)/8))
    (hgap : Real.exp (4*(q : ℝ)) < (q' : ℝ)) :
    ∃ b : ℕ,
      let P := 3^b*N
      0 < b ∧ Real.exp (q : ℝ) ≤ (3 : ℝ)^b ∧
      Real.exp (-2*(q : ℝ))*(q' : ℝ)/3 < (P : ℝ) ∧
      2*(P : ℝ) ≤ Real.exp (-3*(q : ℝ)/2)*(q' : ℝ) ∧
      (q' : ℝ) ≤ Real.exp (3*(q : ℝ))*(P : ℝ) ∧
      (P : ℝ) ≤ Real.exp (-2*(q : ℝ))*(q' : ℝ) := by
  let z := Real.exp (-2*(q : ℝ))*(q' : ℝ)
  let X := z/(N : ℝ)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hz : Real.exp (2*(q : ℝ)) < z := calc
    _ = Real.exp (-2*(q : ℝ))*Real.exp (4*(q : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ < _ := by dsimp [z]; exact mul_lt_mul_of_pos_left hgap (Real.exp_pos _)
  have hd : 3*Real.exp (q : ℝ) < X := by
    have h₃ : (3 : ℝ) ≤ Real.exp ((q : ℝ)/2) := by
      linarith [Real.add_one_le_exp ((q : ℝ)/2)]
    apply (lt_div_iff₀ hn).mpr
    calc
      _ ≤ (Real.exp ((q : ℝ)/2)*Real.exp (q : ℝ))*Real.exp ((q : ℝ)/8) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h₃ (Real.exp_nonneg _)) hN' hn.le (by positivity)
      _ ≤ Real.exp (2*(q : ℝ)) := by
        rw [← Real.exp_add,← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      _ < _ := hz
  have hqexp : 1 < Real.exp (q : ℝ) := Real.one_lt_exp_iff.mpr (by linarith)
  have hX : 1 ≤ X := by linarith
  obtain ⟨b,hb₀,hb₁⟩ := exists_power_three_near X hX
  let P : ℕ := 3^b*N
  have hpow : Real.exp (q : ℝ) < (3 : ℝ)^b := by linarith only [hd,hb₀]
  have hb : 0 < b := by
    by_contra! h
    have he : b = 0 := by omega
    rw [he,pow_zero] at hpow
    linarith only [hpow,hqexp]
  have hPX : z/3 < (P : ℝ) := by
    have h := mul_lt_mul_of_pos_right hb₀ hn
    change z/(N : ℝ)/3*(N : ℝ) < _ at h
    have he : z/(N : ℝ)/3*(N : ℝ) = z/3 := by field_simp
    rw [he] at h
    simpa only [P,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h
  have hPu : (P : ℝ) ≤ z := by
    have h := (le_div_iff₀ hn).mp hb₁
    simpa only [P,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h
  have he₁ : 2*Real.exp (-2*(q : ℝ)) ≤ Real.exp (-3*(q : ℝ)/2) := by
    have hh : (2 : ℝ) ≤ Real.exp ((q : ℝ)/2) := by linarith [Real.add_one_le_exp ((q : ℝ)/2)]
    exact (mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (-2*(q : ℝ)))).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have he₂ : (q' : ℝ) ≤ Real.exp (3*(q : ℝ))*(P : ℝ) := calc
    _ = Real.exp (2*(q : ℝ))*z := by dsimp [z]; rw [← mul_assoc,← Real.exp_add,show 2*(q : ℝ)+ -2*(q : ℝ) = 0 by ring,Real.exp_zero,one_mul]
    _ ≤ Real.exp (2*(q : ℝ))*(3*(P : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hPX]) (Real.exp_nonneg _)
    _ ≤ _ := by
      have h₃ : (3 : ℝ) ≤ Real.exp (q : ℝ) := by linarith [Real.add_one_le_exp (q : ℝ)]
      rw [← mul_assoc,mul_comm (Real.exp (2*(q : ℝ))) 3]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₃
        (Real.exp_nonneg (2*(q : ℝ)))).trans_eq ?_) (Nat.cast_nonneg _)
      rw [← Real.exp_add]
      congr 1
      ring
  exact ⟨b,hb,hpow.le,hPX,(mul_le_mul_of_nonneg_left hPu (by norm_num)).trans
    ((mul_le_mul_of_nonneg_right he₁ (Nat.cast_nonneg _)).trans_eq' (by dsimp [z]; ring)),he₂,hPu⟩

#print axioms avalanche_huge_gap_middle_scale

theorem scale_linear_le_exp_eventually (A b : ℝ) (hb : 0 < b) :
    ∀ᶠ q : ℕ in atTop, A*(q : ℝ) ≤ Real.exp (b*(q : ℝ)) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop (1 : ℝ) b hb).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop A, eventually_gt_atTop (0 : ℕ)] with q hq hq₀
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq₀
  have hq' : A ≤ Real.exp (b*(q : ℝ))/(q : ℝ) := by
    simpa only [Function.comp_def,Real.rpow_one] using hq
  exact (le_div_iff₀ hp).mp hq'

theorem avalanche_moderate_gap_scale (G M : ℕ) (hG : 0 < G) :
    ∀ᶠ q : ℕ in atTop, ∀ {q' N : ℕ},
      q ≤ N → (N : ℝ) ≤ (M : ℝ)*(q : ℝ) →
      Real.exp (q : ℝ) < (q' : ℝ) → (q' : ℝ) ≤ Real.exp (10*(q : ℝ)) →
      2*N ≤ G*q' ∧
      ((G*q' : ℕ) : ℝ) ≤ Real.exp (12*(q : ℝ))*(N : ℝ) ∧
      (N : ℝ)/((G*q' : ℕ) : ℝ) ≤ Real.exp (-(q : ℝ)/2) := by
  have hM := scale_linear_le_exp_eventually (M : ℝ) (1/2) (by norm_num)
  have ht := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop)
  filter_upwards [hM,ht.eventually_ge_atTop (G : ℝ),eventually_ge_atTop (2 : ℕ)] with q hqM hqG hq
  intro q' N hN hNM hgap hgap'
  have hg₀ : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hN₀ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq'₀ : 0 < (q' : ℝ) := (Real.exp_pos _).trans hgap
  have hqG' : (G : ℝ) ≤ Real.exp (q : ℝ) := hqG
  have hhalf : (N : ℝ) ≤ Real.exp ((q : ℝ)/2) := hNM.trans (by simpa [div_eq_mul_inv,mul_comm] using hqM)
  have hE : (2 : ℝ) ≤ Real.exp ((q : ℝ)/2) := by linarith [Real.add_one_le_exp ((q : ℝ)/2)]
  have hle : 2*(N : ℝ) ≤ (G : ℝ)*(q' : ℝ) := calc
    _ ≤ Real.exp ((q : ℝ)/2)*Real.exp ((q : ℝ)/2) :=
      mul_le_mul hE hhalf (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (q : ℝ) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := hgap.le.trans (le_mul_of_one_le_left hq'₀.le hg₀)
  refine ⟨by exact_mod_cast hle,?_,?_⟩
  · push_cast
    refine (mul_le_mul hqG' hgap' hq'₀.le (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith)).trans (le_mul_of_one_le_right (Real.exp_nonneg _) hN₀)
  · push_cast
    rw [div_le_iff₀ (mul_pos (zero_lt_one.trans_le hg₀) hq'₀)]
    have ht := mul_le_mul_of_nonneg_left (hgap.le.trans (le_mul_of_one_le_left hq'₀.le hg₀))
      (Real.exp_nonneg (-(q : ℝ)/2))
    rw [← Real.exp_add,show -(q : ℝ)/2+(q : ℝ)=(q : ℝ)/2 by ring] at ht
    exact hhalf.trans ht

#print axioms avalanche_moderate_gap_scale

/-- The first intermediate scale is aligned with the predecessor
denominator of a huge jump. It is still inside the initial short window
and small enough for a possible long near-rational bridge. -/
theorem avalanche_huge_gap_first_scale (G M : ℕ) (hG : 0 < G) {d : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1/32) :
    ∀ᶠ q₀ : ℕ in atTop, ∀ {q N : ℕ}, q₀ ≤ q → (q : ℝ) ≤ Real.exp (q₀ : ℝ) →
      q₀ ≤ N → (N : ℝ) ≤ (M : ℝ)*(q₀ : ℝ) →
      ∃ T : ℕ, q ∣ T ∧ G*q ≤ T ∧ 2*N ≤ T ∧
        (T : ℝ) ≤ Real.exp (2*(q₀ : ℝ)) ∧ (T : ℝ) ≤ Real.exp ((q : ℝ)/8) ∧
        (N : ℝ)/(T : ℝ) ≤ Real.exp (-d*(q₀ : ℝ)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (scale_linear_le_exp_eventually (2*(G : ℝ)) (1/8) (by norm_num))
  have hm := scale_linear_le_exp_eventually (2*(M : ℝ)) (1/16) (by norm_num)
  have hG' := (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop)).eventually_ge_atTop (2*(G : ℝ))
  have hd' := (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd : Tendsto (fun q : ℕ => d*(q : ℝ)) atTop atTop)).eventually_ge_atTop 2
  filter_upwards [hm,hG',hd',eventually_ge_atTop k,eventually_gt_atTop (0 : ℕ)] with q₀ hM hGexp hD hk₀ hq₀
  intro q N hq hqexp hN hNM
  let x := max ((G : ℝ)*(q : ℝ)) (Real.exp (d*(q₀ : ℝ))*(N : ℝ))
  obtain ⟨T,hqT,hlo,hhi⟩ := avalanche_aligned_scale q (hq₀.trans_le hq) x
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (hq₀.trans_le hN)
  have hG₁ : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hqx : (q : ℝ) ≤ x :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hG₁).trans (le_max_left ..)
  have hx₀ : 0 ≤ x := (Nat.cast_nonneg (α := ℝ) q).trans hqx
  have hloG : ((G*q : ℕ) : ℝ) ≤ T := by
    push_cast
    exact (le_max_left ..).trans hlo
  have hloN : Real.exp (d*(q₀ : ℝ))*(N : ℝ) ≤ T := (le_max_right ..).trans hlo
  have h2N : (2 : ℝ)*(N : ℝ) ≤ T := (mul_le_mul_of_nonneg_right hD hNpos.le).trans hloN
  have hTpos : (0 : ℝ) < T := (mul_pos (by norm_num) hNpos).trans_le h2N
  have hup : (T : ℝ) ≤ 2*x := by rw [max_eq_right hx₀] at hhi; linarith only [hhi,hqx]
  have hA : 2*((G : ℝ)*(q : ℝ)) ≤ Real.exp (2*(q₀ : ℝ)) := calc
    _ = (2*G)*(q : ℝ) := by ring
    _ ≤ Real.exp (q₀ : ℝ)*Real.exp (q₀ : ℝ) :=
      mul_le_mul hGexp hqexp (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hA' : 2*((G : ℝ)*(q : ℝ)) ≤ Real.exp ((q : ℝ)/8) := by
    rw [← mul_assoc]
    simpa only [show (1/8 : ℝ)*(q : ℝ) = (q : ℝ)/8 by ring] using hk q (hk₀.trans hq)
  have hB : 2*(Real.exp (d*(q₀ : ℝ))*(N : ℝ)) ≤ Real.exp ((d+1/16)*(q₀ : ℝ)) := calc
    _ = Real.exp (d*(q₀ : ℝ))*(2*(N : ℝ)) := by ring
    _ ≤ Real.exp (d*(q₀ : ℝ))*Real.exp ((1/16 : ℝ)*(q₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hNM (by norm_num)).trans
        (by simpa only [mul_assoc] using hM)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hB' : (d+1/16)*(q₀ : ℝ) ≤ (q : ℝ)/8 := by
    have h := mul_le_mul_of_nonneg_right hd₁ (Nat.cast_nonneg (α := ℝ) q₀)
    have hq' : (q₀ : ℝ) ≤ q := Nat.cast_le.mpr hq
    linarith only [h,hq',Nat.cast_nonneg (α := ℝ) q₀]
  have hB'' : (d+1/16)*(q₀ : ℝ) ≤ 2*(q₀ : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hd₁ (Nat.cast_nonneg (α := ℝ) q₀),
      Nat.cast_nonneg (α := ℝ) q₀]
  have hmul : 2*x = max (2*((G : ℝ)*(q : ℝ))) (2*(Real.exp (d*(q₀ : ℝ))*(N : ℝ))) :=
    mul_max_of_nonneg _ _ (by norm_num)
  refine ⟨T,hqT,by exact_mod_cast hloG,by exact_mod_cast h2N,?_,?_,?_⟩
  · exact hup.trans (hmul ▸ max_le hA (hB.trans (Real.exp_le_exp.mpr hB'')))
  · exact hup.trans (hmul ▸ max_le hA' (hB.trans (Real.exp_le_exp.mpr hB')))
  · apply (div_le_iff₀ hTpos).mpr
    rw [neg_mul,Real.exp_neg,← div_eq_inv_mul]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])

#print axioms avalanche_huge_gap_first_scale

theorem avalanche_huge_gap_last_scale {G q₀ q q' P : ℕ} (hG : 0 < G)
    (hq₀ : (1 : ℝ) ≤ q₀) (hq : q₀ ≤ q) (hG₁ : (G : ℝ) ≤ Real.exp (q : ℝ))
    (hP : 0 < P) (hgap : Real.exp (10*(q₀ : ℝ)) < (q' : ℝ))
    (hcase : ((P : ℝ) ≤ Real.exp (2*(q₀ : ℝ)) ∧ (q' : ℝ) ≤ Real.exp (4*(q : ℝ))) ∨
      ((P : ℝ) ≤ Real.exp (-2*(q : ℝ))*(q' : ℝ) ∧
        (q' : ℝ) ≤ Real.exp (3*(q : ℝ))*(P : ℝ))) :
    2*P ≤ G*q' ∧ ((G*q' : ℕ) : ℝ) ≤ Real.exp (12*(q : ℝ))*(P : ℝ) ∧
      (P : ℝ)/((G*q' : ℕ) : ℝ) ≤ Real.exp (-(q₀ : ℝ)) := by
  have hqR : (q₀ : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hG₀ : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hP₀ : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hqp : 0 < (q' : ℝ) := (Real.exp_pos _).trans hgap
  have hQ : (q' : ℝ) ≤ ((G*q' : ℕ) : ℝ) := by
    push_cast
    exact le_mul_of_one_le_left hqp.le hG₀
  have hh : (P : ℝ) ≤ Real.exp (-(q₀ : ℝ))*(q' : ℝ) := by
    rcases hcase with h | h
    · refine h.1.trans ?_
      calc
        _ ≤ Real.exp (9*(q₀ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-(q₀ : ℝ))*Real.exp (10*(q₀ : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hgap.le (Real.exp_nonneg _)
    · exact h.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hq₀,hqR])) hqp.le)
  have htwo : 2*Real.exp (-(q₀ : ℝ)) ≤ 1 := by
    have h : (2 : ℝ) ≤ Real.exp (q₀ : ℝ) := by linarith [Real.add_one_le_exp (q₀ : ℝ)]
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact h
  have hT : 2*(P : ℝ) ≤ ((G*q' : ℕ) : ℝ) := calc
    _ ≤ 2*(Real.exp (-(q₀ : ℝ))*(q' : ℝ)) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = (2*Real.exp (-(q₀ : ℝ)))*(q' : ℝ) := by ring
    _ ≤ _ := (mul_le_of_le_one_left hqp.le htwo).trans hQ
  refine ⟨by exact_mod_cast hT,?_,?_⟩
  · have hbound : (q' : ℝ) ≤ Real.exp (4*(q : ℝ))*(P : ℝ) := by
      rcases hcase with h | h
      · exact h.2.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hP₀)
      · exact h.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hq₀,hqR]))
          (Nat.cast_nonneg _))
    push_cast
    refine (mul_le_mul hG₁ hbound hqp.le (Real.exp_nonneg _)).trans ?_
    rw [← mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hq₀,hqR])) (Nat.cast_nonneg _)
  · exact (div_le_iff₀ (hqp.trans_le hQ)).mpr
      (hh.trans (mul_le_mul_of_nonneg_left hQ (Real.exp_nonneg _)))

#print axioms avalanche_huge_gap_last_scale
end ExtendedHarper
