import ExtendedHarper.RotationHarmonicBlocks

/-! Quantitative choices of orbit mean length and Fourier cutoff in the
Bourgain–Jitomirskaya large-deviation argument. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set
set_option maxHeartbeats 1200000

private def orbitScaleConstant (C : ℝ) : ℝ :=
  1+16*C*Real.sqrt 2*inverseSquareIntMass

private def blockScaleConstant (C : ℝ) : ℝ :=
  16*C*(2+2*inverseSquareIntMass)

private def cutoffScaleConstant (C : ℝ) : ℝ :=
  1/(32*(1+blockScaleConstant C))

private def deviationScaleConstant (C L : ℝ) : ℝ :=
  16+32*blockScaleConstant C+16*C/cutoffScaleConstant C+8*L*(orbitScaleConstant C+2)

theorem quantitative_fejer_scales {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ H ≥ 8, ∃ c > 0, ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 →
      ∀ {q N : ℕ}, H ≤ (q : ℝ)*κ^2 → H*(q : ℝ) ≤ (N : ℝ)*κ^2 →
      ∃ R K : ℕ, 0 < R ∧ 0 < K ∧
        2*(L*((R : ℝ)+1)/N) + fejerLowBudget C q R K + κ/4 ≤ κ ∧
        2*C^2/((K : ℝ)*(κ/4)^2) ≤ Real.exp (-c*κ*(q : ℝ)) := by
  let A := orbitScaleConstant C
  let B := blockScaleConstant C
  let d := cutoffScaleConstant C
  let H := deviationScaleConstant C L
  have hI := inverseSquareIntMass_nonneg
  have hB : 0 ≤ B := by unfold B blockScaleConstant; positivity
  have hA : 1 ≤ A := by
    unfold A orbitScaleConstant
    linarith [show 0 ≤ 16*C*Real.sqrt 2*inverseSquareIntMass by positivity]
  have hd : 0 < d := by unfold d cutoffScaleConstant; positivity
  have h32 : 32*B*d ≤ 1 := by
    change 32*B*(1/(32*(1+B))) ≤ 1
    rw [mul_one_div,div_le_iff₀ (by positivity : 0 < 32*(1+B))]
    linarith
  have hH8 : 8 ≤ H := by
    change 8 ≤ 16+32*B+16*C/d+8*L*(A+2)
    linarith [show 0 ≤ 16*C/d by positivity,show 0 ≤ 8*L*(A+2) by positivity]
  have hHB : 32*B ≤ H := by
    change 32*B ≤ 16+32*B+16*C/d+8*L*(A+2)
    linarith [show 0 ≤ 16*C/d by positivity,show 0 ≤ 8*L*(A+2) by positivity]
  have hHc : 16*C/d ≤ H := by
    change 16*C/d ≤ 16+32*B+16*C/d+8*L*(A+2)
    linarith [show 0 ≤ 8*L*(A+2) by positivity]
  have hHL : 8*L*(A+2) ≤ H := by
    change 8*L*(A+2) ≤ 16+32*B+16*C/d+8*L*(A+2)
    linarith [show 0 ≤ 16*C/d by positivity]
  refine ⟨H,hH8,d/2,half_pos hd,?_⟩
  intro κ hκ hκ1 q N hq hN
  have hκ2 : κ^2 ≤ 1 := (pow_le_pow_left₀ hκ.le hκ1 2).trans_eq (one_pow _)
  have hκ2' : κ^2 ≤ κ := by nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hκ1)]
  have hq8 : (8 : ℝ) ≤ q :=
    (hH8.trans hq).trans ((mul_le_mul_of_nonneg_left hκ2 (Nat.cast_nonneg _)).trans_eq (mul_one _))
  have hqp : 0 < (q : ℝ) := by linarith
  have hNp : 0 < (N : ℝ) := by
    have hh : 0 < H*(q : ℝ) := mul_pos (by linarith) hqp
    by_contra hbad
    exact (not_le.mpr (hh.trans_le hN)) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hbad) (sq_nonneg _))
  have hqκ : H ≤ (q : ℝ)*κ := hq.trans (mul_le_mul_of_nonneg_left hκ2' hqp.le)
  let R := ⌈A*(q : ℝ)/κ⌉₊
  let X := Real.exp (d*κ*(q : ℝ))
  let K := ⌈X⌉₊
  have hRlower : A*(q : ℝ)/κ ≤ (R : ℝ) := Nat.le_ceil _
  have hRup : (R : ℝ) < A*(q : ℝ)/κ+1 := Nat.ceil_lt_add_one (by positivity)
  have hRp : 0 < (R : ℝ) := (by positivity : 0 < A*(q : ℝ)/κ).trans_le hRlower
  have hX1 : 1 ≤ X := by
    dsimp [X]
    exact Real.one_le_exp (by positivity)
  have hKlower : X ≤ (K : ℝ) := Nat.le_ceil _
  have hKp : 0 < (K : ℝ) := (zero_lt_one.trans_le hX1).trans_le hKlower
  have hKupper : (K : ℝ) ≤ 2*X := (Nat.ceil_lt_add_one (zero_le_one.trans hX1)).le.trans
    (by linarith)
  have hlogK : 1+Real.log K ≤ 2+d*κ*(q : ℝ) := by
    have hh := Real.log_le_log hKp hKupper
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hX1).ne'] at hh
    change Real.log K ≤ Real.log 2+Real.log (Real.exp (d*κ*(q : ℝ))) at hh
    rw [Real.log_exp] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hqr : (q : ℝ)/R ≤ κ/A := by
    rw [div_le_div_iff₀ hRp (zero_lt_one.trans_le hA)]
    have hh := (div_le_iff₀ hκ).mp hRlower
    linarith only [hh,show (q : ℝ)*A = A*q by ring,
      show (R : ℝ)*κ = κ*R by ring]
  have hqr1 : (q : ℝ)/R ≤ 1 :=
    hqr.trans ((div_le_one (zero_lt_one.trans_le hA)).mpr (hκ1.trans hA))
  have hRi : ((R : ℝ)+1) ≤ (A+2)*(q : ℝ)/κ := by
    have h₁ : 1 ≤ (q : ℝ)/κ := (le_div_iff₀ hκ).mpr (by linarith)
    have h₂ : (A+2)*(q : ℝ)/κ = A*(q : ℝ)/κ+2*((q : ℝ)/κ) := by ring
    rw [h₂]
    linarith
  have hE : 2*(L*((R : ℝ)+1)/N) ≤ κ/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hNp]
    have hh := mul_le_mul_of_nonneg_left hRi (show 0 ≤ 2*L by positivity)
    have hhh := (mul_le_mul_of_nonneg_right hHL hqp.le).trans hN
    have hd' : 2*L*((A+2)*(q : ℝ)/κ) ≤ κ/4*(N : ℝ) := by
      rw [← mul_div_assoc,div_le_iff₀ hκ]
      nlinarith only [hhh]
    simpa only [mul_assoc] using hh.trans hd'
  have hfirst : C*(Real.sqrt 2*inverseSquareIntMass*(q/(R : ℝ))) ≤ κ/16 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hqr (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans_le hA)]
    have hh : 16*(C*(Real.sqrt 2*inverseSquareIntMass)) ≤ A := by
      unfold A orbitScaleConstant
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right hh hκ.le]
  have hsecond : C*((16*(2+2*(q/(R : ℝ))^2*inverseSquareIntMass)/(q : ℝ))*(1+Real.log K)) ≤ κ/8 := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.cast_pos.mp hKp)
    have houter : C*(16*(2+2*(q/(R : ℝ))^2*inverseSquareIntMass)/(q : ℝ)) ≤ B/q := by
      have hqr2 : (q/(R : ℝ))^2 ≤ 1 := (pow_le_pow_left₀ (by positivity) hqr1 2).trans_eq (one_pow _)
      have ht : 2+2*(q/(R : ℝ))^2*inverseSquareIntMass ≤ 2+2*inverseSquareIntMass := by
        nlinarith [mul_le_mul_of_nonneg_right hqr2 hI]
      unfold B blockScaleConstant
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (by norm_num)) hqp.le) hC).trans_eq (by ring)
    have hh := mul_le_mul houter hlogK
      (by linarith [Real.log_nonneg hK1]) (show 0 ≤ B/q by positivity)
    have hsmall₁ : 2*B/(q : ℝ) ≤ κ/16 := by
      rw [div_le_iff₀ hqp]
      linarith [hHB.trans hqκ]
    have hsmall₂ : B*d*κ ≤ κ/32 := by nlinarith only [mul_le_mul_of_nonneg_right h32 hκ.le]
    rw [← mul_assoc]
    refine hh.trans ?_
    calc
      _ = 2*B/(q : ℝ)+B*d*κ := by field_simp
      _ ≤ _ := by linarith
  have hlow : fejerLowBudget C q R K ≤ κ/4 := by
    unfold fejerLowBudget
    rw [mul_add]
    linarith only [hfirst,hsecond,hκ]
  have htail : 2*C^2/((K : ℝ)*(κ/4)^2) ≤ Real.exp (-(d/2)*κ*(q : ℝ)) := by
    have hpow : 32*C^2/κ^2 ≤ Real.exp ((d/2)*κ*(q : ℝ)) := by
      let t := (d/2)*κ*(q : ℝ)
      have ht : 0 ≤ t := by positivity
      have hh := (div_le_iff₀ hd).mp (hHc.trans hq)
      have hh' : 8*C/κ ≤ t := by
        rw [div_le_iff₀ hκ]
        dsimp only [t]
        nlinarith only [hh]
      have hs := pow_le_pow_left₀ (show 0 ≤ 8*C/κ by positivity) hh' 2
      have hpar : 32*C^2/κ^2 ≤ 1+t+t^2/2 := by
        rw [show 32*C^2/κ^2 = (8*C/κ)^2/2 by ring]
        linarith only [hs,ht]
      exact hpar.trans (Real.quadratic_le_exp_of_nonneg ht)
    calc
      _ ≤ 2*C^2/(X*(κ/4)^2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hKlower (sq_nonneg _))
      _ = (32*C^2/κ^2)/X := by ring
      _ ≤ Real.exp ((d/2)*κ*(q : ℝ))/X := div_le_div_of_nonneg_right hpow (zero_le_one.trans hX1)
      _ = _ := by unfold X; rw [← Real.exp_sub]; congr 1; ring
  exact ⟨R,K,Nat.cast_pos.mp hRp,Nat.cast_pos.mp hKp,by linarith only [hE,hlow,hκ],htail⟩

#print axioms quantitative_fejer_scales

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem finite_scale_fejer_deviation {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ H ≥ 8, ∃ c > 0, ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 →
      ∀ {q N : ℕ}, H ≤ (q : ℝ)*κ^2 → H*(q : ℝ) ≤ (N : ℝ)*κ^2 →
      ∀ {a : ℤ} (ω : ℝ), Int.gcd (q : ℤ) a = 1 →
        |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2 →
      ∀ (f : PhaseCircle → ℂ), Continuous f →
        (∀ m : ℤ, m ≠ 0 → ‖fourierCoeff f m‖ ≤ C/(m.natAbs : ℝ)) →
        (∀ (x : PhaseCircle) (j : ℤ),
          ‖f (x+j • ((2*Real.pi*ω : ℝ) : PhaseCircle))-f x‖ ≤ L*((j.natAbs : ℝ)+1)/(N : ℝ)) →
      (μ₀).real {x | κ ≤ ‖f x-fourierCoeff f 0‖} ≤ Real.exp (-c*κ*(q : ℝ)) := by
  obtain ⟨H,hH,c,hc,hscales⟩ := quantitative_fejer_scales hC hL
  refine ⟨H,hH,c,hc,?_⟩
  intro κ hκ hκ1 q N hq hN a ω hcop happ f hf hF hvar
  obtain ⟨R,K,hR,hK,hnum,htail⟩ := hscales hκ hκ1 hq hN
  let θ : PhaseCircle := ((2*Real.pi*ω : ℝ) : PhaseCircle)
  let E := L*((R : ℝ)+1)/(N : ℝ)
  let B := fejerLowBudget C q R K
  have hq8 : 8 ≤ q := by
    have hκ2 : κ^2 ≤ 1 := (pow_le_pow_left₀ hκ.le hκ1 2).trans_eq (one_pow _)
    have h := (hH.trans hq).trans ((mul_le_mul_of_nonneg_left hκ2 (Nat.cast_nonneg _)).trans_eq (mul_one _))
    exact_mod_cast h
  have hint : Integrable f μ₀ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlow := rational_approximant_fejer_coeff_sum hint ω hq8 hR hcop happ K hK hC hF
  have hv (x : PhaseCircle) (j : ℕ) (hj : j < R) :
       ‖f (x+j • θ)-f x‖ ≤ E ∧ ‖f (x+j • (-θ))-f x‖ ≤ E := by
    have hh : L*((j : ℝ)+1)/(N : ℝ) ≤ E :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (Nat.cast_le.mpr hj.le) le_rfl) hL) (Nat.cast_nonneg _)
    have h₁ := hvar x (j : ℤ)
    have h₂ := hvar x (-(j : ℤ))
    change ‖f (x+(j : ℤ) • θ)-f x‖ ≤ _ at h₁
    change ‖f (x+(-(j : ℤ)) • θ)-f x‖ ≤ _ at h₂
    simp only [Int.natAbs_natCast,natCast_zsmul] at h₁
    simp only [Int.natAbs_neg,Int.natAbs_natCast,neg_zsmul,natCast_zsmul] at h₂
    exact ⟨h₁.trans hh, by rw [smul_neg]; exact h₂.trans hh⟩
  have hm := orbitFejer_bad_measure_from_lowModes hf θ hR hK (half_pos (half_pos hκ) : 0 < κ/2/2)
    hF (fun x j hj => (hv x j hj).1) (fun x j hj => (hv x j hj).2) hlow
  have hsub : {x | κ ≤ ‖f x-fourierCoeff f 0‖} ⊆ {x | 2*E+B+κ/4 ≤ ‖f x-fourierCoeff f 0‖} :=
    fun _ hx => hnum.trans hx
  exact (measureReal_mono hsub).trans ((by
    simpa only [show κ/2/2 = κ/4 by ring] using hm :
    (μ₀).real {x | 2*E+B+κ/4 ≤ ‖f x-fourierCoeff f 0‖} ≤ _).trans htail)

#print axioms finite_scale_fejer_deviation
end ExtendedHarper
