import ExtendedHarper.StripAnalyticLocalEnergy
import ExtendedHarper.ShiftedAvalancheStep

/-! The nonsingular large-deviation theorem with constants uniform on any
fixed bounded analytic strip class, including rational approximant
frequencies. No restriction on the Fourier degree of the sampling. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1800000

def analyticTransferProduct (F : ℂ → TransferMatrix) (x : ℝ) : ℕ → ℂ → TransferMatrix
  | 0, _ => 1
  | n+1, t => F (t+((2*Real.pi*x*(n : ℝ) : ℝ) : ℂ)) * analyticTransferProduct F x n t

theorem analyticTransferProduct_periodic {F : ℂ → TransferMatrix}
    (hp : ∀ t, F (t+(PhasePeriod : ℂ)) = F t) (x : ℝ) (n : ℕ) (t : ℂ) :
    analyticTransferProduct F x n (t+(PhasePeriod : ℂ)) = analyticTransferProduct F x n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [analyticTransferProduct,ih]
    rw [add_right_comm t (PhasePeriod : ℂ),hp]

theorem analyticTransferProduct_holomorphic {F : ℂ → TransferMatrix} {S : Set ℝ}
    (hF : AnalyticOnNhd ℂ F {t : ℂ | t.im ∈ S}) (x : ℝ) (n : ℕ) :
    AnalyticOnNhd ℂ (analyticTransferProduct F x n) {t : ℂ | t.im ∈ S} := by
  induction n with
  | zero => exact analyticOnNhd_const
  | succ n ih =>
    intro t ht
    exact ((hF _ (by simpa using ht)).comp (analyticAt_id.add analyticAt_const)).mul (ih t ht)

theorem analyticTransferProduct_repr {F : ℂ → TransferMatrix} {A : JacobiCocycle}
    (hr : ∀ t : ℝ, A (t : PhaseCircle) = F (t : ℂ)) (x : ℝ) (n : ℕ) (t : ℝ) :
    jacobiCocycleProduct A (longitudinalRotation x 1) n (t : PhaseCircle) =
      analyticTransferProduct F x n (t : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [jacobiCocycleProduct,analyticTransferProduct,ih,longitudinalRotation_nat_smul]
    unfold longitudinalRotation
    rw [← QuotientAddGroup.mk_add,hr,Complex.ofReal_add,Int.cast_natCast]

private theorem analyticTransferProduct_bounds {F : ℂ → TransferMatrix} {S : Set ℝ}
    {B : ℝ} (hB : 1 ≤ B)
    (hF : ∀ t : ℂ, t.im ∈ S → ‖F t‖ ≤ B ∧ B⁻¹ ≤ ‖(F t).det‖)
    (x : ℝ) (n : ℕ) (t : ℂ) (ht : t.im ∈ S) :
    ‖analyticTransferProduct F x n t‖ ≤ B^n ∧
      (B⁻¹)^n ≤ ‖(analyticTransferProduct F x n t).det‖ := by
  induction n with
  | zero => simp [analyticTransferProduct]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := hF (t+((2*Real.pi*x*(n : ℝ) : ℝ) : ℂ)) (by simpa using ht)
    constructor
    · rw [analyticTransferProduct,pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul h₁ ih.1 (norm_nonneg _) (zero_le_one.trans hB))
    · rw [analyticTransferProduct,Matrix.det_mul,norm_mul,pow_succ']
      exact mul_le_mul h₂ ih.2 (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hB)) _) (norm_nonneg _)

private theorem analytic_det {F : ℂ → TransferMatrix} {S : Set ℂ}
    (hF : AnalyticOnNhd ℂ F S) : AnalyticOnNhd ℂ (fun t => (F t).det) S := by
  intro t ht
  have he (i j : Fin 2) : AnalyticAt ℂ (fun w => F w i j) t := by
    let l : TransferMatrix →ₗ[ℂ] ℂ := {
      toFun := fun B => B i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    let L : TransferMatrix →L[ℂ] ℂ := ⟨l,l.continuous_of_finiteDimensional⟩
    exact (L.analyticAt _).comp (hF t ht)
  have h : (fun w => (F w).det) = ((fun w => F w 0 0) * (fun w => F w 1 1)) -
      ((fun w => F w 0 1) * (fun w => F w 1 0)) := by
    funext w
    simp only [Matrix.det_fin_two,Pi.mul_apply,Pi.sub_apply]
  rw [h]
  exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))

private theorem analytic_hilbert_eq_sq {A : TransferMatrix} (n : ℕ) :
    determinantNormalizedHilbertLog A n =
      (1/(2*(n : ℝ)))*Real.log (‖transferHilbert A‖^2) +
        (-1/(4*(n : ℝ)))*Real.log (‖A.det‖^2) := by
  unfold determinantNormalizedHilbertLog
  simp only [Real.log_pow,Nat.cast_ofNat]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp
    ; ring

private theorem analytic_hilbert_bound {A : TransferMatrix} {K : ℝ}
    (hK : 1 ≤ K) {n : ℕ} (hn : 0 < n)
    (h₁ : ‖A‖ ≤ K^n) (h₂ : (K⁻¹)^n ≤ ‖A.det‖) :
    |determinantNormalizedHilbertLog A n| ≤ 2*Real.log K+Real.log 4+Real.log 2 := by
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hKl : 0 ≤ Real.log K := Real.log_nonneg hK
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < ‖A.det‖ := (pow_pos (inv_pos.mpr hKp) _).trans_le h₂
  have hA : A ≠ 0 := fun h => by simp [h] at hd
  have hu : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hH : 0 < ‖transferHilbert A‖ := norm_pos_iff.mpr (fun hz =>
    hA (transferHilbert_injective (by simpa only [map_zero] using hz : transferHilbert A = transferHilbert 0)))
  have hlog₁ := Real.log_le_log hu h₁
  have hlog₂ := Real.log_le_log (pow_pos (inv_pos.mpr hKp) n) h₂
  rw [Real.log_pow] at hlog₁
  rw [Real.log_pow,Real.log_inv] at hlog₂
  have hdet := matrix_two_log_det_le A (norm_pos_iff.mp hd)
  have hnorm := abs_le.mp (transferHilbert_log_norm_error hA)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let M := 2*Real.log K+Real.log 4+Real.log 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnM := mul_le_mul_of_nonneg_right hn1 hM
  have ht : 0 ≤ ((n : ℝ) - 1)*Real.log K := mul_nonneg (sub_nonneg.mpr hn1) hKl
  have h₄ : 0 ≤ ((n : ℝ) - 1)*Real.log 4 := mul_nonneg (sub_nonneg.mpr hn1) h4
  have h₂' : 0 ≤ ((n : ℝ) - 1)*Real.log 2 := mul_nonneg (sub_nonneg.mpr hn1) h2
  change |determinantNormalizedHilbertLog A n| ≤ M
  rw [abs_le,determinantNormalizedHilbertLog,le_div_iff₀ hn',div_le_iff₀ hn']
  dsimp only [M]
  constructor <;> nlinarith only [hlog₁,hlog₂,hdet,hnorm.1,hnorm.2,h4,h2,hKl,ht,h₄,h₂']

private theorem analytic_nonsingular_hilbert_fourier {d B : ℝ} (hd : 0 < d) (hB : 1 ≤ B)
    {F : ℂ → TransferMatrix}
    (hF : AnalyticOnNhd ℂ F {t : ℂ | t.im ∈ Ioo (-3*d) (3*d)})
    (hp : ∀ t, F (t+(PhasePeriod : ℂ)) = F t)
    (hb : ∀ t : ℂ, t.im ∈ Ioo (-3*d) (3*d) → ‖F t‖ ≤ B ∧ B⁻¹ ≤ ‖(F t).det‖)
    {A : JacobiCocycle} (hr : ∀ t : ℝ, A (t : PhaseCircle) = F (t : ℂ))
    (x : ℝ) {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : m ≠ 0) :
    let v (φ : PhaseCircle) := determinantNormalizedHilbertLog
      (jacobiCocycleProduct A (longitudinalRotation x 1) n φ) n
    let M := 2*Real.log B+Real.log 4+Real.log 2
    ‖fourierCoeff (fun φ => (v φ : ℂ)) m‖ ≤ (6*M/d)/(m.natAbs : ℝ) := by
  dsimp only
  let P := analyticTransferProduct F x n
  let H (t : ℂ) := transferHilbert (P t)
  let D (t : ℂ) := (P t).det
  let S := Ioo (-3*d) (3*d)
  let M := 2*Real.log B+Real.log 4+Real.log 2
  have hS : IsOpen S := isOpen_Ioo
  have hsub : Icc (-2*d) (2*d) ⊆ S := fun _ ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hPA := analyticTransferProduct_holomorphic hF x n
  have hHA : AnalyticOnNhd ℂ H {t : ℂ | t.im ∈ S} :=
    fun t ht => (transferHilbert.analyticAt _).comp (hPA t ht)
  have hDA : AnalyticOnNhd ℂ D {t : ℂ | t.im ∈ S} := analytic_det hPA
  have hpp := analyticTransferProduct_periodic hp x n
  have hHp (t : ℂ) : H (t+((2*Real.pi : ℝ) : ℂ)) = H t := congrArg transferHilbert (hpp t)
  have hDp (t : ℂ) : D (t+((2*Real.pi : ℝ) : ℂ)) = D t := congrArg Matrix.det (hpp t)
  have hDn (t : ℂ) (ht : t.im ∈ S) : D t ≠ 0 :=
    norm_ne_zero_iff.mp ((pow_pos (inv_pos.mpr (by linarith : 0 < B)) n).trans_le
      (analyticTransferProduct_bounds hB hb x n t ht).2).ne'
  have hHn (t : ℂ) (ht : t.im ∈ S) : H t ≠ 0 := by
    intro he
    apply hDn t ht
    have hz : P t = 0 := transferHilbert_injective (by simpa only [map_zero] using he :
      transferHilbert (P t) = transferHilbert 0)
    simp [D,hz]
  have hh := strip_normalized_log_energy_fourier (γ := 0) (α := 1/(2*(n : ℝ)))
    (β := -1/(4*(n : ℝ))) hd (by positivity) hS hsub
    (by simpa only [sub_zero] using hHA) (by simpa only [sub_zero] using hDA)
    hHp hDp (by simpa only [sub_zero] using hHn) (by simpa only [sub_zero] using hDn)
    (fun t ht => by
      have hh := analyticTransferProduct_bounds hB hb x n t (hsub (by simpa only [sub_zero] using ht))
      change |(1/(2*(n : ℝ)))*Real.log (‖transferHilbert (P t)‖^2) +
        (-1/(4*(n : ℝ)))*Real.log (‖(P t).det‖^2)| ≤ M
      rw [← analytic_hilbert_eq_sq]
      exact analytic_hilbert_bound hB hn hh.1 hh.2) m hm
  let f (t : ℝ) : ℂ := (determinantNormalizedHilbertLog (P (t : ℂ)) n : ℂ)
  have hf : (fun φ : PhaseCircle => (determinantNormalizedHilbertLog
      (jacobiCocycleProduct A (longitudinalRotation x 1) n φ) n : ℂ)) =
      AddCircle.liftIoc PhasePeriod 0 f := by
    funext φ
    let r := AddCircle.equivIoc PhasePeriod 0 φ
    have he : ((r : ℝ) : PhaseCircle) = φ := AddCircle.coe_equivIoc
    rw [← he,AddCircle.liftIoc_coe_apply r.property,analyticTransferProduct_repr hr]
  rw [hf,fourierCoeff_liftIoc_eq]
  have he : (6*M/d)/(m.natAbs : ℝ) = 6*M/((m.natAbs : ℝ)*d) := by ring
  rw [he]
  simpa only [f,H,D,PhasePeriod,Complex.ofReal_zero,zero_mul,add_zero,zero_add,← analytic_hilbert_eq_sq]
    using hh

private theorem analytic_hilbert_continuous {A : JacobiCocycle} {ω : PhaseCircle}
    (hA : Continuous A) (hd : ∀ φ, (A φ).det ≠ 0) (N : ℕ) :
    Continuous (fun φ => determinantNormalizedHilbertLog (jacobiCocycleProduct A ω N φ) N) := by
  let M := jacobiCocycleProduct A ω N
  have hMd (φ : PhaseCircle) : (M φ).det ≠ 0 := jacobiCocycleProduct_det_ne_zero _ _ hd N φ
  have hn (φ : PhaseCircle) : M φ ≠ 0 := fun he => hMd φ (by rw [he,Matrix.det_zero])
  have hM := continuous_jacobiCocycleProduct hA ω N
  have he (i j : Fin 2) : Continuous (fun φ => M φ i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hM)
  have hd' : Continuous (fun φ => (M φ).det) := by
    simp only [Matrix.det_fin_two]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have h₁ : Continuous (fun φ => Real.log ‖transferHilbert (M φ)‖) :=
    (transferHilbert.continuous.comp hM).norm.log (fun φ => by
      change ‖transferHilbert (M φ)‖ ≠ 0
      intro he
      apply hn φ
      apply transferHilbert_injective
      rw [map_zero]
      exact norm_eq_zero.mp he)
  have h₂ : Continuous (fun φ => Real.log ‖(M φ).det‖) :=
    hd'.norm.log (fun φ => norm_ne_zero_iff.mpr (hMd φ))
  exact (h₁.sub (h₂.div_const 2)).div_const N

/-- Uniform regular-cocycle deviation on any common strip and any real
frequency with a suitable reduced rational approximant (including the
exact rational itself). The constants precede the sampling and rotation. -/
theorem analytic_nonsingular_large_deviation {d B : ℝ} (hd : 0 < d) (hB : 1 ≤ B) :
    ∃ H ≥ 8, ∃ c > 0, ∀ (F : ℂ → TransferMatrix),
      AnalyticOnNhd ℂ F {t : ℂ | t.im ∈ Ioo (-3*d) (3*d)} →
      (∀ t, F (t+(PhasePeriod : ℂ)) = F t) →
      (∀ t : ℂ, t.im ∈ Ioo (-3*d) (3*d) → ‖F t‖ ≤ B ∧ B⁻¹ ≤ ‖(F t).det‖) →
      ∀ (A : JacobiCocycle), Continuous A →
      (∀ t : ℝ, A (t : PhaseCircle) = F (t : ℂ)) →
      ∀ x : ℝ, ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 →
      ∀ {q N : ℕ}, H ≤ (q : ℝ)*κ^2 → H*(q : ℝ) ≤ (N : ℝ)*κ^2 →
      ∀ {a : ℤ}, Int.gcd (q : ℤ) a = 1 → |x-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2 →
      (μ₀).real (badGrowth (avalancheNormalize ∘ A) (longitudinalRotation x 1) N κ) ≤
        Real.exp (-c*κ*(q : ℝ)) := by
  let M := 2*Real.log B+Real.log 4+Real.log 2
  let B' := 8*B^2
  let D' := Real.log 2+2*Real.log B
  let b := 2*Real.log B'+D'
  let L := b+2*Real.log 4
  have hB' : 1 ≤ B' := by dsimp [B']; nlinarith
  have hD' : 0 ≤ D' := by dsimp [D']; linarith [Real.log_nonneg hB,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hbp : 0 ≤ b := by dsimp [b]; linarith [Real.log_nonneg hB']
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hM : 0 ≤ M := by dsimp [M]; linarith [Real.log_nonneg hB,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  obtain ⟨H,hH,c,hc,he⟩ := finite_scale_fejer_deviation
    (show 0 ≤ 6*M/d by positivity) hL
  let H' := 4*H+4*Real.log 4
  have hH' : 8 ≤ H' := by dsimp [H']; linarith
  refine ⟨H',hH',c/2,half_pos hc,?_⟩
  intro F hF hp hb A hA hr x κ hκ hκ1 q N hq hN a ha hap
  have hcircle (φ : PhaseCircle) : ‖A φ‖ ≤ B ∧ B⁻¹ ≤ ‖(A φ).det‖ := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [hr]
    exact hb _ (by simpa only [Complex.ofReal_im] using
      (show (0 : ℝ) ∈ Ioo (-3*d) (3*d) from ⟨by linarith, by linarith⟩))
  have hAd (φ : PhaseCircle) : (A φ).det ≠ 0 :=
    norm_ne_zero_iff.mp ((inv_pos.mpr (by linarith : 0 < B)).trans_le (hcircle φ).2).ne'
  have hCTRL (φ : PhaseCircle) : ‖A φ‖ ≤ B' ∧ ‖(A φ)⁻¹‖ ≤ B' ∧ |Real.log ‖(A φ).det‖| ≤ D' :=
    matrix_two_uniform_noncut_controls hB (hcircle φ).1 (hcircle φ).2
  let ω := longitudinalRotation x 1
  let u (φ : PhaseCircle) := determinantNormalizedLog (jacobiCocycleProduct A ω N φ) N
  let v (φ : PhaseCircle) := determinantNormalizedHilbertLog (jacobiCocycleProduct A ω N φ) N
  have hq' : (8 : ℝ) ≤ q := by
    have hh : κ^2 ≤ 1 := (pow_le_pow_left₀ hκ.le hκ1 2).trans_eq (one_pow _)
    exact (hH'.trans hq).trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (mul_one _))
  have hq0 : 0 < (q : ℝ) := by linarith
  have hN' : (0 : ℝ) < N := by
    have hh : 0 < H'*(q : ℝ) := mul_pos (by linarith) hq0
    by_contra hbad
    exact (not_le.mpr (hh.trans_le hN)) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hbad) (sq_nonneg _))
  have hN0 : 0 < N := Nat.cast_pos.mp hN'
  have hhq : H ≤ (q : ℝ)*(κ/2)^2 := by dsimp [H'] at hq; nlinarith only [hq,h4]
  have hhN : H*(q : ℝ) ≤ (N : ℝ)*(κ/2)^2 := by
    dsimp [H'] at hN
    nlinarith only [hN,mul_nonneg h4.le hq0.le]
  have herr : 2*(Real.log 4/(N : ℝ)) ≤ κ/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hN']
    have hgain : 4*Real.log 4 ≤ H'*(q : ℝ) := by
      have hle : 4*Real.log 4 ≤ H' := by dsimp [H']; linarith
      exact hle.trans (le_mul_of_one_le_right (by linarith) (by linarith))
    have hk : κ^2 ≤ κ := by nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hκ1)]
    have hg := (hgain.trans hN).trans (mul_le_mul_of_nonneg_left hk hN'.le)
    linarith only [hg,show (N : ℝ)*κ = κ*N by ring]
  have hvc : Continuous v := analytic_hilbert_continuous hA hAd N
  have hui : Integrable u μ₀ := normalizedOperatorLog_integrable hA hAd N
  have hvi : Integrable v μ₀ :=
    hvc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPoint (φ : PhaseCircle) : |v φ-u φ| ≤ Real.log 4/(N : ℝ) := by
    apply determinantNormalizedHilbert_error _ hN0
    intro hh
    exact jacobiCocycleProduct_det_ne_zero A _ hAd N φ (by rw [hh,Matrix.det_zero])
  have hMean := integral_diff_bound_probability hvi hui hPoint
  have hf0 :
      fourierCoeff (fun φ => (v φ : ℂ)) 0 = ((∫ ψ, v ψ ∂μ₀ : ℝ) : ℂ) := by
    simp [fourierCoeff,integral_complex_ofReal]
  have hvar (φ : PhaseCircle) (j : ℤ) :
      ‖(v (φ+j • ((2*Real.pi*x : ℝ) : PhaseCircle)) : ℂ)-(v φ : ℂ)‖ ≤
        L*((j.natAbs : ℝ)+1)/(N : ℝ) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hrot : ((2*Real.pi*x : ℝ) : PhaseCircle) = ω := by simp [ω,longitudinalRotation]
    rw [hrot]
    have hh := hilbert_log_signed_rotation_bound A ω hAd hB' (fun φ => (hCTRL φ).1)
      (fun φ => (hCTRL φ).2.1) (fun φ => (hCTRL φ).2.2) N hN0 j φ
    refine hh.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    change (j.natAbs : ℝ)*b+2*Real.log 4 ≤ L*((j.natAbs : ℝ)+1)
    dsimp only [L]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.natAbs) h4.le]
  have hfe := he (half_pos hκ) (by linarith : κ/2 ≤ 1) hhq hhN x ha hap
    (fun φ => (v φ : ℂ)) (Complex.continuous_ofReal.comp hvc)
    (fun _ hm => analytic_nonsingular_hilbert_fourier hd hB hF hp hb hr x hN0 hm) hvar
  rw [hf0] at hfe
  have hsub : {φ : PhaseCircle | κ ≤ |u φ-∫ ψ, u ψ ∂μ₀|} ⊆
      {φ | κ/2 ≤ ‖(v φ : ℂ)-((∫ ψ, v ψ ∂μ₀ : ℝ) : ℂ)‖} := by
    intro t ht
    change κ ≤ |u t-∫ ψ, u ψ ∂μ₀| at ht
    change κ/2 ≤ ‖(v t : ℂ)-((∫ ψ, v ψ ∂μ₀ : ℝ) : ℂ)‖
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hpoint := hPoint t
    have hh : u t-(∫ ψ, u ψ ∂μ₀) =
       (v t-(∫ ψ, v ψ ∂μ₀)) + ((∫ ψ, v ψ ∂μ₀)-(∫ ψ, u ψ ∂μ₀)) - (v t-u t) := by ring
    rw [hh] at ht
    linarith only [ht,hpoint,hMean,herr,
      abs_sub ((v t-(∫ ψ, v ψ ∂μ₀)) + ((∫ ψ, v ψ ∂μ₀)-(∫ ψ, u ψ ∂μ₀))) (v t-u t),
      abs_add_le (v t-(∫ ψ, v ψ ∂μ₀)) ((∫ ψ, v ψ ∂μ₀)-(∫ ψ, u ψ ∂μ₀))]
  have heq (φ : PhaseCircle) :
      u φ = pointGrowth (avalancheNormalize ∘ A) ω N φ := by
    unfold u pointGrowth determinantNormalizedLog
    rw [← avalancheNormalize_product,
      avalancheNormalize_logNorm _ (jacobiCocycleProduct_det_ne_zero A ω hAd N φ)]
  have hm := (measureReal_mono hsub).trans hfe
  simp_rw [heq,integral_pointGrowth] at hm
  simpa only [badGrowth,ω,show -c * (κ/2) * (q : ℝ) = -(c/2) * κ * (q : ℝ) by ring] using hm

#print axioms analytic_nonsingular_large_deviation

private theorem analytic_norm_avalancheNormalize_le {A : TransferMatrix} {B : ℝ}
    (hB : 1 ≤ B) (hA : ‖A‖ ≤ B) (hdet : B⁻¹ ≤ ‖A.det‖) :
    ‖avalancheNormalize A‖ ≤ B^2 := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hdp : 0 < ‖A.det‖ := (inv_pos.mpr hBp).trans_le hdet
  have h₁ : (B⁻¹)^2 ≤ ‖A.det‖ := by
    have hi : 0 ≤ B⁻¹ := inv_nonneg.mpr hBp.le
    have hh : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
    rw [pow_two]
    exact ((mul_le_mul_of_nonneg_left hh hi).trans_eq (mul_one _)).trans hdet
  have h₂ : B⁻¹ ≤ Real.sqrt ‖A.det‖ :=
    Real.le_sqrt_of_sq_le h₁
  have h₃ := inv_anti₀ (inv_pos.mpr hBp) h₂
  rw [inv_inv] at h₃
  unfold avalancheNormalize
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),pow_two]
  exact mul_le_mul h₃ hA (norm_nonneg _) hBp.le


/-- Interface giving the three uniform constants needed by the subsequent
avalanche argument for a strip class. -/
theorem analytic_nonsingular_large_deviation_uniform {d B : ℝ} (hd : 0 < d) (hB : 1 ≤ B) :
    ∃ K ≥ 2, ∃ H ≥ 8, ∃ c > 0, ∀ (F : ℂ → TransferMatrix),
      AnalyticOnNhd ℂ F {t : ℂ | t.im ∈ Ioo (-3*d) (3*d)} →
      (∀ t, F (t+(PhasePeriod : ℂ)) = F t) →
      (∀ t : ℂ, t.im ∈ Ioo (-3*d) (3*d) → ‖F t‖ ≤ B ∧ B⁻¹ ≤ ‖(F t).det‖) →
      ∀ (A : JacobiCocycle), Continuous A →
      (∀ t : ℝ, A (t : PhaseCircle) = F (t : ℂ)) →
      ∀ x : ℝ,
        let T := avalancheNormalize ∘ A
        let ω := longitudinalRotation x 1
        Continuous T ∧ (∀ φ, ‖(T φ).det‖ = 1) ∧ (∀ φ, ‖T φ‖ ≤ K) ∧
          ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 →
          ∀ {q N : ℕ}, H ≤ (q : ℝ)*κ^2 → H*(q : ℝ) ≤ (N : ℝ)*κ^2 →
          ∀ {a : ℤ}, Int.gcd (q : ℤ) a = 1 → |x-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2 →
          (μ₀).real (badGrowth T ω N κ) ≤ Real.exp (-c*κ*(q : ℝ)) := by
  obtain ⟨H,hH,c,hc,hdev⟩ := analytic_nonsingular_large_deviation hd hB
  refine ⟨2+B^2,by linarith [sq_nonneg B],H,hH,c,hc,?_⟩
  intro F hF hp hb A hA hr x
  have hcircle (φ : PhaseCircle) : ‖A φ‖ ≤ B ∧ B⁻¹ ≤ ‖(A φ).det‖ := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [hr]
    exact hb _ (by simpa only [Complex.ofReal_im] using
      (show (0 : ℝ) ∈ Ioo (-3*d) (3*d) from ⟨by linarith, by linarith⟩))
  have hnon (φ : PhaseCircle) : (A φ).det ≠ 0 :=
    norm_ne_zero_iff.mp ((inv_pos.mpr (by linarith : 0 < B)).trans_le (hcircle φ).2).ne'
  refine ⟨continuous_avalancheNormalize_comp hA hnon,
    fun φ => avalancheNormalize_det_norm _ (hnon φ),
    fun φ => (analytic_norm_avalancheNormalize_le hB (hcircle φ).1 (hcircle φ).2).trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)),
    ?_⟩
  intro κ hκ hk q N hq hn a ha hap
  exact hdev F hF hp hb A hA hr x hκ hk hq hn ha hap

#print axioms analytic_nonsingular_large_deviation_uniform
end ExtendedHarper
