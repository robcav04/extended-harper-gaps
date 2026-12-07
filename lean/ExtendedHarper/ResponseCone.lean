import ExtendedHarper.RowResponse
import ExtendedHarper.TransferHilbertEnergy
import ExtendedHarper.DividedTransfer

/-! Cone propagation of the two lifted waves of the weak gap. The upper growth factor is
`e^b + 2η`, not a norm-equivalence constant raised to the length of the product. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open MeasureTheory Filter Topology
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

def responseProduct (T : ℕ → M₂) : ℕ → M₂
  | 0 => 1
  | n+1 => T n * responseProduct T n

private theorem responseProduct_entry_norm (M : M₂) {q : ℝ}
    (hq : 0 ≤ q) (h : ∀ i j, ‖M i j‖ ≤ q) : ‖M‖ ≤ 8*q := by
  apply (matrix_norm_le_four_transferHilbert M).trans
  have ht : ‖transferHilbert M‖ ≤ 2*q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 2 × Fin 2, q^2 := Finset.sum_le_sum fun p _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- Entrywise small perturbations of the two diagonal modes give both
exponential bounds for the full product, with only a fixed factor 8. -/
theorem responseProduct_cone_norm (a d : ℂ) (η : ℝ) (e₀ e₁ e₂ e₃ : ℕ → ℂ)
    (h₀ : ∀ n, ‖e₀ n‖ ≤ η) (h₁ : ∀ n, ‖e₁ n‖ ≤ η)
    (h₂ : ∀ n, ‖e₂ n‖ ≤ η) (h₃ : ∀ n, ‖e₃ n‖ ≤ η)
    (hgap : ‖d‖ + 2*η ≤ ‖a‖ - 2*η) (n : ℕ) :
    let Q (j : ℕ) : M₂ := !![a+e₀ j, e₁ j; e₂ j, d+e₃ j]
    (‖a‖-2*η)^n ≤ ‖responseProduct Q n‖ ∧
      ‖responseProduct Q n‖ ≤ 8*(‖a‖+2*η)^n := by
  intro Q
  let M := responseProduct Q
  have hη : 0 ≤ η := (norm_nonneg _).trans (h₀ 0)
  have hes (k : ℕ) (j : Fin 2) :
      M (k+1) 0 j = (a+e₀ k) * M k 0 j + e₁ k * M k 1 j ∧
      M (k+1) 1 j = e₂ k * M k 0 j + (d+e₃ k) * M k 1 j := by
    simp [M, Q, responseProduct, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨-, hlo⟩ := response_cone_iterate a d η e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ hgap
    (fun k => M k 0 0) (fun k => M k 1 0) (by simp [M, responseProduct])
    (fun k => (hes k 0).1) (fun k => (hes k 0).2) n
  refine ⟨?_, responseProduct_entry_norm _ (by positivity) ?_⟩
  · have hl : (‖a‖-2*η)^n ≤ ‖M n 0 0‖ := by
      simpa [M, responseProduct] using hlo
    exact hl.trans (matrix_l2_entry_le _ _ _)
  have hu (k : ℕ) (j : Fin 2) : ∀ i : Fin 2, ‖M k i j‖ ≤ (‖a‖+2*η)^k := by
    induction k with
    | zero =>
      intro i
      simp only [M, responseProduct, pow_zero, Matrix.one_apply]
      split <;> simp
    | succ k ih =>
      have hη' (z : ℂ) (hz : ‖z‖ ≤ η) (i : Fin 2) :
          ‖z * M k i j‖ ≤ η*((‖a‖+2*η)^k) := by
        rw [norm_mul]
        exact mul_le_mul hz (ih i) (norm_nonneg _) hη
      have htop (u v : ℂ) (hv : ‖v‖ ≤ η) (i : Fin 2) :
          ‖(u+v) * M k i j‖ ≤ (‖u‖+η)*((‖a‖+2*η)^k) := by
        rw [norm_mul]
        exact mul_le_mul ((norm_add_le _ _).trans (add_le_add_right hv _)) (ih i)
          (norm_nonneg _) (by positivity)
      intro i
      fin_cases i
      · change ‖M (k+1) 0 j‖ ≤ _
        rw [(hes k j).1, pow_succ']
        calc
          _ ≤ ‖(a+e₀ k) * M k 0 j‖ + ‖e₁ k * M k 1 j‖ := norm_add_le _ _
          _ ≤ _ := by linarith [htop a (e₀ k) (h₀ k) 0, hη' (e₁ k) (h₁ k) 1]
      · change ‖M (k+1) 1 j‖ ≤ _
        rw [(hes k j).2, pow_succ']
        have hh := mul_le_mul_of_nonneg_right (show ‖d‖ ≤ ‖a‖ by linarith)
          (show 0 ≤ (‖a‖+2*η)^k by positivity)
        calc
          _ ≤ ‖e₂ k * M k 0 j‖ + ‖(d+e₃ k) * M k 1 j‖ := norm_add_le _ _
          _ ≤ _ := by linarith [htop d (e₃ k) (h₃ k) 1, hη' (e₂ k) (h₂ k) 0]
  exact fun i j => hu n j i

/-- Bounded bases at the two endpoints cost only one fixed multiplicative constant. The
hypothesis is `T_j P_j = P_{j+1} Q_j` from the lifted recurrences. -/
theorem responseProduct_bounded_basis (T Q P PInv : ℕ → M₂) {K : ℝ}
    (hP : ∀ j, P j * PInv j = 1) (hP' : ∀ j, PInv j * P j = 1)
    (hT : ∀ j, T j * P j = P (j+1) * Q j)
    (hK : 0 ≤ K) (hKP : ∀ j, ‖P j‖ ≤ K) (hKI : ∀ j, ‖PInv j‖ ≤ K) (n : ℕ) :
    ‖responseProduct Q n‖ ≤ K^2 * ‖responseProduct T n‖ ∧
      ‖responseProduct T n‖ ≤ K^2 * ‖responseProduct Q n‖ := by
  let A := responseProduct T
  let B := responseProduct Q
  have hinter (j : ℕ) : A j * P 0 = P j * B j := by
    induction j with
    | zero => simp [A, B, responseProduct]
    | succ j ih =>
      change (T j * A j) * P 0 = P (j+1) * (Q j * B j)
      rw [mul_assoc, ih, ← mul_assoc, hT, mul_assoc]
  have hA : A n = P n * B n * PInv 0 := by rw [← hinter, mul_assoc, hP, mul_one]
  have hB : B n = PInv n * (A n * P 0) := by rw [hinter, ← mul_assoc, hP', one_mul]
  constructor
  · calc
      ‖B n‖ ≤ ‖PInv n‖ * ‖A n * P 0‖ := by rw [hB]; exact norm_mul_le _ _
      _ ≤ K * (‖A n‖ * K) :=
        mul_le_mul (hKI n) ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hKP 0) (norm_nonneg _))) (norm_nonneg _) hK
      _ = _ := by ring
  · calc
      ‖A n‖ ≤ ‖P n * B n‖ * ‖PInv 0‖ := by rw [hA]; exact norm_mul_le _ _
      _ ≤ (K * ‖B n‖) * K :=
        mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hKP n)
          (norm_nonneg _))) (hKI 0) (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem responseLogFactors {b η : ℝ} (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hsmall : 4*η ≤ 1) :
    0 < Real.exp b - 2*η ∧
    b - 4*η ≤ Real.log (Real.exp b - 2*η) ∧
    Real.log (Real.exp b + 2*η) ≤ b + 2*η := by
  let x := Real.exp b
  have hx : 1 ≤ x := Real.one_le_exp_iff.mpr hb
  have hp : 0 < x - 2*η := by linarith
  have hq : 0 < x + 2*η := by linarith
  have hplus := Real.log_le_sub_one_of_pos (div_pos hq (by linarith : 0 < x))
  rw [Real.log_div hq.ne' (by linarith : x ≠ 0), show Real.log x = b from Real.log_exp b] at hplus
  have hu : (x + 2*η) / x - 1 ≤ 2*η := by
    have he : (x+2*η)/x ≤ 1+2*η := (div_le_iff₀ (by linarith : 0 < x)).mpr (by
      nlinarith [mul_nonneg hη (sub_nonneg.mpr hx)])
    linarith
  have hminus := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hp)
  rw [Real.log_div (by linarith : x ≠ 0) hp.ne', show Real.log x = b from Real.log_exp b] at hminus
  have hl : x / (x-2*η) - 1 ≤ 4*η := by
    have he : x / (x-2*η) ≤ 1+4*η := (div_le_iff₀ hp).mpr (by
      nlinarith [mul_nonneg hη (show 0 ≤ x-2*η-1/2 by linarith)])
    linarith
  exact ⟨hp, by linarith, by linarith⟩

/-- Finite logarithmic estimates on the true transfer. Smallness of
the residual needs only (4η≤b) and (4η≤1). -/
theorem responseProduct_log_bounds (T P PInv : ℕ → M₂)
    (a d : ℂ) (b η K : ℝ) (e₀ e₁ e₂ e₃ : ℕ → ℂ)
    (ha : ‖a‖ = Real.exp b) (hd : ‖d‖ = Real.exp (-b)) (hη : 0 ≤ η)
    (hsmall : 4*η ≤ 1) (hcone : 4*η ≤ b) (hK : 1 ≤ K)
    (hP : ∀ j, P j * PInv j = 1) (hP' : ∀ j, PInv j * P j = 1)
    (hT : ∀ j, T j * P j = P (j+1) * !![a+e₀ j, e₁ j; e₂ j, d+e₃ j])
    (hKP : ∀ j, ‖P j‖ ≤ K) (hKI : ∀ j, ‖PInv j‖ ≤ K)
    (h₀ : ∀ n, ‖e₀ n‖ ≤ η) (h₁ : ∀ n, ‖e₁ n‖ ≤ η)
    (h₂ : ∀ n, ‖e₂ n‖ ≤ η) (h₃ : ∀ n, ‖e₃ n‖ ≤ η) (n : ℕ) :
    (n : ℝ)*(b-4*η) - Real.log (K^2) ≤ Real.log ‖responseProduct T n‖ ∧
      Real.log ‖responseProduct T n‖ ≤
        (n : ℝ)*(b+2*η) + Real.log (8*K^2) := by
  let Q (j : ℕ) : M₂ := !![a+e₀ j, e₁ j; e₂ j, d+e₃ j]
  have hb : 0 ≤ b := by linarith
  obtain ⟨hp, hlog₁, hlog₂⟩ := responseLogFactors hb hη hsmall
  have hgap : ‖d‖ + 2*η ≤ ‖a‖ - 2*η := by
    rw [ha, hd]
    have hu : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith [Real.add_one_le_exp b]
  obtain ⟨hlo, hhi⟩ := responseProduct_cone_norm a d η e₀ e₁ e₂ e₃ h₀ h₁ h₂ h₃ hgap n
  rw [ha] at hlo hhi
  obtain ⟨hbl, hbu⟩ := responseProduct_bounded_basis T Q P PInv hP hP' hT
    (by linarith) hKP hKI n
  have hpos : 0 < ‖responseProduct T n‖ := by
    by_contra! hz
    have hj := hlo.trans hbl
    have hzero : ‖responseProduct T n‖ = 0 := le_antisymm hz (norm_nonneg _)
    rw [hzero, mul_zero] at hj
    exact (not_le_of_gt (pow_pos hp n)) hj
  have hK' : 0 < K := by linarith
  have hup : 0 < Real.exp b + 2*η := by positivity
  have hl := Real.log_le_log (pow_pos hp n) (hlo.trans hbl)
  rw [Real.log_pow, Real.log_mul (pow_ne_zero _ hK'.ne') hpos.ne'] at hl
  have hh : ‖responseProduct T n‖ ≤ (8*K^2)*(Real.exp b + 2*η)^n := by
    calc
      _ ≤ K^2 * ‖responseProduct Q n‖ := hbu
      _ ≤ K^2 * (8*(Real.exp b+2*η)^n) := mul_le_mul_of_nonneg_left hhi (sq_nonneg K)
      _ = _ := by ring
  have hu := Real.log_le_log hpos hh
  rw [Real.log_mul (by positivity : 8*K^2 ≠ 0) (pow_ne_zero _ hup.ne'), Real.log_pow] at hu
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlog₁ (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  · linarith [mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]

local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem responseProduct_eq_cocycleProduct (A : JacobiCocycle) (ω φ : 𝕋) (n : ℕ) :
    responseProduct (fun j => A (φ+j • ω)) n = jacobiCocycleProduct A ω n φ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [responseProduct, ih, jacobiCocycleProduct]

/-- The finite bounds imply a bound for the phase-averaged
Lyapunov exponent. Endpoint basis constants disappear after dividing by
the number of sites. This applies to the divided growth established by
the scalar Thouless argument. -/
theorem responseGrowth_of_wave_basis (A : JacobiCocycle) (ω : 𝕋)
    (a d : ℂ) (b η K : ℝ)
    (ha : ‖a‖ = Real.exp b) (hd : ‖d‖ = Real.exp (-b)) (hη : 0 ≤ η)
    (hsmall : 4*η ≤ 1) (hcone : 4*η ≤ b) (hK : 1 ≤ K)
    (hdata : ∀ᵐ φ ∂μ₀, ∃ (P PInv : ℕ → M₂) (e₀ e₁ e₂ e₃ : ℕ → ℂ),
      (∀ j, P j * PInv j = 1) ∧ (∀ j, PInv j * P j = 1) ∧
      (∀ j, A (φ+j • ω) * P j = P (j+1) * !![a+e₀ j, e₁ j; e₂ j, d+e₃ j]) ∧
      (∀ j, ‖P j‖ ≤ K) ∧ (∀ j, ‖PInv j‖ ≤ K) ∧
      (∀ j, ‖e₀ j‖ ≤ η) ∧ (∀ j, ‖e₁ j‖ ≤ η) ∧ (∀ j, ‖e₂ j‖ ≤ η) ∧ (∀ j, ‖e₃ j‖ ≤ η))
    (hI : ∀ n, Integrable (fun φ => Real.log ‖jacobiCocycleProduct A ω n φ‖) μ₀)
    {L : ℝ} (hL : Tendsto (fun n : ℕ => jacobiCocycleLogMean A ω n / (n : ℝ)) atTop (𝓝 L)) :
    b-4*η ≤ L ∧ L ≤ b+2*η := by
  have hmean (n : ℕ) :
      (n : ℝ)*(b-4*η) - Real.log (K^2) ≤ jacobiCocycleLogMean A ω n ∧
      jacobiCocycleLogMean A ω n ≤ (n : ℝ)*(b+2*η) + Real.log (8*K^2) := by
    have hv : ∀ᵐ φ ∂μ₀,
        (n : ℝ)*(b-4*η)-Real.log (K^2) ≤ Real.log ‖jacobiCocycleProduct A ω n φ‖ ∧
        Real.log ‖jacobiCocycleProduct A ω n φ‖ ≤ (n : ℝ)*(b+2*η)+Real.log (8*K^2) := by
      filter_upwards [hdata] with φ hφ
      obtain ⟨P, PInv, e₀, e₁, e₂, e₃, hP, hP', hT, hKP, hKI, h₀, h₁, h₂, h₃⟩ := hφ
      rw [← responseProduct_eq_cocycleProduct]
      exact responseProduct_log_bounds _ _ _ _ _ _ _ _ _ _ _ _
        ha hd hη hsmall hcone hK hP hP' hT hKP hKI h₀ h₁ h₂ h₃ n
    constructor
    · have h := integral_mono_ae (integrable_const ((n : ℝ)*(b-4*η)-Real.log (K^2))) (hI n)
        (hv.mono fun _ hh => hh.1)
      simpa only [jacobiCocycleLogMean, integral_const, probReal_univ, one_smul] using h
    · have h := integral_mono_ae (hI n) (integrable_const ((n : ℝ)*(b+2*η)+Real.log (8*K^2)))
        (hv.mono fun _ hh => hh.2)
      simpa only [jacobiCocycleLogMean, integral_const, probReal_univ, one_smul] using h
  have hlim (c C : ℝ) : Tendsto (fun n : ℕ => c + C/(n : ℝ)) atTop (𝓝 c) := by
    have hc := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul C
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero, add_zero] using hc.const_add c
  constructor
  · apply le_of_tendsto_of_tendsto (hlim (b-4*η) (-Real.log (K^2))) hL
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have he := div_le_div_of_nonneg_right (hmean n).1 (Nat.cast_nonneg n)
    rw [sub_div, mul_div_cancel_left₀ _ hn'] at he
    simpa only [neg_div, sub_eq_add_neg] using he
  · apply le_of_tendsto_of_tendsto hL (hlim (b+2*η) (Real.log (8*K^2)))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have he := div_le_div_of_nonneg_right (hmean n).2 (Nat.cast_nonneg n)
    rwa [add_div, mul_div_cancel_left₀ _ hn'] at he

/-- The normalised residuals determine the error of the transfer in the changing basis.
Here `u₀ v₀` are already divided by the exponential at the current site, not at the
preceding site. -/
theorem responseStep_of_wave_defects (β βPrev : ℂ) (V : ℝ) (E a d : ℂ)
    (u₀ v₀ u v uNext vNext : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0)
    (Pinv : M₂) (K η βmin : ℝ) (hβmin : 0 < βmin) (hβbound : βmin ≤ ‖β‖)
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hI : ‖Pinv‖ ≤ K)
    (hInv : ((!![uNext, vNext; a⁻¹*u, d⁻¹*v] : M₂) * Pinv) = 1)
    (hu : ‖(E-(V : ℂ))*u - conj βPrev*u₀ - β*a*uNext‖ ≤ η)
    (hv : ‖(E-(V : ℂ))*v - conj βPrev*v₀ - β*d*vNext‖ ≤ η) :
    ∃ e₀ e₁ e₂ e₃ : ℂ,
      dividedJacobiStep β βPrev V E * (!![u,v;u₀,v₀] : M₂) =
        (!![uNext,vNext;a⁻¹*u,d⁻¹*v] : M₂) * !![a+e₀,e₁;e₂,d+e₃] ∧
      ‖e₀‖ ≤ K*η/βmin ∧ ‖e₁‖ ≤ K*η/βmin ∧
      ‖e₂‖ ≤ K*η/βmin ∧ ‖e₃‖ ≤ K*η/βmin := by
  let r := (E-(V : ℂ))*u - conj βPrev*u₀ - β*a*uNext
  let s := (E-(V : ℂ))*v - conj βPrev*v₀ - β*d*vNext
  let Q : M₂ := !![r/β,s/β;0,0]
  let P : M₂ := !![uNext,vNext;a⁻¹*u,d⁻¹*v]
  let B : M₂ := !![a,0;0,d]
  let Δ := Pinv*Q
  have hrec : dividedJacobiStep β βPrev V E * (!![u,v;u₀,v₀] : M₂) =
      P*B + Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dividedJacobiStep, P, B, Q, r, s, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul, div_eq_mul_inv, hβ] <;>
      field_simp <;> ring
  have hform : B + Δ = !![a+Δ 0 0, Δ 0 1; Δ 1 0, d+Δ 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hbound (i j : Fin 2) : ‖Δ i j‖ ≤ K*η/βmin := by
    have hentry : ‖Pinv i 0‖ ≤ K := (matrix_l2_entry_le Pinv i 0).trans hI
    have hquot (g : ℂ) (hg : ‖g‖ ≤ η) : ‖Pinv i 0 * (g/β)‖ ≤ K*η/βmin := by
      rw [norm_mul, norm_div, ← mul_div_assoc]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul hentry hg (norm_nonneg _) hK) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hK hη) hβmin hβbound)
    fin_cases j
    · change ‖Δ i 0‖ ≤ _
      simpa [Δ, Q, Matrix.mul_apply, Fin.sum_univ_two] using hquot r hu
    · change ‖Δ i 1‖ ≤ _
      simpa [Δ, Q, Matrix.mul_apply, Fin.sum_univ_two] using hquot s hv
  refine ⟨Δ 0 0, Δ 0 1, Δ 1 0, Δ 1 1, ?_,
    hbound 0 0, hbound 0 1, hbound 1 0, hbound 1 1⟩
  rw [← hform, hrec, mul_add, show P*Δ = Q from by rw [show Δ = Pinv*Q from rfl,
    ← mul_assoc, show P*Pinv = 1 from hInv, one_mul]]

end ExtendedHarper
