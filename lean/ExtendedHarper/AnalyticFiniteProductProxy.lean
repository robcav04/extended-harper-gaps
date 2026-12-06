import ExtendedHarper.AnalyticFourierApprox
import ExtendedHarper.PhasePolynomial
import ExtendedHarper.TransferStripFourier
import ExtendedHarper.AvalancheScaleStep

/-! Stability and polynomial approximation of finite-scale analytic cocycle growth. -/

noncomputable section
namespace ExtendedHarper
open Set Matrix
open scoped Matrix Matrix.Norms.L2Operator

local notation "𝕋" => PhaseCircle
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

private theorem phasePolynomial_fourier_nat (n : ℕ) :
    PhasePolynomial n (fun θ : 𝕋 => fourier (n : ℤ) θ) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, fourier_zero] using PhasePolynomial.constant 1
  | succ n ih =>
    exact (ih.mul PhasePolynomial.character).congr (by
      funext θ
      rw [Nat.cast_succ, fourier_add])

private theorem phasePolynomial_fourier_neg (n : ℕ) :
    PhasePolynomial n (fun θ : 𝕋 => fourier (-(n : ℤ)) θ) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, neg_zero, fourier_zero] using PhasePolynomial.constant 1
  | succ n ih =>
    exact (ih.mul PhasePolynomial.inv_character).congr (by
      funext θ
      rw [Nat.cast_succ, neg_add, fourier_add]
      congr 1
      have h : (fourier 1 θ) * (fourier (-1) θ) = 1 := by
        rw [← fourier_add]
        norm_num [fourier_zero]
      exact inv_eq_of_mul_eq_one_right h)

theorem phasePolynomial_fourierTruncation (f : 𝕋 → ℂ) (K : ℕ) :
    PhasePolynomial K (fourierTruncation f (frequencyWindow K)) := by
  unfold fourierTruncation
  apply PhasePolynomial.sum
  intro m hm
  have hm' : m.natAbs ≤ K := by
    simp only [frequencyWindow, Finset.mem_Icc] at hm
    obtain ⟨j, rfl | rfl⟩ := m.eq_nat_or_neg <;> simp at hm ⊢ <;> omega
  have hp : PhasePolynomial m.natAbs (fun θ : 𝕋 => fourier m θ) := by
    obtain ⟨j, rfl | rfl⟩ := m.eq_nat_or_neg
    · simpa using phasePolynomial_fourier_nat j
    · simpa using phasePolynomial_fourier_neg j
  exact (hp.const_mul (fourierCoeff f m)).mono hm'

private theorem log_abs_sub_le_of_lower {x y c : ℝ} (hc : 0 < c)
    (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y|/c := by
  wlog hxy : y ≤ x generalizing x y
  · simpa only [abs_sub_comm (Real.log y) (Real.log x), abs_sub_comm y x]
      using this (x := y) (y := x) hy hx (le_of_not_ge hxy)
  have hxp := hc.trans_le hx
  have hyp := hc.trans_le hy
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hyp hxy)), abs_of_nonneg (sub_nonneg.mpr hxy),
    ← Real.log_div hxp.ne' hyp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hxp hyp)).trans ?_
  rw [div_sub_one hyp.ne']
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hc hy

private theorem norm_matrix_le_eight_entry {M : M₂} {e : ℝ}
    (he : 0 ≤ e) (hM : ∀ i j, ‖M i j‖ ≤ e) : ‖M‖ ≤ 8*e := by
  have hH : ‖transferHilbert M‖ ≤ 2*e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 2 × Fin 2, e^2 := Finset.sum_le_sum (fun p _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hM p.1 p.2) _)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  exact (matrix_norm_le_four_transferHilbert M).trans (by linarith)

private theorem matrix_det_sub_norm_le {M P : M₂} {u e : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ e) (hM : ∀ i j, ‖M i j‖ ≤ u)
    (hP : ∀ i j, ‖P i j - M i j‖ ≤ e) :
    ‖P.det - M.det‖ ≤ 4*u*e + 2*e^2 := by
  have hp (i j : Fin 2) : ‖P i j‖ ≤ u+e := by
    calc
      _ ≤ ‖P i j - M i j‖ + ‖M i j‖ := by simpa using norm_add_le (P i j - M i j) (M i j)
      _ ≤ _ := by linarith [hP i j, hM i j]
  have hm (i j k l : Fin 2) : ‖P i j * P k l - M i j * M k l‖ ≤ e*(u+e)+u*e := by
    rw [show P i j * P k l - M i j * M k l =
      (P i j - M i j) * P k l + M i j * (P k l - M k l) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hP i j) (hp k l) (norm_nonneg _) he)
      (mul_le_mul (hM i j) (hP k l) (norm_nonneg _) hu)
  rw [Matrix.det_fin_two, Matrix.det_fin_two,
    show P 0 0 * P 1 1 - P 0 1 * P 1 0 - (M 0 0 * M 1 1 - M 0 1 * M 1 0) =
      (P 0 0 * P 1 1 - M 0 0 * M 1 1) - (P 0 1 * P 1 0 - M 0 1 * M 1 0) by ring]
  exact (norm_sub_le _ _).trans (by linarith only [hm 0 0 1 1, hm 0 1 1 0,
    show 2*(e*(u+e)+u*e) = 4*u*e + 2*e^2 by ring])

/-- Stable determinant-normalized logs from lower bounds for the determinant and
operator norm of the original matrix and uniform entrywise approximation. -/
theorem determinantNormalizedLog_proxy_error {M P : M₂} {u e d m : ℝ} {n : ℕ}
    (_hn : 0 < n) (hu : 0 ≤ u) (he : 0 ≤ e) (hd : 0 < d) (hm : 0 < m)
    (hdM : d ≤ ‖M.det‖) (hmM : m ≤ ‖M‖)
    (hM : ∀ i j, ‖M i j‖ ≤ u) (hP : ∀ i j, ‖P i j - M i j‖ ≤ e)
    (hdsmall : 4*u*e + 2*e^2 ≤ d/2) (hmsmall : 8*e ≤ m/2) :
    P.det ≠ 0 ∧ |determinantNormalizedLog M n - determinantNormalizedLog P n| ≤
      (16*e/m + (4*u*e + 2*e^2)/d)/n := by
  have hdn : |‖M.det‖ - ‖P.det‖| ≤ 4*u*e+2*e^2 :=
    (abs_norm_sub_norm_le M.det P.det).trans (by
      rw [norm_sub_rev]
      exact matrix_det_sub_norm_le hu he hM hP)
  have hmn : |‖M‖ - ‖P‖| ≤ 8*e := (abs_norm_sub_norm_le M P).trans (by
    rw [norm_sub_rev]
    exact norm_matrix_le_eight_entry he hP)
  have hdP : d/2 ≤ ‖P.det‖ := by linarith [(abs_le.mp hdn).2]
  have hmP : m/2 ≤ ‖P‖ := by linarith [(abs_le.mp hmn).2]
  refine ⟨norm_pos_iff.mp ((half_pos hd).trans_le hdP), ?_⟩
  have hdl := (log_abs_sub_le_of_lower (half_pos hd) (by linarith : d/2 ≤ ‖M.det‖) hdP).trans
    (div_le_div_of_nonneg_right hdn (by positivity))
  have hml := (log_abs_sub_le_of_lower (half_pos hm) (by linarith : m/2 ≤ ‖M‖) hmP).trans
    (div_le_div_of_nonneg_right hmn (by positivity))
  unfold determinantNormalizedLog
  rw [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [show Real.log ‖M‖ - Real.log ‖M.det‖ / 2 - (Real.log ‖P‖ - Real.log ‖P.det‖ / 2) =
    (Real.log ‖M‖ - Real.log ‖P‖) - (Real.log ‖M.det‖ - Real.log ‖P.det‖)/2 by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (8*e)/(m/2) + ((4*u*e+2*e^2)/(d/2))/2 := add_le_add hml
      (div_le_div_of_nonneg_right hdl (by norm_num))
    _ = _ := by ring

private theorem analytic_product_on_real (A : ℂ → M₂) (B : JacobiCocycle)
    (hreal : ∀ x : ℝ, B x = A x) (ω x : ℝ) (n : ℕ) :
    analyticDetOrbitProduct A (fun k => (x : ℂ) + ((k : ℝ)*ω : ℝ)) n =
      jacobiCocycleProduct B (ω : 𝕋) n (x : 𝕋) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [analyticDetOrbitProduct, jacobiCocycleProduct, ih]
    congr 1
    rw [← Complex.ofReal_add, ← hreal, AddCircle.coe_add, ← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- At every positive length, a uniformly nonsingular analytic
cocycle in a common periodic strip family has a polynomial proxy of linear
degree for its determinant-normalized finite product growth. The cutoff is uniform over all real rotations and both cocycles satisfying
the given bounds. -/
theorem analytic_finiteProduct_normalizedLog_proxy_all {a U d κ : ℝ}
    (ha : 0 < a) (hU : 0 ≤ U) (hd : 0 < d) (hd₁ : d ≤ 1) (hκ : 0 < κ) :
    ∃ D : ℕ, ∀ {A : ℂ → M₂} {B : JacobiCocycle},
      (∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a}) →
      Function.Periodic A (PhasePeriod : ℂ) →
      (∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ U) →
      (∀ x : ℝ, B x = A x) →
      (∀ θ, d ≤ ‖(B θ).det‖) →
      ∀ (ω : ℝ) (n : ℕ), 0 < n →
        ∃ P : JacobiCocycle, Continuous P ∧
          (∀ i j, PhasePolynomial (D*n) (fun θ => P θ i j)) ∧
          (∀ θ, (P θ).det ≠ 0) ∧
          ∀ θ, |determinantNormalizedLog (jacobiCocycleProduct B (ω : 𝕋) n θ) n -
            determinantNormalizedLog (P θ) n| ≤ κ/4 := by
  classical
  let T := max (2*U) 1
  have hT₁ : 1 ≤ T := le_max_right _ _
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  let η : ℝ := min (1/32) (κ/152)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/32 := min_le_left _ _
  have hη₂ : η ≤ κ/152 := min_le_right _ _
  let s := Real.exp (-a)
  have hs₀ : 0 < s := Real.exp_pos _
  have hs₁ : s < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  let C := 2*s/(1-s)
  have hC : 0 < C := div_pos (by positivity) (sub_pos.mpr hs₁)
  let q := min 1 (η/C)
  have hq₀ : 0 < q := lt_min (by norm_num) (div_pos hη hC)
  have hq₁ : q ≤ 1 := min_le_left _ _
  have hqη : C*q ≤ η := by
    have ht := (le_div_iff₀ hC).mp (show q ≤ η/C from min_le_right _ _)
    linarith
  let r := (d*q)/T
  have hr : 0 < r := div_pos (mul_pos hd hq₀) hT
  obtain ⟨D,hD⟩ := exists_pow_lt_of_lt_one (div_pos hr hT) hs₁
  refine ⟨D,?_⟩
  intro A B hA hper hbound hreal hdet ω n hn
  choose f hf hfE using fun i j : Fin 2 =>
    analytic_orbitProduct_fourierTruncation_entry ha hA hper hbound ω n (D*n) i j
  let P : JacobiCocycle := fun θ i j => fourierTruncation (f i j) (frequencyWindow (D*n)) θ
  let M := jacobiCocycleProduct B (ω : 𝕋) n
  let e := C*r^n
  let v := d^n
  let u := T^n
  have hv : 0 < v := pow_pos hd _
  have hv₁ : v ≤ 1 := pow_le_one₀ hd.le hd₁
  have hu : 1 ≤ u := one_le_pow₀ hT₁
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hs : C*q^n ≤ η :=
    (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_of_le_one hq₀.le hq₁ hn : q^n ≤ q) hC.le).trans hqη
  have hue : u*e ≤ η*v := calc
    _ = (C*q^n)*v := by
      dsimp only [u,e,v,r]
      rw [mul_left_comm, ← mul_pow, show T * ((d*q)/T) = d*q by
        field_simp, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hv.le
  have htail : 2 * (2*U)^n * s^(D*n+1)/(1-s) ≤ e := calc
    _ = C * ((2*U)*s^D)^n := by
      dsimp only [C]
      rw [pow_succ, pow_mul, mul_pow]
      ring
    _ ≤ e := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (calc
          (2*U)*s^D ≤ T*(r/T) :=
            mul_le_mul (le_max_left _ _) hD.le (by positivity) hT.le
          _ = r := by field_simp) _) hC.le
  have hev : e ≤ η*v := (by simpa using mul_le_mul_of_nonneg_right hu he : e ≤ u*e).trans hue
  have he₁ : e ≤ 1 := calc
    _ ≤ η*v := hev
    _ ≤ η := by simpa using mul_le_mul_of_nonneg_left hv₁ hη.le
    _ ≤ 1 := by linarith
  have hEE : 4*u*e+2*e^2 ≤ 6*η*v := by
    have h₁ := mul_le_mul_of_nonneg_left hue (by norm_num : (0:ℝ) ≤ 4)
    have h₂ : e^2 ≤ η*v := (by simpa [pow_two] using mul_le_mul_of_nonneg_right he₁ he :
      e^2 ≤ e).trans hev
    linarith
  have hdM (θ : 𝕋) : v ≤ ‖(M θ).det‖ := by
    change d^n ≤ ‖(jacobiCocycleProduct B (ω : 𝕋) n θ).det‖
    rw [jacobiCocycleProduct_det, norm_prod]
    calc
      d^n = ∏ _k ∈ Finset.range n, d := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hd.le) (fun _ _ => hdet _)
  have hmM (θ : 𝕋) : v/2 ≤ ‖M θ‖ := by
    by_cases hh : (1/2 : ℝ) ≤ ‖M θ‖
    · linarith
    · have hsmall : 2*‖M θ‖ ≤ 1 := by linarith
      have hsq := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (M θ))
      have ht := (hdM θ).trans (matrix_two_det_norm_le (M θ))
      nlinarith only [hsq, ht, hv.le]
  have hMu (θ : 𝕋) (i j : Fin 2) : ‖M θ i j‖ ≤ u := by
    induction θ using Quotient.inductionOn with
    | h x =>
      change ‖jacobiCocycleProduct B (ω : 𝕋) n (x : 𝕋) i j‖ ≤ u
      rw [← analytic_product_on_real A B hreal]
      refine ((analytic_orbitProduct_entry_data hA hper hbound hU ω n i j).2.2 (x : ℂ) ?_).trans ?_
      · simpa using ha.le
      · exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
  have hPe (θ : 𝕋) (i j : Fin 2) : ‖P θ i j - M θ i j‖ ≤ e := by
    induction θ using Quotient.inductionOn with
    | h x =>
      change ‖fourierTruncation (f i j) (frequencyWindow (D*n)) (x : 𝕋) -
        jacobiCocycleProduct B (ω : 𝕋) n (x : 𝕋) i j‖ ≤ e
      rw [← analytic_product_on_real A B hreal, ← hf i j x, norm_sub_rev]
      exact (hfE i j x).trans htail
  have hsmallD : 4*u*e+2*e^2 ≤ v/2 := hEE.trans (by
    have hh := mul_le_mul_of_nonneg_right hη₁ hv.le
    linarith)
  have hsmallM : 8*e ≤ (v/2)/2 := by
    have hh := mul_le_mul_of_nonneg_right hη₁ hv.le
    linarith
  have hx (θ : 𝕋) := determinantNormalizedLog_proxy_error hn (by linarith : 0 ≤ u) he hv
    (half_pos hv) (hdM θ) (hmM θ) (hMu θ) (hPe θ) hsmallD hsmallM
  refine ⟨P, ?_, fun i j => phasePolynomial_fourierTruncation (f i j) _, fun θ => (hx θ).1, ?_⟩
  · apply continuous_matrix
    intro i j
    exact continuous_fourierTruncation (f i j) _
  · intro θ
    refine (hx θ).2.trans ?_
    have h1 : 16*e/(v/2) ≤ 32*η := (div_le_iff₀ (half_pos hv)).mpr (by linarith)
    have h2 : (4*u*e+2*e^2)/v ≤ 6*η := (div_le_iff₀ hv).mpr hEE
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by
      have hh := mul_le_mul_of_nonneg_left hnR (show 0 ≤ κ/4 by positivity)
      linarith)

#print axioms analytic_finiteProduct_normalizedLog_proxy_all

/-- A compatibility form allowing an explicit minimum length. -/
theorem analytic_finiteProduct_normalizedLog_proxy {a U d κ : ℝ}
    (ha : 0 < a) (hU : 0 ≤ U) (hd : 0 < d) (hd₁ : d ≤ 1) (hκ : 0 < κ) :
    ∃ D n₀ : ℕ, ∀ {A : ℂ → M₂} {B : JacobiCocycle},
      (∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a}) →
      Function.Periodic A (PhasePeriod : ℂ) →
      (∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ U) →
      (∀ x : ℝ, B x = A x) →
      (∀ θ, d ≤ ‖(B θ).det‖) →
      ∀ (ω : ℝ) (n : ℕ), n₀ ≤ n → 0 < n →
        ∃ P : JacobiCocycle, Continuous P ∧
          (∀ i j, PhasePolynomial (D*n) (fun θ => P θ i j)) ∧
          (∀ θ, (P θ).det ≠ 0) ∧
          ∀ θ, |determinantNormalizedLog (jacobiCocycleProduct B (ω : 𝕋) n θ) n -
            determinantNormalizedLog (P θ) n| ≤ κ/4 := by
  obtain ⟨D,h⟩ := analytic_finiteProduct_normalizedLog_proxy_all ha hU hd hd₁ hκ
  exact ⟨D,0,fun hA hper hbound hreal hdet ω n _ hn =>
    h hA hper hbound hreal hdet ω n hn⟩

/-- The polynomial proxy premise for the long-scale avalanche theorem, at both
sampled lengths. A holomorphic determinant-one normalization is a special case
of the real determinant-modulus-one assumption. -/
theorem analytic_nearRational_matrix_proxy_all {a U κ : ℝ}
    (ha : 0 < a) (hU : 0 ≤ U) (hκ : 0 < κ) :
    ∃ D : ℕ, ∀ {A : ℂ → M₂} {B : JacobiCocycle},
      (∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a}) →
      Function.Periodic A (PhasePeriod : ℂ) →
      (∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ U) →
      (∀ x : ℝ, B x = A x) →
      (∀ θ, ‖(B θ).det‖ = 1) →
      ∀ (x : ℝ) (N : ℕ), 0 < N →
        ∀ n ∈ ({N,N+N} : Set ℕ), ∃ P : JacobiCocycle, Continuous P ∧
          (∀ i j, PhasePolynomial (D*n) (fun θ => P θ i j)) ∧ (∀ θ, (P θ).det ≠ 0) ∧
          ∀ θ, |pointGrowth B (longitudinalRotation x 1) n θ -
            determinantNormalizedLog (P θ) n| ≤ κ/4 := by
  obtain ⟨D,hproxy⟩ :=
    analytic_finiteProduct_normalizedLog_proxy_all ha hU one_pos (le_refl (1 : ℝ)) hκ
  refine ⟨D,?_⟩
  intro A B hA hper hbound hreal hdet x N hN n hn
  have hn' : N ≤ n := by
    simp only [mem_insert_iff, mem_singleton_iff] at hn
    rcases hn with rfl | rfl <;> omega
  obtain ⟨P,hPc,hPP,hPd,hPe⟩ := hproxy hA hper hbound hreal (fun θ => (hdet θ).ge)
    (2*Real.pi*x*(1 : ℤ)) n (hN.trans_le hn')
  refine ⟨P,hPc,hPP,hPd,fun θ => ?_⟩
  unfold pointGrowth
  have hh := hPe θ
  change |determinantNormalizedLog (jacobiCocycleProduct B (longitudinalRotation x 1) n θ) n -
    determinantNormalizedLog (P θ) n| ≤ κ/4 at hh
  simpa [determinantNormalizedLog, norm_det_cocycleProduct_one B (longitudinalRotation x 1) hdet]
    using hh

#print axioms analytic_nearRational_matrix_proxy_all
/-- A compatibility form allowing an explicit minimum length. -/
theorem analytic_nearRational_matrix_proxy {a U κ : ℝ}
    (ha : 0 < a) (hU : 0 ≤ U) (hκ : 0 < κ) :
    ∃ D n₀ : ℕ, ∀ {A : ℂ → M₂} {B : JacobiCocycle},
      (∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a}) →
      Function.Periodic A (PhasePeriod : ℂ) →
      (∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ U) →
      (∀ x : ℝ, B x = A x) →
      (∀ θ, ‖(B θ).det‖ = 1) →
      ∀ (x : ℝ) (N : ℕ), n₀ ≤ N → 0 < N →
        ∀ n ∈ ({N,N+N} : Set ℕ), ∃ P : JacobiCocycle, Continuous P ∧
          (∀ i j, PhasePolynomial (D*n) (fun θ => P θ i j)) ∧ (∀ θ, (P θ).det ≠ 0) ∧
          ∀ θ, |pointGrowth B (longitudinalRotation x 1) n θ -
            determinantNormalizedLog (P θ) n| ≤ κ/4 := by
  obtain ⟨D,h⟩ := analytic_nearRational_matrix_proxy_all ha hU hκ
  exact ⟨D,0,fun hA hper hbound hreal hdet x n _ hn =>
    h hA hper hbound hreal hdet x n hn⟩

end ExtendedHarper
