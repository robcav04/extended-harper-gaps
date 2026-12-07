import ExtendedHarper.JMTraceTruncation
import ExtendedHarper.JMMahlerEnvelope
import ExtendedHarper.RationalCircleMeans

/-! The analytic trace truncation is a Laurent polynomial of bounded degree in the
`q`-fold phase. Shifting by a unit monomial and using Mahler's coefficient bounds turns
its positive-log mean into a finite coefficient envelope. -/

noncomputable section

namespace ExtendedHarper

open MeasureTheory Polynomial Real Filter

local instance : Fact (0 < PhasePeriod) := phasePeriod_pos
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- Ordinary polynomial obtained from the Laurent coefficients by a unit
monomial shift. Coefficient (j) corresponds to Laurent mode (j-K). -/
def jmLaurentPolynomial (K : ℕ) (c : ℤ → ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (2*K+1), monomial j (c ((j : ℤ) - (K : ℤ)))

theorem jmLaurentPolynomial_coeff (K : ℕ) (c : ℤ → ℂ) {j : ℕ} (hj : j ≤ 2*K) :
    (jmLaurentPolynomial K c).coeff j = c ((j : ℤ)-(K : ℤ)) := by
  simp only [jmLaurentPolynomial, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · exact fun h => False.elim (h (Finset.mem_range.mpr (by omega)))

theorem jmLaurentPolynomial_natDegree_le (K : ℕ) (c : ℤ → ℂ) :
    (jmLaurentPolynomial K c).natDegree ≤ 2*K := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp only [jmLaurentPolynomial, finsetSum_coeff, coeff_monomial]
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_range.mp hk
  simp [show k ≠ j by omega]

/-- A Laurent polynomial written at the denominator-spaced modes, with the
frequencies reindexed from (0) to (2K). -/
def jmLaurentOnCircle (q K : ℕ) (c : ℤ → ℂ) (φ : PhaseCircle) : ℂ :=
  ∑ j ∈ Finset.range (2*K+1), c ((j : ℤ)-(K : ℤ)) *
    fourier (((j : ℤ)-(K : ℤ))*(q : ℤ)) φ

private theorem jmFourier_mul (j : ℤ) (q : ℕ) (φ : PhaseCircle) :
    fourier (j*(q : ℤ)) φ = (fourier (q : ℤ) φ) ^ j := by
  rw [fourier_apply, fourier_apply, mul_smul, AddCircle.toCircle_zsmul, Circle.coe_zpow]

/-- The unit monomial shift does not change the pointwise modulus. -/
theorem jmLaurentOnCircle_norm_eq (q K : ℕ) (c : ℤ → ℂ) (φ : PhaseCircle) :
    ‖jmLaurentOnCircle q K c φ‖ =
      ‖(jmLaurentPolynomial K c).eval (fourier (q : ℤ) φ)‖ := by
  let z := fourier (q : ℤ) φ
  have hz : ‖z‖ = 1 := by simp [z]
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  have he : jmLaurentOnCircle q K c φ = z ^ (-(K : ℤ)) * (jmLaurentPolynomial K c).eval z := by
    simp only [jmLaurentOnCircle, jmLaurentPolynomial, eval_finsetSum, eval_monomial,
      Finset.mul_sum, jmFourier_mul]
    apply Finset.sum_congr rfl
    intro j _
    change c ((j : ℤ)-(K : ℤ)) * z ^ ((j : ℤ)-(K : ℤ)) = _
    rw [zpow_sub₀ hz₀, ← zpow_natCast z j, zpow_neg, div_eq_mul_inv]
    ring
  rw [he, norm_mul, norm_zpow, hz, one_zpow, one_mul]

/-- The (q)-fold phase map preserves Haar; the Laurent mean is the ordinary
unit-circle mean of the shifted polynomial. -/
theorem jmLaurentOnCircle_mean_eq (q K : ℕ) (hq : 0 < q) (c : ℤ → ℂ) :
    (∫ φ : PhaseCircle, log⁺ ‖jmLaurentOnCircle q K c φ‖ ∂μ₀) =
      jmPolynomialPositiveLogMean (jmLaurentPolynomial K c) := by
  simp_rw [jmLaurentOnCircle_norm_eq]
  exact fourier_nat_integral_circleAverage q hq
    (fun z => log⁺ ‖(jmLaurentPolynomial K c).eval z‖)
    (continuous_posLog.comp (jmLaurentPolynomial K c).continuous.norm).measurable

private theorem jm_posLog_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    log⁺ x - log⁺ y ≤ |x-y| := by
  by_cases hxy : x ≤ y
  · exact (sub_nonpos.mpr (posLog_le_posLog (by linarith) hxy)).trans (abs_nonneg _)
  have hxy' : y ≤ x := le_of_not_ge hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hxy'), posLog_eq_log_max_one hx, posLog_eq_log_max_one hy,
    ← log_div (by positivity) (by positivity)]
  have hd : 0 < max 1 y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (log_le_sub_one_of_pos (div_pos (by positivity) hd)).trans ?_
  have hm : max 1 x - max 1 y ≤ x-y := by
    by_cases h : x ≤ 1
    · rw [max_eq_left h, max_eq_left (hxy'.trans h)]
      linarith
    · rw [max_eq_right (le_of_not_ge h)]
      linarith [le_max_right 1 y]
  rw [show max 1 x / max 1 y - 1 = (max 1 x - max 1 y) / max 1 y by
    rw [sub_div, div_self hd.ne']]
  apply (div_le_iff₀ hd).mpr
  exact hm.trans (le_mul_of_one_le_right (sub_nonneg.mpr hxy') (le_max_left _ _))

/-- The positive logarithm of the modulus is 1-Lipschitz, including at zero. -/
theorem jm_abs_posLog_norm_sub_le (z w : ℂ) :
    |log⁺ ‖z‖ - log⁺ ‖w‖| ≤ ‖z-w‖ := by
  refine (abs_le.mpr ⟨?_, jm_posLog_sub_le (norm_nonneg z) (norm_nonneg w)⟩ :
    |log⁺ ‖z‖ - log⁺ ‖w‖| ≤ |‖z‖-‖w‖|).trans (abs_norm_sub_norm_le _ _)
  linarith [jm_posLog_sub_le (norm_nonneg w) (norm_nonneg z), abs_sub_comm ‖w‖ ‖z‖]

private theorem jm_mem_rationalFrequencyWindow_mul (q K : ℕ) (hq : 0 < q) (k : ℤ) :
    k*(q : ℤ) ∈ jmRationalFrequencyWindow q K ↔ -(K : ℤ) ≤ k ∧ k ≤ (K : ℤ) := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hq₁ : (1 : ℤ) ≤ q := by omega
  have hKq : 1 ≤ (K+1)*q := Nat.mul_pos (Nat.zero_lt_succ _) hq
  have hcast : (((K+1)*q-1 : ℕ) : ℤ) = ((K : ℤ)+1)*(q : ℤ)-1 := by
    rw [Int.ofNat_sub hKq]
    push_cast
    rfl
  simp only [jmRationalFrequencyWindow, Finset.mem_filter, frequencyWindow, Finset.mem_Icc,
    hcast, dvd_mul_left, and_true]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · by_contra! h
      have h' : k ≤ -((K : ℤ)+1) := by omega
      have hm := mul_le_mul_of_nonneg_right h' hq'.le
      rw [neg_mul] at hm
      omega
    · by_contra! h
      have h' : (K : ℤ)+1 ≤ k := by omega
      have hm := mul_le_mul_of_nonneg_right h' hq'.le
      omega
  · rintro ⟨hlo,hhi⟩
    have h₁ := mul_le_mul_of_nonneg_right hlo hq'.le
    have h₂ := mul_le_mul_of_nonneg_right hhi hq'.le
    rw [neg_mul] at h₁
    rw [add_mul, one_mul]
    constructor <;> omega

/-- Reindex exactly the retained modes, without inserting or discarding a
coefficient. -/
theorem jmLaurentOnCircle_eq_rational_sum (q K : ℕ) (hq : 0 < q)
    (d : ℤ → ℂ) (φ : PhaseCircle) :
    jmLaurentOnCircle q K (fun k => d (k*(q : ℤ))) φ =
      ∑ n ∈ jmRationalFrequencyWindow q K, d n * fourier n φ := by
  unfold jmLaurentOnCircle
  refine Finset.sum_bij (fun j _ => ((j : ℤ)-(K : ℤ))*(q : ℤ)) ?_ ?_ ?_ (by simp)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact (jm_mem_rationalFrequencyWindow_mul q K hq _).mpr ⟨by omega, by omega⟩
  · intro j _ l _ hjl
    have hq₀ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have h := mul_right_cancel₀ hq₀ hjl
    omega
  · intro n hn
    have hn' : (q : ℤ) ∣ n := (Finset.mem_filter.mp hn).2
    obtain ⟨k,rfl⟩ := hn'
    rw [mul_comm (q : ℤ) k] at hn ⊢
    obtain ⟨hlo,hhi⟩ := (jm_mem_rationalFrequencyWindow_mul q K hq k).mp hn
    refine ⟨(k+(K : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    congr 1
    omega

/-- Integrating the logarithm of the modulus cannot increase a uniform
truncation error, because the logarithm is clipped at zero. -/
theorem jm_posLog_norm_mean_close {f g : PhaseCircle → ℂ} {ε : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ φ, ‖f φ-g φ‖ ≤ ε) :
    |(∫ φ : PhaseCircle, log⁺ ‖f φ‖ ∂μ₀) -
      (∫ φ : PhaseCircle, log⁺ ‖g φ‖ ∂μ₀)| ≤ ε := by
  have hfi : Integrable (fun φ => log⁺ ‖f φ‖) μ₀ :=
    (continuous_posLog.comp hf.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (fun φ => log⁺ ‖g φ‖) μ₀ :=
    (continuous_posLog.comp hg.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hfi hgi]
  simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ₀)
      (f := fun φ => log⁺ ‖f φ‖ - log⁺ ‖g φ‖) (C := ε)
      (Eventually.of_forall fun φ => by
        rw [Real.norm_eq_abs]
        exact (jm_abs_posLog_norm_sub_le (f φ) (g φ)).trans (h φ)))

/-- The affine envelope for the scaled log mean. The coefficient at mode
(kq) contributes an affine function with slope (-k) in radians. Zero
coefficients contribute the constant zero and do not introduce spurious slopes. -/
def jmLaurentAffineEnvelope (q K : ℕ) (c : ℤ → ℂ) (y : ℝ) : ℝ :=
  (Finset.range (2*K+1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fun j =>
    let k := (j : ℤ)-(K : ℤ)
    if c k = 0 then 0 else max 0 (log ‖c k‖ / (q : ℝ) - (k : ℝ)*y)

/-- The shift weights used by the strip truncation. -/
def jmLaurentShiftCoeff (q : ℕ) (c : ℤ → ℂ) (y : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-((k*(q : ℤ) : ℤ) : ℂ) * y) * c k

theorem jmLaurentAffineEnvelope_eq_polynomial (q K : ℕ) (hq : 0 < q)
    (c : ℤ → ℂ) (y : ℝ) :
    jmLaurentAffineEnvelope q K c y =
      jmPolynomialEnvelope (jmLaurentPolynomial K (jmLaurentShiftCoeff q c y)) (2*K) / (q : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hterm (j : ℕ) (hj : j ∈ Finset.range (2*K+1)) :
      (let k := (j : ℤ)-(K : ℤ)
       if c k = 0 then 0 else max 0 (log ‖c k‖ / (q : ℝ) - (k : ℝ)*y)) =
      log⁺ ‖(jmLaurentPolynomial K (jmLaurentShiftCoeff q c y)).coeff j‖ / (q : ℝ) := by
    rw [jmLaurentPolynomial_coeff K _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    let k := (j : ℤ)-(K : ℤ)
    change (if c k = 0 then 0 else max 0 (log ‖c k‖ / (q : ℝ) - (k : ℝ)*y)) =
      log⁺ ‖jmLaurentShiftCoeff q c y k‖ / (q : ℝ)
    by_cases hk : c k = 0
    · simp [jmLaurentShiftCoeff, hk]
    · rw [ite_eq_right hk, jmLaurentShiftCoeff, norm_mul, Complex.norm_exp, posLog_apply,
        log_mul (exp_ne_zero _) (norm_ne_zero_iff.mpr hk), log_exp]
      have hre : (-((k*(q : ℤ) : ℤ) : ℂ) * (y : ℂ)).re = -(k : ℝ)*(q : ℝ)*y := by
        push_cast
        simp [Complex.mul_re]
      rw [hre, ← max_div_div_right hq'.le, zero_div]
      congr 1
      field_simp
      ring
  unfold jmLaurentAffineEnvelope jmPolynomialEnvelope
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    rw [hterm j hj]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup' (fun k => log⁺ ‖(jmLaurentPolynomial K (jmLaurentShiftCoeff q c y)).coeff k‖) hj) hq'.le
  · apply (div_le_iff₀ hq').mpr
    apply Finset.sup'_le
    intro j hj
    apply (div_le_iff₀ hq').mp
    rw [← hterm j hj]
    exact Finset.le_sup' (fun j : ℕ => let k := (j : ℤ)-(K : ℤ)
      if c k = 0 then 0 else max 0 (log ‖c k‖ / (q : ℝ) - (k : ℝ)*y)) hj

/-- Quantitative Avila envelope comparison from a pointwise truncation error.
The only inputs are continuity and the error from the rational truncation;
the constants depend on the cutoff, not on the denominator or the coefficients. -/
theorem jmLaurentAffineEnvelope_approx {f : PhaseCircle → ℂ} {ε : ℝ}
    (hf : Continuous f) (q K : ℕ) (hq : 0 < q) (c : ℤ → ℂ) (y : ℝ)
    (happrox : ∀ φ, ‖f φ - jmLaurentOnCircle q K (jmLaurentShiftCoeff q c y) φ‖ ≤ ε) :
    let m := (∫ φ : PhaseCircle, log⁺ ‖f φ‖ ∂μ₀) / (q : ℝ)
    let E := jmLaurentAffineEnvelope q K c y
    E ≤ m + (ε + (2*K : ℝ)*log 2) / (q : ℝ) ∧
      m ≤ E + (ε + log ((2*K : ℝ)+1)) / (q : ℝ) := by
  let g := jmLaurentOnCircle q K (jmLaurentShiftCoeff q c y)
  let P := jmLaurentPolynomial K (jmLaurentShiftCoeff q c y)
  have hg : Continuous g := by
    unfold g jmLaurentOnCircle
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (fourier _).continuous)
  have hclose := jm_posLog_norm_mean_close hf hg happrox
  change |(∫ φ : PhaseCircle, log⁺ ‖f φ‖ ∂μ₀) -
    (∫ φ : PhaseCircle, log⁺ ‖jmLaurentOnCircle q K (jmLaurentShiftCoeff q c y) φ‖ ∂μ₀)| ≤ ε at hclose
  rw [jmLaurentOnCircle_mean_eq q K hq] at hclose
  have hpow := jmLaurentPolynomial_natDegree_le K (jmLaurentShiftCoeff q c y)
  have h₁ := jmPolynomialEnvelope_le_mean_add_degree P hpow
  have h₂ := jmPolynomialMean_le_envelope_add_log_degree P hpow
  dsimp only
  -- Both comparisons are divided by the positive period length.
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [jmLaurentAffineEnvelope_eq_polynomial q K hq, ← add_div, ← add_div]
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h₁ h₂
  change |(∫ φ : PhaseCircle, log⁺ ‖f φ‖ ∂μ₀) - jmPolynomialPositiveLogMean P| ≤ ε at hclose
  constructor <;> apply div_le_div_of_nonneg_right _ hq'.le
  · linarith [(abs_le.mp hclose).1]
  · linarith [(abs_le.mp hclose).2]

/-- A fixed finite set of integer slopes approximates the scaled log-positive
trace mean, uniformly on the thinner strip and along all reduced rationals. -/
theorem jm_analytic_rational_trace_affine_approx {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Ac : JacobiCocycle} {a b B ρ : ℝ} (hb : b < a) (hb₀ : 0 ≤ b) (hρ : 0 < ρ)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a})
    (hper : Function.Periodic A (PhasePeriod : ℂ))
    (hB : ∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ B)
    (hreal : ∀ x : ℝ, Ac x = A x) :
    ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      Int.gcd (q : ℤ) p = 1 → ∀ (y : ℝ), |y| ≤ b →
      ∃ f : PhaseCircle → ℂ,
      (∀ x : ℝ, f x = jmAnalyticPeriodTrace A p q ((x : ℂ) + (y : ℂ) * Complex.I)) ∧
      let c := fun k : ℤ => fourierCoeff (fun φ => Matrix.trace (jacobiCocycleProduct Ac
        (longitudinalRotation (rationalFlux p q) 1) q φ)) (k * (q : ℤ))
      let m := (∫ φ : PhaseCircle, log⁺ ‖f φ‖ ∂μ₀) / (q : ℝ)
      let E := jmLaurentAffineEnvelope q K c y
      E ≤ m + (C*ρ^q + (2*K : ℝ)*log 2) / (q : ℝ) ∧
        m ≤ E + (C*ρ^q + log ((2*K : ℝ)+1)) / (q : ℝ) := by
  obtain ⟨K,C,hC,happrox⟩ := jm_analytic_rational_trace_truncation_exp hb hb₀ hρ hA hper hB hreal
  refine ⟨K,C,hC,?_⟩
  intro p q hq hpq y hy
  let ω := PhasePeriod * rationalFlux p q
  let P (z : ℂ) := analyticDetOrbitProduct A (fun n => z + ((n : ℝ) * ω : ℝ)) q
  have hB₀ := (norm_nonneg (A 0 0 0)).trans (hB 0 (by simpa using hb₀.trans hb.le) 0 0)
  have hentry := analytic_orbitProduct_entry_data hA hper hB hB₀ ω q
  let F := jmAnalyticPeriodTrace A p q
  have hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ a} := by
    change DifferentiableOn ℂ (fun z => ∑ i : Fin 2, P z i i) _
    exact DifferentiableOn.fun_sum (fun i _ => (hentry i i).1)
  have hFper : Function.Periodic F (PhasePeriod : ℂ) := by
    intro z
    change (∑ i : Fin 2, P (z + (PhasePeriod : ℂ)) i i) = ∑ i : Fin 2, P z i i
    exact Finset.sum_congr rfl (fun i _ => (hentry i i).2.1 z)
  have hfper : Function.Periodic (fun x : ℝ => F ((x : ℂ) + (y : ℂ)*Complex.I)) PhasePeriod := by
    intro x
    change F ((↑(x + PhasePeriod) : ℂ) + (y : ℂ)*Complex.I) = F ((x : ℂ) + (y : ℂ)*Complex.I)
    rw [Complex.ofReal_add, add_right_comm, hFper]
  let f : PhaseCircle → ℂ := hfper.lift
  have hf (x : ℝ) : f x = F ((x : ℂ) + (y : ℂ)*Complex.I) := Function.Periodic.lift_coe hfper x
  have hcR : Continuous (fun x : ℝ => F ((x : ℂ) + (y : ℂ)*Complex.I)) := by
    apply continuousOn_univ.mp
    apply hF.continuousOn.comp
    · fun_prop
    · intro x _
      change |((x : ℂ) + (y : ℂ)*Complex.I).im| ≤ a
      simpa [Complex.mul_im] using hy.trans hb.le
  have hc : Continuous f := isQuotientMap_quotient_mk'.continuous_iff.mpr (by
    change Continuous (fun x : ℝ => f x)
    simpa only [hf] using hcR)
  refine ⟨f, hf, ?_⟩
  apply jmLaurentAffineEnvelope_approx hc q K hq
  intro φ
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [hf]
  let d (n : ℤ) := Complex.exp (-(n : ℂ)*(y : ℂ)) *
    fourierCoeff (fun φ => Matrix.trace (jacobiCocycleProduct Ac
      (longitudinalRotation (rationalFlux p q) 1) q φ)) n
  change ‖F ((x : ℂ) + (y : ℂ)*Complex.I) -
    jmLaurentOnCircle q K (fun k => d (k*(q : ℤ))) (x : PhaseCircle)‖ ≤ C*ρ^q
  rw [jmLaurentOnCircle_eq_rational_sum q K hq d]
  exact happrox p q hq hpq x y hy

end ExtendedHarper
