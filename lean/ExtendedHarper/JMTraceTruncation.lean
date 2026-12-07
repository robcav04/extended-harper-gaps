import ExtendedHarper.AnalyticFourierApprox
import ExtendedHarper.JMPeriodTrace

/-! Rational trace truncation on a thinner strip, as in Avila §2 (10)–(11).
The cutoff keeps only denominator multiples, and is fixed in the rescaled
frequency index even when the denominator tends to infinity. -/

noncomputable section

namespace ExtendedHarper
open MeasureTheory Set
local instance : Fact (0 < PhasePeriod) := phasePeriod_pos

private theorem jm_fourier_coe (n : ℤ) (x : ℝ) :
    fourier n (x : PhaseCircle) = Complex.exp ((n : ℂ) * Complex.I * x) := by
  rw [fourier_coe_apply]
  congr 1
  simp only [PhasePeriod, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Horizontal translation in the strip multiplies Fourier coefficients
by the corresponding real exponential. -/
theorem jm_fourierCoeff_horizontal_shift {F : ℂ → ℂ} {f g : PhaseCircle → ℂ} (y : ℝ)
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ |y|})
    (hper : Function.Periodic F (PhasePeriod : ℂ))
    (hf : ∀ x : ℝ, f x = F x) (hg : ∀ x : ℝ, g x = F ((x : ℂ) + (y : ℂ) * Complex.I))
    (n : ℤ) :
    fourierCoeff g n = Complex.exp (-(n : ℂ) * y) * fourierCoeff f n := by
  let G (z : ℂ) := Complex.exp (-(n : ℂ) * Complex.I * z) * F z
  have hG : DifferentiableOn ℂ G {z : ℂ | |z.im| ≤ |y|} := by
    exact (show Differentiable ℂ (fun z : ℂ => Complex.exp (-(n : ℂ) * Complex.I * z)) by
      fun_prop).differentiableOn.mul hF
  have hpG : Function.Periodic G (PhasePeriod : ℂ) := by
    intro z
    dsimp only [G]
    rw [hper z, mul_add, Complex.exp_add]
    have he : Complex.exp (-(n : ℂ) * Complex.I * (PhasePeriod : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I (-n) using 2
      simp only [Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, PhasePeriod]
      ring
    rw [he, mul_one]
  have hshift := analytic_periodIntegral_shift hG hpG
  have h0 (x : ℝ) : fourier (-n) (x : PhaseCircle) • f x = G x := by
    rw [jm_fourier_coe, Int.cast_neg, hf, smul_eq_mul]
  have hy (x : ℝ) : fourier (-n) (x : PhaseCircle) • g x =
      Complex.exp (-(n : ℂ) * y) * G ((x : ℂ) + (y : ℂ) * Complex.I) := by
    simp only [G, jm_fourier_coe, hg, smul_eq_mul, Int.cast_neg, ← mul_assoc, ← Complex.exp_add]
    have he : -(n : ℂ) * Complex.I * x =
        -(n : ℂ) * y + -(n : ℂ) * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) := by
      symm
      calc
        _ = -(n : ℂ) * Complex.I * x + (-(n : ℂ) * y) * (1 + Complex.I^2) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [he]
  rw [fourierCoeff_eq_intervalIntegral g n 0, fourierCoeff_eq_intervalIntegral f n 0, zero_add]
  simp_rw [h0, hy, intervalIntegral.integral_const_mul, ← hshift]
  exact smul_comm (1 / PhasePeriod : ℝ) (Complex.exp (-(n : ℂ) * y)) _

/-- Frequencies through the last admissible multiple in the cutoff window. -/
def jmRationalFrequencyWindow (q K : ℕ) : Finset ℤ :=
  (frequencyWindow ((K+1)*q-1)).filter ((q : ℤ) ∣ ·)

/-- The primitive-period support restriction removes all non-multiples of the
denominator from the truncated Fourier sum on any shifted horizontal line. -/
theorem jm_strip_rational_fourierTruncation {F : ℂ → ℂ} {f : PhaseCircle → ℂ}
    {a b M : ℝ} (hb : b < a)
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ a})
    (hper : Function.Periodic F (PhasePeriod : ℂ))
    (hf : ∀ x : ℝ, f x = F x)
    (hbound : ∀ z : ℂ, |z.im| ≤ a → ‖F z‖ ≤ M)
    {q : ℕ} (hq : 0 < q)
    (hqf : Function.Periodic f (↑(PhasePeriod / (q : ℝ)) : PhaseCircle))
    (K : ℕ) (x y : ℝ) (hy : |y| ≤ b) :
    ‖F ((x : ℂ) + (y : ℂ) * Complex.I) -
      ∑ n ∈ jmRationalFrequencyWindow q K,
        (Complex.exp (-(n : ℂ) * y) * fourierCoeff f n) * fourier n (x : PhaseCircle)‖ ≤
      2 * M * Real.exp (-(a-b)) ^ ((K+1)*q) / (1-Real.exp (-(a-b))) := by
  let Fy (z : ℂ) := F (z + (y : ℂ) * Complex.I)
  have hmaps : MapsTo (fun z : ℂ => z + (y : ℂ) * Complex.I) {z : ℂ | |z.im| ≤ a-b}
      {z : ℂ | |z.im| ≤ a} := by
    intro z hz
    change |z.im| ≤ a-b at hz
    change |(z + (y : ℂ) * Complex.I).im| ≤ a
    rw [show (z + (y : ℂ) * Complex.I).im = z.im + y by simp [Complex.mul_im]]
    exact (abs_add_le _ _).trans (by linarith)
  have hFy : DifferentiableOn ℂ Fy {z : ℂ | |z.im| ≤ a-b} :=
    hF.comp (by fun_prop) hmaps
  have hpery : Function.Periodic Fy (PhasePeriod : ℂ) := by
    intro z
    dsimp only [Fy]
    rw [add_right_comm, hper]
  have hFr : Function.Periodic (fun x : ℝ => Fy x) PhasePeriod := by
    intro t
    change Fy ((↑(t + PhasePeriod)) : ℂ) = Fy t
    rw [Complex.ofReal_add, hpery]
  let g : PhaseCircle → ℂ := hFr.lift
  have hg (t : ℝ) : g t = Fy t := Function.Periodic.lift_coe hFr t
  have hcR : Continuous (fun t : ℝ => Fy t) :=
    continuousOn_univ.mp (hFy.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (show MapsTo (fun t : ℝ => (t : ℂ)) univ {z : ℂ | |z.im| ≤ a-b} by
        intro t _
        simpa using (sub_pos.mpr hb).le))
  have hc : Continuous g := isQuotientMap_quotient_mk'.continuous_iff.mpr (by
    change Continuous (fun t : ℝ => g t)
    simpa only [hg] using hcR)
  let gc : C(PhaseCircle, ℂ) := ⟨g, hc⟩
  have hshift := jm_fourierCoeff_horizontal_shift y (f := f) (g := g)
    (hF.mono (fun z hz => (show |z.im| ≤ |y| from hz).trans (hy.trans hb.le))) hper hf hg
  have hboundy (z : ℂ) (hz : |z.im| ≤ a-b) : ‖Fy z‖ ≤ M := hbound _ (hmaps hz)
  have h := strip_holomorphic_fourierTruncation_bound (f := gc) (sub_pos.mpr hb)
    hFy hpery hg hboundy ((K+1)*q-1) (x : PhaseCircle)
  have hs : ((K+1)*q-1)+1 = (K+1)*q := by
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (Nat.zero_lt_succ K) hq))
  have hcut : fourierTruncation gc (frequencyWindow ((K+1)*q-1)) (x : PhaseCircle) =
      ∑ n ∈ jmRationalFrequencyWindow q K,
        (Complex.exp (-(n : ℂ) * y) * fourierCoeff f n) * fourier n (x : PhaseCircle) := by
    change (∑ n ∈ frequencyWindow ((K+1)*q-1), fourierCoeff g n * fourier n (x : PhaseCircle)) = _
    simp only [hshift, jmRationalFrequencyWindow, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : (q : ℤ) ∣ n
    · simp [hn]
    · simp [hn, fourierCoeff_eq_zero_of_primitive_period hq hqf hn]
  rw [hcut, hs] at h
  change ‖g (x : PhaseCircle) - _‖ ≤ _ at h
  simpa only [hg, Fy] using h

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Rational (q)-step trace on the complex strip. -/
def jmAnalyticPeriodTrace (A : ℂ → M₂) (p : ℤ) (q : ℕ) (z : ℂ) : ℂ :=
  Matrix.trace (analyticDetOrbitProduct A
    (fun n : ℕ => z + ((n : ℝ) * (PhasePeriod * rationalFlux p q) : ℝ)) q)

private theorem jmAnalyticPeriodTrace_real {A : ℂ → M₂} {Ac : JacobiCocycle}
    (hreal : ∀ x : ℝ, Ac x = A x) (p : ℤ) (q : ℕ) (x : ℝ) :
    Matrix.trace (jacobiCocycleProduct Ac (longitudinalRotation (rationalFlux p q) 1) q
      (x : PhaseCircle)) = jmAnalyticPeriodTrace A p q x := by
  unfold jmAnalyticPeriodTrace
  rw [jacobiCocycleProduct_eq_analyticDetOrbitProduct]
  congr 1
  have hphase (n : ℕ) : (x : PhaseCircle) +
      n • longitudinalRotation (rationalFlux p q) 1 =
      (↑(x + (n : ℝ) * (PhasePeriod * rationalFlux p q)) : PhaseCircle) := by
    unfold longitudinalRotation
    rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add]
    simp [PhasePeriod, nsmul_eq_mul]
  have hprod (m : ℕ) :
      analyticDetOrbitProduct Ac (fun j => (x : PhaseCircle) +
        j • longitudinalRotation (rationalFlux p q) 1) m =
      analyticDetOrbitProduct A
        (fun n : ℕ => (x : ℂ) + ((n : ℝ) * (PhasePeriod * rationalFlux p q) : ℝ)) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [analyticDetOrbitProduct, analyticDetOrbitProduct, ih]
      rw [hphase, hreal, Complex.ofReal_add]
  exact hprod q

/-- In Avila's strip argument, a fixed number of the denominator-spaced trace
modes suffices for an error (C ρ^q) with any prescribed positive geometric
rate (ρ). The cutoff and constant are uniform in the reduced rational. -/
theorem jm_analytic_rational_trace_truncation_exp {A : ℂ → M₂} {Ac : JacobiCocycle}
    {a b B ρ : ℝ} (hb : b < a) (hb₀ : 0 ≤ b) (hρ : 0 < ρ)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a})
    (hper : Function.Periodic A (PhasePeriod : ℂ))
    (hB : ∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ B)
    (hreal : ∀ x : ℝ, Ac x = A x) :
    ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      Int.gcd (q : ℤ) p = 1 → ∀ (x y : ℝ), |y| ≤ b →
      let f := fun φ => Matrix.trace (jacobiCocycleProduct Ac
        (longitudinalRotation (rationalFlux p q) 1) q φ)
      ‖jmAnalyticPeriodTrace A p q ((x : ℂ) + (y : ℂ) * Complex.I) -
        ∑ n ∈ jmRationalFrequencyWindow q K,
          (Complex.exp (-(n : ℂ) * y) * fourierCoeff f n) * fourier n (x : PhaseCircle)‖ ≤
        C * ρ^q := by
  let r := Real.exp (-(a-b))
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr hb))
  have hB₀ := (norm_nonneg (A 0 0 0)).trans (hB 0 (by simpa using hb₀.trans hb.le) 0 0)
  let D := max (2*B) 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hρ hD) hr₁
  have hDK : D * r^(K+1) ≤ ρ := by
    calc
      _ = D * r^K * r := by rw [pow_succ, mul_assoc]
      _ ≤ D * r^K := mul_le_of_le_one_right (by positivity) hr₁.le
      _ ≤ ρ := by
        rw [mul_comm]
        exact ((lt_div_iff₀ hD).mp hK).le
  let C := 4/(1-r)
  have hC : 0 < C := div_pos (by norm_num) (sub_pos.mpr hr₁)
  refine ⟨K, C, hC, ?_⟩
  intro p q hq hpq x y hy
  let ω := PhasePeriod * rationalFlux p q
  let P (z : ℂ) := analyticDetOrbitProduct A (fun n => z + ((n : ℝ) * ω : ℝ)) q
  have hentry := analytic_orbitProduct_entry_data hA hper hB hB₀ ω q
  have hF : DifferentiableOn ℂ (jmAnalyticPeriodTrace A p q) {z : ℂ | |z.im| ≤ a} := by
    change DifferentiableOn ℂ (fun z => ∑ i : Fin 2, P z i i) _
    exact DifferentiableOn.fun_sum (fun i _ => (hentry i i).1)
  have hFper : Function.Periodic (jmAnalyticPeriodTrace A p q) (PhasePeriod : ℂ) := by
    intro z
    change (∑ i : Fin 2, P (z + (PhasePeriod : ℂ)) i i) = ∑ i : Fin 2, P z i i
    exact Finset.sum_congr rfl (fun i _ => (hentry i i).2.1 z)
  have hFbound (z : ℂ) (hz : |z.im| ≤ a) : ‖jmAnalyticPeriodTrace A p q z‖ ≤ 2*(2*B)^q := by
    change ‖∑ i : Fin 2, P z i i‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ : Fin 2 => (2*B)^q) fun i _ => (hentry i i).2.2 z hz).trans_eq ?_)
    simp [nsmul_eq_mul]
  have h := jm_strip_rational_fourierTruncation hb hF hFper
    (jmAnalyticPeriodTrace_real hreal p q) hFbound hq
    (jacobiCocycleProduct_rational_trace_periodic Ac p q hq hpq) K x y hy
  refine h.trans ?_
  change 2 * (2 * (2*B)^q) * r^((K+1)*q) / (1-r) ≤ C * ρ^q
  calc
    _ = C * ((2*B) * r^(K+1))^q := by dsimp only [C]; rw [pow_mul, mul_pow]; ring
    _ ≤ C * (D * r^(K+1))^q := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _)
      hC.le
    _ ≤ C * ρ^q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDK _) hC.le

end ExtendedHarper
