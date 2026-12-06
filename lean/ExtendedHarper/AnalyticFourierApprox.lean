import ExtendedHarper.OrbitFourierTail
import Mathlib.Analysis.Complex.CauchyIntegral
import ExtendedHarper.AnalyticDetSquareRootCocycle

/-! Quantitative trigonometric approximation of periodic analytic functions. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter
local instance : Fact (0 < PhasePeriod) := phasePeriod_pos

private lemma mem_analytic_frequencyWindow (K : ℕ) (m : ℤ) :
    m ∈ frequencyWindow K ↔ m.natAbs ≤ K := by
  simp only [frequencyWindow, Finset.mem_Icc]
  obtain ⟨j,rfl | rfl⟩ := m.eq_nat_or_neg <;> simp

private theorem geometric_tail_int {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (K : ℕ) :
    Summable (fun m : ℤ => if m ∈ frequencyWindow K then 0 else r ^ m.natAbs) ∧
    (∑' m : ℤ, if m ∈ frequencyWindow K then 0 else r ^ m.natAbs) =
      2 * r ^ (K+1) / (1-r) := by
  let a (n : ℕ) : ℝ := if n ≤ K then 0 else r ^ n
  let g (m : ℤ) : ℝ := a m.natAbs
  have hgeo := summable_geometric_of_lt_one hr hr'
  have ha : Summable a := Summable.of_nonneg_of_le
    (fun n => by unfold a; split <;> positivity)
    (fun n => by unfold a; split <;> simp [pow_nonneg hr]) hgeo
  have hg : Summable g := summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa [g] using ha, by simpa [g] using ha⟩
  have heven : g.Even := fun m => by simp [g]
  have hzero : g 0 = 0 := by simp [g, a]
  have hshift (j : ℕ) : a (j+(K+1)) = r^(K+1)*r^j := by
    change (if j+(K+1) ≤ K then 0 else r ^ (j+(K+1))) = _
    rw [ite_eq_right (by omega), pow_add, mul_comm]
  have hSum : (∑' j : ℕ, a j) = r^(K+1)/(1-r) := by
    rw [← ha.sum_add_tsum_nat_add (K+1)]
    simp only [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr hr', ← div_eq_mul_inv]
    have hinit : (∑ j ∈ Finset.range (K+1), a j) = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        have h : j ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        simp [a,h])
    rw [hinit,zero_add]
  have hP : (∑' j : ℕ+, g (j : ℕ)) = ∑' j : ℕ, a j := by
    simpa only [g,Int.natAbs_natCast,a] using
      (tsum_pnat_eq_tsum_of_eq_zero (f := a) (by simp [a]))
  simp only [mem_analytic_frequencyWindow]
  refine ⟨hg, ?_⟩
  change (∑' m : ℤ, g m) = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hg,hzero,zero_add,hP,hSum]
  rw [two_nsmul, ← two_mul]
  ring

/-- Geometric coefficient decay gives a uniform sup-norm error with an explicit
constant, in contrast to the Parseval exceptional-set bound for merely subharmonic
data. This estimate applies to every phase, including rational-frequency orbits. -/
theorem analytic_fourierTruncation_uniform_bound {f : C(PhaseCircle, ℂ)}
    {r M : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (_hM : 0 ≤ M)
    (hDecay : ∀ m : ℤ, ‖fourierCoeff f m‖ ≤ M * r ^ m.natAbs)
    (K : ℕ) (p : PhaseCircle) :
    ‖f p - fourierTruncation f (frequencyWindow K) p‖ ≤ 2 * M * r ^ (K+1) / (1-r) := by
  have hsGeo : Summable (fun m : ℤ => r^m.natAbs) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using summable_geometric_of_lt_one hr hr',
       by simpa using summable_geometric_of_lt_one hr hr'⟩
  have hsCoeff : Summable (fun m => ‖fourierCoeff f m‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) hDecay (hsGeo.mul_left M)
  let b (m : ℤ) : ℂ := fourierCoeff f m * fourier m p
  have hbNorm (m : ℤ) : ‖b m‖ = ‖fourierCoeff f m‖ := by
    simp [b]
  have hb := (has_pointwise_sum_fourier_series_of_summable hsCoeff.of_norm p)
  have hb' : HasSum b (f p) := by simpa only [smul_eq_mul] using hb
  let S := frequencyWindow K
  let c (m : ℤ) : ℂ := if m ∈ S then 0 else b m
  have hcNorm (m : ℤ) : ‖c m‖ = if m ∈ S then 0 else ‖fourierCoeff f m‖ := by
    by_cases hm : m ∈ S <;> simp [c, hm, hbNorm]
  obtain ⟨hsTail, hTail⟩ := geometric_tail_int hr hr' K
  have hLE (m : ℤ) : ‖c m‖ ≤ M * (if m ∈ S then 0 else r^m.natAbs) := by
    rw [hcNorm]
    by_cases hm : m ∈ S <;> simp [hm, hDecay]
  have hcSum := Summable.of_nonneg_of_le (fun m => norm_nonneg (c m)) hLE (hsTail.mul_left M)
  have hsplit : (∑' m, c m) = f p - fourierTruncation f S p := by
    rw [← hb'.tsum_eq]
    exact (hb'.summable.sum_add_tsum_subtype_compl S).symm ▸ by
      change (∑' m, c m) = (∑ x ∈ S, b x) + (∑' x : {x // x ∉ S}, b x) - (∑ x ∈ S, b x)
      rw [add_sub_cancel_left]
      refine (tsum_congr ?_).trans (tsum_subtype (s := {m : ℤ | m ∉ S}) (f := b)).symm
      intro m
      by_cases hm : m ∈ S <;> simp [c, Set.indicator, hm]
  rw [← hsplit]
  refine (norm_tsum_le_tsum_norm hcSum).trans ((hcSum.tsum_le_tsum hLE (hsTail.mul_left M)).trans_eq ?_)
  rw [tsum_mul_left, hTail]
  ring

/-- Horizontal contour shifts preserve a period integral when the vertical sides
cancel. Either sign of the shift is allowed. -/
theorem analytic_periodIntegral_shift {F : ℂ → ℂ} {d : ℝ}
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ |d|})
    (hper : Function.Periodic F (PhasePeriod : ℂ)) :
    (∫ x : ℝ in 0..PhasePeriod, F (x : ℂ)) =
      ∫ x : ℝ in 0..PhasePeriod, F ((x : ℂ) + (d : ℂ) * Complex.I) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F 0
    ((PhasePeriod : ℂ) + (d : ℂ) * Complex.I) (hF.mono ?_)
  · simp only [Complex.zero_re, Complex.zero_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add,
      Complex.ofReal_zero] at h
    have hv (y : ℝ) : F ((PhasePeriod : ℂ) + (y : ℂ) * Complex.I) = F ((y : ℂ) * Complex.I) := by
      rw [add_comm]
      exact hper _
    simp_rw [hv] at h
    rw [add_sub_cancel_right] at h
    exact sub_eq_zero.mp h
  · intro z hz
    have hi := hz.2
    change z.im ∈ Set.uIcc (0 : ℂ).im (((PhasePeriod : ℂ) + (d : ℂ) * Complex.I)).im at hi
    simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at hi
    simp only [Set.uIcc, Set.mem_Icc] at hi
    exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le d)).trans hi.1,
      hi.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

/-- A bounded holomorphic extension to a strip gives geometric decay of the
ordinary phase Fourier coefficients. The phase period is (2\pi). -/
theorem strip_holomorphic_fourierCoeff_bound {f : PhaseCircle → ℂ} {F : ℂ → ℂ}
    {a M : ℝ} (ha : 0 ≤ a)
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ a})
    (hper : Function.Periodic F (PhasePeriod : ℂ))
    (hreal : ∀ x : ℝ, f x = F x)
    (hbound : ∀ z : ℂ, |z.im| ≤ a → ‖F z‖ ≤ M) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ M * Real.exp (-a) ^ n.natAbs := by
  let d := if 0 ≤ n then -a else a
  have hd : |d| = a := by simp only [d]; split <;> simp [abs_of_nonneg ha]
  have hn : (n : ℝ) * d = -a * (n.natAbs : ℝ) := by
    simp only [d]
    obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp
      ring
    · by_cases hj : j = 0
      · simp [hj]
      · have hneg : -(j : ℤ) < 0 := by omega
        rw [ite_eq_right (not_le.mpr hneg)]
        simp
        ring
  let G (z : ℂ) := Complex.exp ((-(n : ℂ)) * Complex.I * z) * F z
  have hG : DifferentiableOn ℂ G {z : ℂ | |z.im| ≤ |d|} := by
    rw [hd]
    exact (show Differentiable ℂ (fun z : ℂ => Complex.exp ((-(n : ℂ)) * Complex.I * z)) by fun_prop).differentiableOn.mul hF
  have hpG : Function.Periodic G (PhasePeriod : ℂ) := by
    intro z
    dsimp only [G]
    rw [hper z, mul_add, Complex.exp_add]
    have he : Complex.exp (-(n : ℂ) * Complex.I * (PhasePeriod : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I (-n) using 2
      simp only [Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, PhasePeriod]
      ring
    rw [he, mul_one]
  have hcoeff : fourierCoeff f n = (1 / PhasePeriod) •
      (∫ x : ℝ in 0..PhasePeriod, G ((x : ℂ) + (d : ℂ) * Complex.I)) := by
    rw [← analytic_periodIntegral_shift hG hpG, fourierCoeff_eq_intervalIntegral f n 0, zero_add]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    simp only [fourier_coe_apply, Int.cast_neg, smul_eq_mul, hreal, G]
    congr 2
    change 2 * (Real.pi : ℂ) * Complex.I * (-(n : ℂ)) * (x : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = _
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have hGnorm (x : ℝ) : ‖G ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      M * Real.exp (-a) ^ n.natAbs := by
    let z := (x : ℂ) + (d : ℂ) * Complex.I
    have hz : z.im = d := by simp [z, Complex.mul_im, Complex.add_im]
    have hzr : z.re = x := by simp [z, Complex.mul_re, Complex.add_re]
    have hnr : (n : ℂ).re = (n : ℝ) := by simp
    have hni : (n : ℂ).im = 0 := by simp
    have he : (-(n : ℂ) * Complex.I * z).re = (n : ℝ) * d := by
      simp [Complex.mul_re, Complex.mul_im, hnr, hni, hz, hzr]
    change ‖Complex.exp (-(n : ℂ) * Complex.I * z) * F z‖ ≤ _
    rw [norm_mul, Complex.norm_exp, he, hn, mul_comm (-a), Real.exp_nat_mul]
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left (hbound z (by rw [hz, hd])) (pow_nonneg (Real.exp_pos _).le n.natAbs)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := PhasePeriod) (fun x _ => hGnorm x)
  rw [hcoeff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr phasePeriod_pos.out.le)]
  refine (mul_le_mul_of_nonneg_left hi (one_div_nonneg.mpr phasePeriod_pos.out.le)).trans_eq ?_
  rw [sub_zero, abs_of_pos phasePeriod_pos.out]
  field_simp [phasePeriod_pos.out.ne']

/-- Uniform exponential approximation of the real phase data of any bounded
holomorphic (2\pi)-periodic strip function, with cutoff `K`. -/
theorem strip_holomorphic_fourierTruncation_bound {f : C(PhaseCircle, ℂ)} {F : ℂ → ℂ}
    {a M : ℝ} (ha : 0 < a)
    (hF : DifferentiableOn ℂ F {z : ℂ | |z.im| ≤ a})
    (hper : Function.Periodic F (PhasePeriod : ℂ))
    (hreal : ∀ x : ℝ, f x = F x)
    (hbound : ∀ z : ℂ, |z.im| ≤ a → ‖F z‖ ≤ M)
    (K : ℕ) (p : PhaseCircle) :
    ‖f p - fourierTruncation f (frequencyWindow K) p‖ ≤
      2 * M * (Real.exp (-a)) ^ (K+1) / (1 - Real.exp (-a)) := by
  have hM := (norm_nonneg (F 0)).trans (hbound 0 (by simpa using ha.le))
  refine analytic_fourierTruncation_uniform_bound (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)) hM ?_ K p
  exact strip_holomorphic_fourierCoeff_bound ha.le hF hper hreal hbound

#print axioms strip_holomorphic_fourierTruncation_bound

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Finite products of a periodic holomorphic matrix cocycle stay in the same
strip. A uniform entry bound `B` gives the entry growth bound `(2 * B)^N`.
Here the translation frequency is arbitrary, without a Diophantine hypothesis. -/
theorem analytic_orbitProduct_entry_data {A : ℂ → M₂} {a B : ℝ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a})
    (hper : Function.Periodic A (PhasePeriod : ℂ))
    (hB : ∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ B)
    (hB₀ : 0 ≤ B) (ω : ℝ) (N : ℕ) :
    let P (z : ℂ) := analyticDetOrbitProduct A (fun n => z + ((n : ℝ) * ω : ℝ)) N
    ∀ i j,
      DifferentiableOn ℂ (fun z => P z i j) {z : ℂ | |z.im| ≤ a} ∧
      Function.Periodic (fun z => P z i j) (PhasePeriod : ℂ) ∧
      ∀ z : ℂ, |z.im| ≤ a → ‖P z i j‖ ≤ (2 * B)^N := by
  induction N with
  | zero =>
    intro P i j
    have he (z : ℂ) : P z i j = (1 : M₂) i j := rfl
    simp only [he, differentiableOn_const, true_and, pow_zero]
    refine ⟨fun z => rfl, ?_⟩
    intro z _
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ N ih =>
    intro P i j
    have he (z : ℂ) : P z i j =
        ∑ k, A (z + ((N : ℝ) * ω : ℝ)) i k *
          analyticDetOrbitProduct A (fun n => z + ((n : ℝ) * ω : ℝ)) N k j := rfl
    have hmaps (c : ℝ) : MapsTo (fun z : ℂ => z + (c : ℂ)) {z : ℂ | |z.im| ≤ a}
        {z : ℂ | |z.im| ≤ a} := by simp [MapsTo, Complex.add_im]
    simp only [he]
    refine ⟨DifferentiableOn.fun_sum (fun k _ => ?_), ?_, ?_⟩
    · have hc : Differentiable ℂ (fun z : ℂ => z + ((N : ℝ) * ω : ℝ)) := by fun_prop
      exact ((hA i k).comp hc.differentiableOn (hmaps _)).mul (ih k j).1
    · intro z
      simp only
      apply Finset.sum_congr rfl
      intro k _
      rw [show z + (PhasePeriod : ℂ) + ((N : ℝ) * ω : ℝ) =
        z + ((N : ℝ) * ω : ℝ) + (PhasePeriod : ℂ) by ring,
        hper _]
      exact congrArg (A (z + ((N : ℝ) * ω : ℝ)) i k * ·) ((ih k j).2.1 z)
    · intro z hz
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin 2 => B * (2 * B)^N) (fun k _ => ?_)).trans_eq ?_)
      · rw [norm_mul]
        exact mul_le_mul (hB _ ((hmaps _) hz) i k) ((ih k j).2.2 z hz)
          (norm_nonneg _) hB₀
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, pow_succ]
        ring

/-- Each entry of an (N)-step analytic matrix product has a trigonometric
approximation of degree (K), with an error bound uniform in phase and
frequency. Choosing (K) proportional to (N) dominates the growth of the
finite product when the proportionality constant is sufficiently large. -/
theorem analytic_orbitProduct_fourierTruncation_entry {A : ℂ → M₂} {a B : ℝ}
    (ha : 0 < a)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a})
    (hper : Function.Periodic A (PhasePeriod : ℂ))
    (hB : ∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ B)
    (ω : ℝ) (N K : ℕ) (i j : Fin 2) :
    ∃ f : C(PhaseCircle, ℂ),
      (∀ x : ℝ, f x = analyticDetOrbitProduct A (fun n => (x : ℂ) + ((n : ℝ) * ω : ℝ)) N i j) ∧
      ∀ p : PhaseCircle, ‖f p - fourierTruncation f (frequencyWindow K) p‖ ≤
        2 * (2 * B)^N * Real.exp (-a) ^ (K+1) / (1 - Real.exp (-a)) := by
  let F (z : ℂ) := analyticDetOrbitProduct A (fun n => z + ((n : ℝ) * ω : ℝ)) N i j
  have hB₀ := (norm_nonneg (A 0 i j)).trans (hB 0 (by simpa using ha.le) i j)
  obtain ⟨hF, hp, hbound⟩ := analytic_orbitProduct_entry_data hA hper hB hB₀ ω N i j
  have hFr : Function.Periodic (fun x : ℝ => F x) PhasePeriod :=
    fun x => by
      change F ((↑(x + PhasePeriod)) : ℂ) = F x
      rw [Complex.ofReal_add]
      exact hp x
  let f : PhaseCircle → ℂ := hFr.lift
  have hf (x : ℝ) : f x = F x := Function.Periodic.lift_coe hFr x
  have hcR : Continuous (fun x : ℝ => F x) :=
    continuousOn_univ.mp (hF.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (show MapsTo (fun x : ℝ => (x : ℂ)) univ {z : ℂ | |z.im| ≤ a} by
        intro x _
        simpa using ha.le))
  have hc : Continuous f := isQuotientMap_quotient_mk'.continuous_iff.mpr (by
    change Continuous (fun x : ℝ => f x)
    simpa only [hf] using hcR)
  refine ⟨⟨f, hc⟩, hf, ?_⟩
  intro p
  exact strip_holomorphic_fourierTruncation_bound ha hF hp hf hbound K p

#print axioms analytic_orbitProduct_fourierTruncation_entry

/-- A cutoff linear in the number of factors suffices for any prescribed
geometric decay rate. The constants are uniform over the rotation frequency and
every cocycle with the given strip width and entry bound. -/
theorem analytic_orbitProduct_fourierTruncation_linear {a B ρ : ℝ}
    (ha : 0 < a) (hB₀ : 0 ≤ B) (hρ : 0 < ρ) :
    ∃ L : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {A : ℂ → M₂}
      (_hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a})
      (_hper : Function.Periodic A (PhasePeriod : ℂ))
      (_hB : ∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ B)
      (ω : ℝ) (N : ℕ) (i j : Fin 2),
      ∃ f : C(PhaseCircle, ℂ),
        (∀ x : ℝ,
          f x = analyticDetOrbitProduct A (fun n => (x : ℂ) + ((n : ℝ) * ω : ℝ)) N i j) ∧
        ∀ p : PhaseCircle, ‖f p - fourierTruncation f (frequencyWindow (L*N)) p‖ ≤ C * ρ^N := by
  let r := Real.exp (-a)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  let D := max (2*B) 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (div_pos hρ hD) hr₁
  have hDL : D * r^L ≤ ρ := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hD).mp hL).le
  let C := 2*r/(1-r)
  have hC : 0 < C := div_pos (mul_pos two_pos hr) (sub_pos.mpr hr₁)
  refine ⟨L, C, hC, ?_⟩
  intro A hA hper hB ω N i j
  obtain ⟨f, hf, hE⟩ :=
    analytic_orbitProduct_fourierTruncation_entry ha hA hper hB ω N (L*N) i j
  refine ⟨f, hf, fun p => (hE p).trans ?_⟩
  change 2 * (2*B)^N * r^(L*N+1) / (1-r) ≤ C * ρ^N
  calc
    _ = C * ((2*B) * r^L)^N := by dsimp only [C]; rw [pow_succ, pow_mul, mul_pow]; ring
    _ ≤ C * (D * r^L)^N := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _)
      hC.le
    _ ≤ C * ρ^N := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hDL _) hC.le

#print axioms analytic_orbitProduct_fourierTruncation_linear
end ExtendedHarper
