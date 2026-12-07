import ExtendedHarper.JMLaurentEnvelope
import ExtendedHarper.JMTraceRadius
import ExtendedHarper.AnalyticShiftContinuity

/-! Dominance of a single rational trace mode in Avila §3.1 (17)–(18).
The endpoint and center estimates force all competing integer slopes
below the positive affine limit uniformly on a smaller strip. -/

noncomputable section

namespace ExtendedHarper
open Real Set Filter Topology

/-- Finite Laurent log envelope, using zero as a separate baseline. -/
def jmModeLogLine (q : ℕ) (a : ℤ → ℂ) (k : ℤ) (y : ℝ) : ℝ :=
  if a k = 0 then 0 else log ‖a k‖ / (q : ℝ) - (k : ℝ)*y

/-- A mode active at the centre of a positive nearly affine envelope has the limiting
slope; the two endpoint upper bounds then suppress every other nonzero Fourier
coefficient on the smaller interval. -/
theorem jm_regular_trace_dominant_mode
    (I : Finset ℤ) (hI : I.Nonempty) (a : ℤ → ℂ) (q : ℕ)
    (α : ℝ) (j : ℤ) {b d ε : ℝ} (hd : 0 ≤ d) (hb : d < b)
    (hε : 2*ε < b-d) (hα : ε < α)
    (hcenter : α - ε ≤ I.sup' hI (fun k => max 0 (jmModeLogLine q a k 0)))
    (hend : ∀ y ∈ ({-b,b} : Finset ℝ),
      I.sup' hI (fun k => max 0 (jmModeLogLine q a k y)) ≤ α + (j : ℝ)*y + ε) :
    ∃ k₀ ∈ I, a k₀ ≠ 0 ∧ -k₀ = j ∧
      α - ε ≤ log ‖a k₀‖ / (q : ℝ) ∧
      ∀ k ∈ I, k ≠ k₀ → a k ≠ 0 → ∀ y : ℝ, |y| ≤ d →
        jmModeLogLine q a k y ≤ α + (j : ℝ)*y + ε - (b-d) := by
  obtain ⟨k₀,hk₀,heq⟩ := Finset.exists_mem_eq_sup' hI (fun k => max 0 (jmModeLogLine q a k 0))
  rw [heq] at hcenter
  have hline : α - ε ≤ jmModeLogLine q a k₀ 0 := by
    rcases (le_max_iff.mp hcenter) with h | h
    · linarith
    · exact h
  have hzero : a k₀ ≠ 0 := by
    intro h
    simp [jmModeLogLine, h] at hline
    linarith
  have hlow : α - ε ≤ log ‖a k₀‖ / (q : ℝ) := by
    simpa [jmModeLogLine, hzero] using hline
  have he (k : ℤ) (hk : k ∈ I) (hzero : a k ≠ 0) {y : ℝ}
      (hy : y ∈ ({-b,b} : Finset ℝ)) :
      log ‖a k‖ / (q : ℝ) - (k : ℝ)*y ≤ α + (j : ℝ)*y + ε := by
    calc
      _ = jmModeLogLine q a k y := by simp [jmModeLogLine, hzero]
      _ ≤ max 0 (jmModeLogLine q a k y) := le_max_right _ _
      _ ≤ I.sup' hI (fun k => max 0 (jmModeLogLine q a k y)) :=
        Finset.le_sup' (fun k => max 0 (jmModeLogLine q a k y)) hk
      _ ≤ _ := hend _ hy
  have hsum : k₀ + j = 0 := by
    by_contra! h
    have hm := he k₀ hk₀ hzero (y := -b) (by simp)
    have hp := he k₀ hk₀ hzero (y := b) (by simp)
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have hh : (k₀ : ℝ)+(j : ℝ) ≤ -1 := by exact_mod_cast (show k₀+j ≤ -1 by omega)
      have hmul := mul_le_mul_of_nonneg_right hh (hd.trans hb.le)
      linarith
    · have hh : (1 : ℝ) ≤ (k₀ : ℝ)+(j : ℝ) := by exact_mod_cast (show 1 ≤ k₀+j by omega)
      have hmul := mul_le_mul_of_nonneg_right hh (hd.trans hb.le)
      linarith
  refine ⟨k₀,hk₀,hzero,by omega,hlow,?_⟩
  intro k hk hne hzero' y hy
  rw [jmModeLogLine, ite_eq_right hzero']
  have hsum' : k+j ≠ 0 := by omega
  rcases lt_or_gt_of_ne hsum' with hneg | hpos
  · have h := he k hk hzero' (y := b) (by simp)
    have hh : (k : ℝ)+(j : ℝ) ≤ -1 := by exact_mod_cast (show k+j ≤ -1 by omega)
    have hyb : 0 ≤ b-y := by linarith [(abs_le.mp hy).2]
    have hmul := mul_le_mul_of_nonneg_right hh hyb
    linarith [(abs_le.mp hy).2]
  · have h := he k hk hzero' (y := -b) (by simp)
    have hh : (1 : ℝ) ≤ (k : ℝ)+(j : ℝ) := by exact_mod_cast (show 1 ≤ k+j by omega)
    have hyb : 0 ≤ y+b := by linarith [(abs_le.mp hy).1]
    have hmul := mul_le_mul_of_nonneg_right hh hyb
    linarith [(abs_le.mp hy).1]

/-- A quantitative reverse-triangle bound for the trace when its truncated
envelope is approximately affine-positive. This turns the competing-mode gap
into a pointwise modulus estimate, with no exclusions in real phase. -/
theorem jm_regular_trace_norm_lower
    (I : Finset ℤ) (hI : I.Nonempty) (a u : ℤ → ℂ) (hu : ∀ k, ‖u k‖ = 1)
    (q : ℕ) (hq : 0 < q) (α : ℝ) (j : ℤ) {b d ε : ℝ} (hd : 0 ≤ d) (hb : d < b)
    (hε : 2*ε < b-d) (hα : ε < α)
    (hcenter : α - ε ≤ I.sup' hI (fun k => max 0 (jmModeLogLine q a k 0)))
    (hend : ∀ y ∈ ({-b,b} : Finset ℝ),
      I.sup' hI (fun k => max 0 (jmModeLogLine q a k y)) ≤ α + (j : ℝ)*y + ε)
    {y : ℝ} (hy : |y| ≤ d) {T : ℂ} {τ : ℝ}
    (hT : ‖T - ∑ k ∈ I, jmLaurentShiftCoeff q a y k * u k‖ ≤ τ) :
    exp ((q : ℝ)*(α + (j : ℝ)*y - ε)) *
      (1 - (I.card : ℝ)*exp ((q : ℝ)*(2*ε-(b-d)))) - τ ≤ ‖T‖ := by
  classical
  let v (k : ℤ) := jmLaurentShiftCoeff q a y k * u k
  let L := α + (j : ℝ)*y
  obtain ⟨k₀,hk₀,hzero,hk₀j,hlow,hgap⟩ :=
    jm_regular_trace_dominant_mode I hI a q α j hd hb hε hα hcenter hend
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have vnorm {k : ℤ} (hk : a k ≠ 0) :
      ‖v k‖ = exp ((q : ℝ)*jmModeLogLine q a k y) := by
    have hre : (-((k*(q : ℤ) : ℤ) : ℂ) * (y : ℂ)).re = -(k : ℝ)*(q : ℝ)*y := by
      push_cast
      simp [Complex.mul_re]
    dsimp [v]
    rw [norm_mul, hu, mul_one, jmLaurentShiftCoeff, norm_mul, Complex.norm_exp, hre,
      jmModeLogLine, ite_eq_right hk, ← exp_log (norm_pos_iff.mpr hk), ← exp_add]
    congr 1
    rw [exp_log (norm_pos_iff.mpr hk)]
    field_simp
    ring
  have h₀ : exp ((q : ℝ)*(L-ε)) ≤ ‖v k₀‖ := by
    rw [vnorm hzero, Real.exp_le_exp, mul_le_mul_iff_right₀ hq', jmModeLogLine, ite_eq_right hzero]
    have hkj : (-(k₀ : ℝ)) = (j : ℝ) := by exact_mod_cast hk₀j
    dsimp [L]
    rw [← hkj]
    nlinarith
  have hupp (k : ℤ) (hk : k ∈ I.erase k₀) : ‖v k‖ ≤ exp ((q : ℝ)*(L+ε-(b-d))) := by
    by_cases hz : a k = 0
    · simp [v, jmLaurentShiftCoeff, hz, (exp_pos _).le]
    · rw [vnorm hz, Real.exp_le_exp, mul_le_mul_iff_right₀ hq']
      exact hgap k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk) hz y hy
  have hRest : ‖∑ k ∈ I.erase k₀, v k‖ ≤ (I.card : ℝ)*exp ((q : ℝ)*(L+ε-(b-d))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hupp).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) (exp_pos _).le
  have hsum : ‖∑ k ∈ I, v k‖ ≤ ‖T‖ + τ := by
    have hrev : ‖(∑ k ∈ I, v k)-T‖ ≤ τ := by rw [norm_sub_rev]; exact hT
    linarith [(norm_sub_norm_le (∑ k ∈ I, v k) T)]
  have htri : ‖v k₀‖ ≤ ‖∑ k ∈ I, v k‖ + ‖∑ k ∈ I.erase k₀, v k‖ := by
    have heq : v k₀ = (∑ k ∈ I, v k) - ∑ k ∈ I.erase k₀, v k := by
      rw [← Finset.add_sum_erase I v hk₀, add_sub_cancel_right]
    exact (congrArg norm heq).le.trans (norm_sub_le _ _)
  have he : exp ((q : ℝ)*(L-ε)) * exp ((q : ℝ)*(2*ε-(b-d))) =
      exp ((q : ℝ)*(L+ε-(b-d))) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    _ = exp ((q : ℝ)*(L-ε)) -
        (I.card : ℝ)*exp ((q : ℝ)*(L+ε-(b-d))) - τ := by
      rw [mul_sub, mul_one, ← he]
      ring
    _ ≤ _ := by linarith

/-- The retained Laurent modes from minus the cutoff to the cutoff. -/
def jmLaurentIndex (K : ℕ) : Finset ℤ :=
  (Finset.range (2*K+1)).image (fun n : ℕ => (n : ℤ)-(K : ℤ))

private theorem jmLaurentIndex_nonempty (K : ℕ) : (jmLaurentIndex K).Nonempty :=
  ⟨-(K : ℤ), Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩

private theorem jm_mode_log_envelope_eq (q K : ℕ) (c : ℤ → ℂ) (y : ℝ) :
    (jmLaurentIndex K).sup' (jmLaurentIndex_nonempty K)
      (fun k => max 0 (jmModeLogLine q c k y)) = jmLaurentAffineEnvelope q K c y := by
  have h j : max 0 (jmModeLogLine q c ((j : ℤ)-(K : ℤ)) y) =
      (let k := (j : ℤ)-(K : ℤ)
       if c k = 0 then 0 else max 0 (log ‖c k‖ / (q : ℝ) - (k : ℝ)*y)) := by
    dsimp [jmModeLogLine]
    split <;> simp_all
  unfold jmLaurentAffineEnvelope
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    rw [h j]
    exact Finset.le_sup' (fun j : ℕ => let k := (j : ℤ)-(K : ℤ)
      if c k = 0 then 0 else max 0 (log ‖c k‖ / (q : ℝ) - (k : ℝ)*y)) hj
  · apply Finset.sup'_le
    intro j hj
    rw [← h j]
    have hj' : (j : ℤ)-(K : ℤ) ∈ jmLaurentIndex K := Finset.mem_image.mpr ⟨j,hj,rfl⟩
    exact Finset.le_sup' (fun k => max 0 (jmModeLogLine q c k y)) hj'

private theorem jm_laurent_norm_index (q K : ℕ) (c : ℤ → ℂ) (y : ℝ) (φ : PhaseCircle) :
    (∑ k ∈ jmLaurentIndex K, jmLaurentShiftCoeff q c y k * fourier (k*(q : ℤ)) φ) =
      jmLaurentOnCircle q K (jmLaurentShiftCoeff q c y) φ := by
  unfold jmLaurentIndex jmLaurentOnCircle
  exact Finset.sum_image (fun _ _ _ _ h => by omega)

/-- For the analytic period trace, three envelope estimates and an
explicit truncation bound give a quantitative pointwise lower bound across
the smaller strip. When its RHS lower estimate exceeds two, the two
determinant-one multipliers cannot both lie on the unit circle. -/
theorem jm_analytic_regular_trace_norm_lower
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (p : ℤ) (q K : ℕ) (hq : 0 < q)
    (c : ℤ → ℂ) (α : ℝ) (j : ℤ) {b d ε τ : ℝ} (hd : 0 ≤ d) (hb : d < b)
    (hε : 2*ε < b-d) (hα : ε < α)
    (hcenter : α - ε ≤ jmLaurentAffineEnvelope q K c 0)
    (hend : ∀ y ∈ ({-b,b} : Finset ℝ),
      jmLaurentAffineEnvelope q K c y ≤ α + (j : ℝ)*y + ε)
    {x y : ℝ} (hy : |y| ≤ d)
    (hT : ‖jmAnalyticPeriodTrace A p q ((x : ℂ)+(y : ℂ)*Complex.I) -
      jmLaurentOnCircle q K (jmLaurentShiftCoeff q c y) (x : PhaseCircle)‖ ≤ τ) :
    exp ((q : ℝ)*(α + (j : ℝ)*y - ε)) *
      (1 - ((jmLaurentIndex K).card : ℝ)*exp ((q : ℝ)*(2*ε-(b-d)))) - τ ≤
      ‖jmAnalyticPeriodTrace A p q ((x : ℂ)+(y : ℂ)*Complex.I)‖ := by
  apply jm_regular_trace_norm_lower (jmLaurentIndex K) (jmLaurentIndex_nonempty K) c
    (fun k => fourier (k*(q : ℤ)) (x : PhaseCircle)) (fun k => by simp only [fourier_apply, Circle.norm_coe]) q hq α j hd hb hε hα
  · simpa only [jm_mode_log_envelope_eq] using hcenter
  · simpa only [jm_mode_log_envelope_eq] using hend
  · exact hy
  · rwa [jm_laurent_norm_index]

/-- In particular, a pointwise trace lower bound above two excludes zeros of
the periodic discriminant (T^2-4). -/
theorem jm_periodTrace_discriminant_ne_zero {T : ℂ} (hT : 2 < ‖T‖) :
    T^2 - 4 ≠ 0 := by
  intro h
  have h' := congrArg norm (sub_eq_zero.mp h)
  rw [norm_pow] at h'
  norm_num at h'
  nlinarith [norm_nonneg T]

/-- Along rational approximants, convergence at the centre and at the two strip
endpoints makes the periodic discriminant nonvanishing on the whole smaller strip, once
the trace truncation error is uniformly bounded. The convergence hypotheses refer to the
Laurent envelopes; no invariant splitting or uniform hyperbolicity at irrational
frequency is assumed or concluded here. -/
theorem jm_eventually_regular_periodTrace_discriminant_ne_zero
    (A : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (p : ℕ → ℤ) (q : ℕ → ℕ)
    (hq : Tendsto q atTop atTop) (K : ℕ) (c : ℕ → ℤ → ℂ)
    (α : ℝ) (j : ℤ) {b d τ : ℝ} (hd : 0 ≤ d) (hb : d < b)
    (hpos : |(j : ℝ)| *d < α)
    (hlimit : ∀ y ∈ ({-b,0,b} : Finset ℝ),
      Tendsto (fun n => jmLaurentAffineEnvelope (q n) K (c n) y)
        atTop (𝓝 (α + (j : ℝ)*y)))
    (htrunc : ∀ᶠ n in atTop, ∀ x y : ℝ, |y| ≤ d →
      ‖jmAnalyticPeriodTrace (A n) (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I) -
        jmLaurentOnCircle (q n) K (jmLaurentShiftCoeff (q n) (c n) y) (x : PhaseCircle)‖ ≤ τ) :
    ∀ᶠ n in atTop, ∀ x y : ℝ, |y| ≤ d →
      2 < ‖jmAnalyticPeriodTrace (A n) (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I)‖ ∧
      (jmAnalyticPeriodTrace (A n) (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I))^2 - 4 ≠ 0 := by
  let ε := min ((b-d)/4) ((α - |(j : ℝ)| *d)/2)
  have hε₀ : 0 < ε := lt_min (div_pos (sub_pos.mpr hb) (by norm_num))
    (div_pos (sub_pos.mpr hpos) (by norm_num))
  have hε : 2*ε < b-d := by dsimp [ε]; linarith [min_le_left ((b-d)/4) ((α - |(j : ℝ)| *d)/2)]
  let m := α - |(j : ℝ)| *d - ε
  have hm : 0 < m := by dsimp [m, ε]; linarith [min_le_right ((b-d)/4) ((α - |(j : ℝ)| *d)/2)]
  have hα : ε < α := by nlinarith [mul_nonneg (abs_nonneg (j : ℝ)) hd]
  have hcenter : ∀ᶠ n in atTop, α - ε ≤ jmLaurentAffineEnvelope (q n) K (c n) 0 := by
    have h := hlimit 0 (by simp)
    simp only [mul_zero, add_zero] at h
    have hh : ∀ᶠ n in atTop, α - ε < jmLaurentAffineEnvelope (q n) K (c n) 0 :=
      h.eventually (lt_mem_nhds (by linarith : α - ε < α))
    exact hh.mono (fun n hn => hn.le)
  have hbpos : ∀ᶠ n in atTop, jmLaurentAffineEnvelope (q n) K (c n) b ≤ α + (j : ℝ)*b + ε := by
    have hh : ∀ᶠ n in atTop, jmLaurentAffineEnvelope (q n) K (c n) b < α + (j : ℝ)*b + ε :=
      (hlimit b (by simp)).eventually (gt_mem_nhds (by linarith : α + (j : ℝ)*b < α + (j : ℝ)*b + ε))
    exact hh.mono (fun n hn => hn.le)
  have hbneg : ∀ᶠ n in atTop, jmLaurentAffineEnvelope (q n) K (c n) (-b) ≤ α + (j : ℝ)*(-b) + ε := by
    have hh : ∀ᶠ n in atTop, jmLaurentAffineEnvelope (q n) K (c n) (-b) < α + (j : ℝ)*(-b) + ε :=
      (hlimit (-b) (by simp)).eventually (gt_mem_nhds (by linarith : α + (j : ℝ)*(-b) < α + (j : ℝ)*(-b) + ε))
    exact hh.mono (fun n hn => hn.le)
  have hqR : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hsmall :
      Tendsto (fun n => ((jmLaurentIndex K).card : ℝ)*exp ((q n : ℝ)*(2*ε-(b-d)))) atTop (𝓝 0) := by
    have haux : Tendsto (fun n => (q n : ℝ)*(2*ε-(b-d))) atTop atBot :=
      hqR.atTop_mul_const_of_neg (by linarith)
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp haux).const_mul ((jmLaurentIndex K).card : ℝ)
  have hhalf : ∀ᶠ n in atTop,
      ((jmLaurentIndex K).card : ℝ)*exp ((q n : ℝ)*(2*ε-(b-d))) ≤ 1/2 :=
    (hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).mono (fun n hn => hn.le)
  have hlarge : Tendsto (fun n => exp ((q n : ℝ)*m)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hqR.atTop_mul_const hm)
  filter_upwards [htrunc, hcenter, hbpos, hbneg, hhalf, hlarge.eventually_gt_atTop (2*(2+τ)),
    hq.eventually_gt_atTop 0] with n hn hc hp hneg hh hl hqn
  intro x y hy
  have hend : ∀ y ∈ ({-b,b} : Finset ℝ), jmLaurentAffineEnvelope (q n) K (c n) y ≤
      α + (j : ℝ)*y + ε := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hneg
    · exact hp
  have h := jm_analytic_regular_trace_norm_lower (p n) (q n) K hqn (c n) α j hd hb hε hα
    hc hend hy (hn x y hy)
  have hmy : m ≤ α + (j : ℝ)*y - ε := by
    have htt := mul_le_mul_of_nonneg_left hy (abs_nonneg (j : ℝ))
    have habs := neg_abs_le ((j : ℝ)*y)
    rw [abs_mul] at habs
    dsimp [m]
    linarith
  have hExp : exp ((q n : ℝ)*m) ≤ exp ((q n : ℝ)*(α + (j : ℝ)*y - ε)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmy (Nat.cast_nonneg _))
  have hbound : 2 < ‖jmAnalyticPeriodTrace (A n) (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I)‖ := by
    have ht := mul_le_mul hExp (show (1/2 : ℝ) ≤ 1 -
      ((jmLaurentIndex K).card : ℝ)*exp ((q n : ℝ)*(2*ε-(b-d))) by linarith)
      (by norm_num) (exp_pos _).le
    linarith
  exact ⟨hbound, jm_periodTrace_discriminant_ne_zero hbound⟩

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
private theorem jmRegTrace_eq_shiftProduct
    (A : ℂ → TransferMatrix) (p : ℤ) (q : ℕ) (z : ℂ) :
    jmAnalyticPeriodTrace A p q z = (analyticShiftProduct A (PhasePeriod*rationalFlux p q) q z).trace := by
  unfold jmAnalyticPeriodTrace
  congr 1
  generalize PhasePeriod * rationalFlux p q = ω
  induction q with
  | zero => rfl
  | succ q ih => rw [analyticDetOrbitProduct, analyticShiftProduct, ih]

private theorem jmRegTraceMean_radius {l r : ℝ} {A : ℂ → TransferMatrix}
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (hd : ∀ z ∈ analyticDetStrip l r, (A z).det = 1)
    (p : ℤ) (q : ℕ) (hq : 0 < q) {y : ℝ} (hy : y ∈ Ioo l r)
    (f : PhaseCircle → ℂ)
    (hf : ∀ x : ℝ, f x = jmAnalyticPeriodTrace A p q ((x : ℂ)+(y : ℂ)*Complex.I)) :
    |analyticShiftLyapunov A (PhasePeriod*rationalFlux p q) y hper -
      (∫ φ : PhaseCircle, log⁺ ‖f φ‖ ∂μ₀)/(q : ℝ)| ≤ log 2 / (q : ℝ) := by
  let B := analyticShiftCircleTransfer A y hy hper
  let ω := PhasePeriod*rationalFlux p q
  have hrotation : (ω : PhaseCircle) = longitudinalRotation (rationalFlux p q) 1 := by
    simp [ω, PhasePeriod, longitudinalRotation]
  have hω := hrotation ▸ (rationalRotation_period p q hq)
  have hdB (φ : PhaseCircle) : (B φ).det = 1 := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [show B (t : PhaseCircle) = A ((t : ℂ)+(y : ℂ)*Complex.I) from
      analyticShiftCircleTransfer_repr A y hy hper t]
    exact hd _ (by simpa [analyticDetStrip, Complex.mul_im] using hy)
  have hn : ∃ z ∈ analyticDetStrip l r, (A z).det ≠ 0 := by
    refine ⟨(y : ℂ)*Complex.I, ?_, ?_⟩
    · simpa [analyticDetStrip, Complex.mul_im] using hy
    · rw [hd _ (by simpa [analyticDetStrip, Complex.mul_im] using hy)]
      exact one_ne_zero
  have hL := analyticShiftLyapunov_tendsto hA hn ω hy hper
  have h := jm_periodicLyapunov_sub_trace_mean_le B (ω : PhaseCircle) q hq hω
    (analyticShiftCircleTransfer_continuous hA hy hper) hdB _ hL
  have htrace (φ : PhaseCircle) : (jacobiCocycleProduct B (ω : PhaseCircle) q φ).trace = f φ := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [analyticShiftProduct_repr hper ω hy q x, hf x, jmRegTrace_eq_shiftProduct]
  simpa only [htrace, div_eq_inv_mul] using h

/-- Avila's rational-trace separation for a fixed analytic determinant-one
cocycle with a positive affine imaginary-shift exponent. It suffices to
assume the affine values at the center and the two endpoints. Along any
reduced rational approximants of diverging denominator, the traces
eventually have modulus greater than two across the smaller strip. -/
theorem jm_regular_sl2_rationalPeriodTrace_separation {l r a b d B : ℝ}
    (hla : l < -a) (har : a < r) (hab : b < a) (hd : 0 ≤ d) (hbd : d < b)
    (A : ℂ → TransferMatrix)
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hper : Function.Periodic A (PhasePeriod : ℂ))
    (hdet : ∀ z ∈ analyticDetStrip l r, (A z).det = 1)
    (hB : ∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ B)
    {β : ℝ} (hβ : Irrational β) (α : ℝ) (j : ℤ) (hpos : |(j : ℝ)| *d < α)
    (haff : ∀ y ∈ ({-b,0,b} : Finset ℝ),
      analyticShiftLyapunov (l := l) (r := r) A (PhasePeriod*β) y (fun z _ => hper z) = α + (j : ℝ)*y)
    (p : ℕ → ℤ) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (hred : ∀ n, Int.gcd (q n : ℤ) (p n) = 1) (hqtop : Tendsto q atTop atTop)
    (hflux : Tendsto (fun n => rationalFlux (p n) (q n)) atTop (𝓝 β)) :
    ∀ᶠ n in atTop, ∀ x y : ℝ, |y| ≤ d →
      2 < ‖jmAnalyticPeriodTrace A (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I)‖ ∧
      (jmAnalyticPeriodTrace A (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I))^2 - 4 ≠ 0 := by
  have hb : 0 ≤ b := hd.trans hbd.le
  have ha : 0 ≤ a := hb.trans hab.le
  have hwide (z : ℂ) (hz : |z.im| ≤ a) : z ∈ analyticDetStrip l r :=
    ⟨hla.trans_le (abs_le.mp hz).1, (abs_le.mp hz).2.trans_lt har⟩
  have hStrip (y : ℝ) (hy : |y| ≤ b) : y ∈ Ioo l r := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hy
    exact ⟨by linarith, by linarith⟩
  let hp (z : ℂ) (_ : z ∈ analyticDetStrip l r) := hper z
  have hzero : (0 : ℝ) ∈ Ioo l r := hStrip 0 (by simpa using hb)
  let Ac := analyticShiftCircleTransfer A 0 hzero hp
  have hentry (i j : Fin 2) :
      DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a} := by
    let lin : TransferMatrix →ₗ[ℂ] ℂ :=
      ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let ev : TransferMatrix →L[ℂ] ℂ := ⟨lin, lin.continuous_of_finiteDimensional⟩
    exact ev.differentiable.comp_differentiableOn (hA.differentiableOn.mono hwide)
  have hreal (t : ℝ) : Ac t = A t := by simp [Ac, analyticShiftCircleTransfer_repr]
  obtain ⟨K,C,hC,happrox⟩ := jm_analytic_rational_trace_truncation_exp hab hb
    (show (0 : ℝ) < 1 by norm_num) hentry hper hB hreal
  let c (n : ℕ) (k : ℤ) := fourierCoeff
    (fun φ => Matrix.trace (jacobiCocycleProduct Ac
      (longitudinalRotation (rationalFlux (p n) (q n)) 1) (q n) φ)) (k*(q n : ℤ))
  have happrox' (n : ℕ) (x y : ℝ) (hy : |y| ≤ b) :
      ‖jmAnalyticPeriodTrace A (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I) -
        jmLaurentOnCircle (q n) K (jmLaurentShiftCoeff (q n) (c n) y) (x : PhaseCircle)‖ ≤ C := by
    let f (φ : PhaseCircle) := Matrix.trace (jacobiCocycleProduct Ac
      (longitudinalRotation (rationalFlux (p n) (q n)) 1) (q n) φ)
    let d' (m : ℤ) := Complex.exp (-(m : ℂ)*(y : ℂ)) * fourierCoeff f m
    change ‖jmAnalyticPeriodTrace A (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I) -
      jmLaurentOnCircle (q n) K (fun k => d' (k*(q n : ℤ))) (x : PhaseCircle)‖ ≤ C
    rw [jmLaurentOnCircle_eq_rational_sum (q n) K (hq n) d']
    simpa only [one_pow, mul_one, d', f] using happrox (p n) (q n) (hq n) (hred n) x y hy
  refine jm_eventually_regular_periodTrace_discriminant_ne_zero (fun _ => A) p q hqtop K c α j
    hd hbd hpos ?_ (Eventually.of_forall fun n x y hy => happrox' n x y (hy.trans hbd.le))
  intro y hy
  have hyb : |y| ≤ b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h
    · rw [h, abs_neg, abs_of_nonneg hb]
    · rw [h, abs_zero]; exact hb
    · rw [h, abs_of_nonneg hb]
  let L (γ : ℝ) := analyticShiftLyapunov A (PhasePeriod*γ) y hp
  have hdet' (t : ℝ) : (A ((t : ℂ)+(y : ℂ)*Complex.I)).det ≠ 0 := by
    rw [hdet]
    · exact one_ne_zero
    · simpa [analyticDetStrip, Complex.mul_im] using hStrip y hyb
  have hcont : ContinuousAt L β :=
    analyticShiftLyapunov_continuousAt_nonsingular (fun _ : ℝ => A) id β hβ
      (hA.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2))
      continuous_id (fun _ => hA) (fun _ => hp) (hStrip y hyb) hdet'
  have hrat := hcont.tendsto.comp hflux
  rw [show L β = α + (j : ℝ)*y from haff y hy] at hrat
  let err : ℕ → ℝ := fun n =>
    (C + (2*K : ℝ)*log 2 + log ((2*K : ℝ)+1) + log 2)/(q n : ℝ)
  have herr : Tendsto err atTop (𝓝 0) := by
    dsimp [err]
    simp only [div_eq_mul_inv]
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hqtop).const_mul
        (C + (2*K : ℝ)*log 2 + log ((2*K : ℝ)+1) + log 2)
  apply hrat.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) herr
  let T := jmAnalyticPeriodTrace A (p n) (q n)
  let ξ := PhasePeriod * rationalFlux (p n) (q n)
  let f (φ : PhaseCircle) := Matrix.trace (jacobiCocycleProduct
    (analyticShiftCircleTransfer A y (hStrip y hyb) hp) (ξ : PhaseCircle) (q n) φ)
  have hf (t : ℝ) : f t = T ((t : ℂ)+(y : ℂ)*Complex.I) := by
    unfold f T
    rw [analyticShiftProduct_repr, jmRegTrace_eq_shiftProduct]
  have hfc : Continuous f :=
    (continuous_jacobiCocycleProduct (analyticShiftCircleTransfer_continuous hA (hStrip y hyb) hp)
      (ξ : PhaseCircle) (q n)).matrix_trace
  have hE := jmLaurentAffineEnvelope_approx hfc (q n) K (hq n) (c n) y (ε := C) (by
    intro φ
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [hf t]
    exact happrox' n t y hyb)
  have hR := jmRegTraceMean_radius hA hp hdet (p n) (q n) (hq n) (hStrip y hyb) f hf
  rw [Real.dist_eq, abs_sub_comm]
  have ha₁ : 0 ≤ (2*K : ℝ)*log 2 := by positivity
  have ha₂ : 0 ≤ log ((2*K : ℝ)+1) := log_nonneg (le_add_of_nonneg_left (by positivity))
  have h₁ : (C + (2*K : ℝ)*log 2 + log 2) / (q n : ℝ) ≤ err n :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h₂ : (C + log ((2*K : ℝ)+1) + log 2) / (q n : ℝ) ≤ err n :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [add_div] at h₁ h₂
  simp only [Function.comp_apply]
  exact abs_le.mpr ⟨by linarith [hE.2, (abs_le.mp hR).2],
    by linarith [hE.1, (abs_le.mp hR).1]⟩

end ExtendedHarper
