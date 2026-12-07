import Mathlib.Analysis.Calculus.Deriv.Shift
import ExtendedHarper.JMLaurentEnvelope
import ExtendedHarper.JMTraceRadius
import ExtendedHarper.JMAcceleration

/-! The analytic determinant-one case of Avila's quantization argument:
periodic spectral radius, rational trace truncation and Laurent envelopes,
then the irrational limit at each shift. -/

noncomputable section

namespace ExtendedHarper

open Filter Set Real MeasureTheory Topology
open scoped Matrix Matrix.Norms.L2Operator Pointwise

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private def jmModeSlope (K : ℕ) : Option (Fin (2*K+1)) → ℤ
  | none => 0
  | some j => (K : ℤ)-(j.val : ℤ)

private def jmModeIntercept (b : ℝ) (q K : ℕ) (c : ℤ → ℂ) :
    Option (Fin (2*K+1)) → ℝ
  | none => 0
  | some j =>
      let k := (j.val : ℤ)-(K : ℤ)
      if c k = 0 then -(b*|(k : ℝ)|) else log ‖c k‖ / (q : ℝ)

private theorem jmLaurentAffineEnvelope_eq_sup_modes (q K : ℕ) (c : ℤ → ℂ)
    {b y : ℝ} (hy : |y| ≤ b) :
    jmLaurentAffineEnvelope q K c y =
      (Finset.univ : Finset (Option (Fin (2*K+1)))).sup' Finset.univ_nonempty
        (fun i => jmModeIntercept b q K c i + (jmModeSlope K i : ℝ)*y) := by
  let E := jmLaurentAffineEnvelope q K c y
  let T := fun i => jmModeIntercept b q K c i + (jmModeSlope K i : ℝ)*y
  let V : Finset (Option (Fin (2*K+1))) := Finset.univ
  let hV : V.Nonempty := Finset.univ_nonempty
  change E = V.sup' hV T
  have hE (j : ℕ) (hj : j ∈ Finset.range (2*K+1)) :
      (let k := (j : ℤ)-(K : ℤ)
        if c k = 0 then 0 else max 0 (log ‖c k‖ / (q : ℝ) - (k : ℝ)*y)) ≤ E :=
    Finset.le_sup' (fun j : ℕ => let k := (j : ℤ)-(K : ℤ)
      if c k = 0 then 0 else max 0 (log ‖c k‖ / (q : ℝ) - (k : ℝ)*y)) hj
  have hE₀ : 0 ≤ E := by
    have h := hE 0 (Finset.mem_range.mpr (by omega))
    dsimp only at h
    exact (show 0 ≤ (if c (↑(0 : ℕ) - ↑K) = 0 then 0
      else max 0 (log ‖c (↑(0 : ℕ) - ↑K)‖ / (q : ℝ) - (↑(↑(0 : ℕ) - ↑K : ℤ) : ℝ)*y)) by
      split <;> simp).trans h
  have hV₀ : 0 ≤ V.sup' hV T := by
    calc
      0 = T none := by simp [T, jmModeIntercept, jmModeSlope]
      _ ≤ _ := Finset.le_sup' T (show none ∈ V by simp [V])
  have hT (j : Fin (2*K+1)) (k : ℤ) (hk : k = (j.val : ℤ)-(K : ℤ)) :
      T (some j) = if c k = 0 then -(b*|(k : ℝ)|) - (k : ℝ)*y
        else log ‖c k‖ / (q : ℝ) - (k : ℝ)*y := by
    subst k
    simp only [T, jmModeIntercept, jmModeSlope, Int.cast_sub, Int.cast_natCast]
    split <;> ring
  apply le_antisymm
  · unfold E jmLaurentAffineEnvelope
    apply Finset.sup'_le
    intro j hj
    let jf : Fin (2*K+1) := ⟨j, Finset.mem_range.mp hj⟩
    let k : ℤ := (j : ℤ)-(K : ℤ)
    have h := Finset.le_sup' T (show some jf ∈ V by simp [V])
    rw [hT jf k rfl] at h
    change (if c k = 0 then 0 else max 0 (log ‖c k‖ / (q : ℝ) - (k : ℝ)*y)) ≤ _
    by_cases hz : c k = 0
    · simpa only [ite_eq_left hz] using hV₀
    · rw [ite_eq_right hz]
      exact max_le hV₀ (by simpa only [ite_eq_right hz] using h)
  · apply Finset.sup'_le
    intro i _
    cases i with
    | none => simpa [T, jmModeIntercept, jmModeSlope] using hE₀
    | some j =>
      let k : ℤ := (j.val : ℤ)-(K : ℤ)
      have h := hE j.val (Finset.mem_range.mpr j.isLt)
      change (if c k = 0 then 0 else max 0 (log ‖c k‖ / (q : ℝ) - (k : ℝ)*y)) ≤ E at h
      rw [hT j k rfl]
      by_cases hz : c k = 0
      · rw [ite_eq_left hz]
        refine le_trans ?_ hE₀
        have hmul := mul_le_mul_of_nonneg_left hy (abs_nonneg (k : ℝ))
        have habs := neg_abs_le ((k : ℝ)*y)
        rw [abs_mul] at habs
        nlinarith
      · rw [ite_eq_right hz] at h ⊢
        exact (le_max_right _ _).trans h

private theorem jmAnalyticPeriodTrace_eq_shiftProduct
    (A : ℂ → TransferMatrix) (p : ℤ) (q : ℕ) (z : ℂ) :
    jmAnalyticPeriodTrace A p q z = (analyticShiftProduct A (PhasePeriod*rationalFlux p q) q z).trace := by
  unfold jmAnalyticPeriodTrace
  congr 1
  generalize PhasePeriod * rationalFlux p q = ω
  induction q with
  | zero => rfl
  | succ q ih => rw [analyticDetOrbitProduct, analyticShiftProduct, ih]

private theorem jmRational_trace_mean_le_radius {l r : ℝ} {A : ℂ → TransferMatrix}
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
    rw [analyticShiftProduct_repr hper ω hy q x, hf x, jmAnalyticPeriodTrace_eq_shiftProduct]
  simpa only [htrace, div_eq_inv_mul] using h

/-- Quantization of right acceleration on the thinner strip for a bounded
periodic analytic determinant-one cocycle, in the radians convention. The
holomorphic strip is allowed to be wider on either side. -/
theorem jm_analytic_sl2_integer_acceleration {l r a b B : ℝ}
    (hla : l < -a) (har : a < r) (hab : b < a)
    (A : ℂ → TransferMatrix)
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (hd : ∀ z ∈ analyticDetStrip l r, (A z).det = 1)
    (hB : ∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ B)
    {β : ℝ} (hβ : Irrational β) {x : ℝ} (hx : |x| < b) :
    ∃ j : ℤ, derivWithin (fun y => analyticShiftLyapunov A (PhasePeriod*β) y hper)
      (Ioi x) x = (j : ℝ) := by
  have hb : 0 ≤ b := (abs_nonneg x).trans hx.le
  have ha : 0 ≤ a := hb.trans hab.le
  have hwide {z : ℂ} (hz : |z.im| ≤ a) : z ∈ analyticDetStrip l r := by
    change l < z.im ∧ z.im < r
    exact ⟨hla.trans_le (abs_le.mp hz).1, (abs_le.mp hz).2.trans_lt har⟩
  have hzero : (0 : ℝ) ∈ Ioo l r := ⟨by linarith, by linarith⟩
  let Ac := analyticShiftCircleTransfer A 0 hzero hper
  -- A cutoff outside the working strip supplies global periodicity to the
  -- contour lemma without altering any value or derivative used there.
  let A' (z : ℂ) := if |z.im| ≤ a then A z else 0
  have hAeq {z : ℂ} (hz : |z.im| ≤ a) : A' z = A z := ite_eq_left hz
  have hA' (i j : Fin 2) :
      DifferentiableOn ℂ (fun z => A' z i j) {z : ℂ | |z.im| ≤ a} := by
    let lin : TransferMatrix →ₗ[ℂ] ℂ :=
      ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let ev : TransferMatrix →L[ℂ] ℂ := ⟨lin, lin.continuous_of_finiteDimensional⟩
    have h' : DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a} :=
      ev.differentiable.comp_differentiableOn (hA.differentiableOn.mono (fun _ hz => hwide hz))
    exact h'.congr (fun _ hz => by rw [hAeq hz])
  have hper' : Function.Periodic A' (PhasePeriod : ℂ) := by
    intro z
    have hrw : (z + (PhasePeriod : ℂ)).im = z.im := by simp
    by_cases hz : |z.im| ≤ a
    · rw [hAeq hz, hAeq (by rwa [hrw]), hper _ (hwide hz)]
    · simp [A', hz]
  have hB' (z : ℂ) (hz : |z.im| ≤ a) (i j : Fin 2) : ‖A' z i j‖ ≤ B := by
    rw [hAeq hz]
    exact hB z hz i j
  have hreal (t : ℝ) : Ac t = A' t := by
    change analyticShiftCircleTransfer A 0 hzero hper (t : PhaseCircle) = A' t
    rw [hAeq (by simpa using ha), analyticShiftCircleTransfer_repr A 0 hzero hper]
    simp
  have htrace_eq (p : ℤ) (q : ℕ) {z : ℂ} (hz : |z.im| ≤ a) :
      jmAnalyticPeriodTrace A' p q z = jmAnalyticPeriodTrace A p q z := by
    rw [jmAnalyticPeriodTrace_eq_shiftProduct, jmAnalyticPeriodTrace_eq_shiftProduct]
    congr 1
    generalize PhasePeriod * rationalFlux p q = ω
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [analyticShiftProduct, analyticShiftProduct, ih, hAeq]
      simpa using hz
  obtain ⟨K,C,hC,happrox⟩ :=
    jm_analytic_rational_trace_affine_approx hab hb (show (0 : ℝ) < 1 by norm_num)
      hA' hper' hB' hreal
  let S := Icc (-b) b
  have hStrip : S ⊆ Ioo l r := by intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let I := (Finset.univ : Finset (Option (Fin (2*K+1))))
  have hI : I.Nonempty := Finset.univ_nonempty
  let coeff (p : ℤ) (q : ℕ) (k : ℤ) := fourierCoeff
    (fun φ => Matrix.trace (jacobiCocycleProduct Ac (longitudinalRotation (rationalFlux p q) 1) q φ))
    (k * (q : ℤ))
  let c (p : ℤ) (q : ℕ) := jmModeIntercept b q K (coeff p q)
  let D := C + (2*K : ℝ)*log 2 + log ((2*K : ℝ)+1) + log 2
  let err (q : ℕ) := D / (q : ℝ)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err, div_eq_mul_inv] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul D
  apply jm_integer_acceleration_of_rational_envelopes hStrip A hA hper hd hβ I hI
    (jmModeSlope K) c err herr
  · intro p q hq hpq y hy
    have hyb : |y| ≤ b := abs_le.mpr hy
    obtain ⟨f,hf,hE⟩ := happrox p q hq hpq y hyb
    have hf' (t : ℝ) : f t = jmAnalyticPeriodTrace A p q ((t : ℂ)+(y : ℂ)*Complex.I) := by
      rw [hf t, htrace_eq]
      simpa [Complex.mul_im] using hyb.trans hab.le
    have hR := jmRational_trace_mean_le_radius hA hper hd p q hq (hStrip hy) f hf'
    let L := analyticShiftLyapunov A (PhasePeriod*rationalFlux p q) y hper
    let E := jmLaurentAffineEnvelope q K (coeff p q) y
    let m := (∫ φ : PhaseCircle, log⁺ ‖f φ‖ ∂μ₀)/(q : ℝ)
    have hE₁ : E ≤ m + (C + (2*K : ℝ)*log 2) / (q : ℝ) := by
      simpa only [one_pow, mul_one] using hE.1
    have hE₂ : m ≤ E + (C + log ((2*K : ℝ)+1)) / (q : ℝ) := by
      simpa only [one_pow, mul_one] using hE.2
    change |L-m| ≤ log 2 / (q : ℝ) at hR
    have hq₀ : 0 ≤ (q : ℝ) := by positivity
    have ha₁ : 0 ≤ (2*K : ℝ)*log 2 := by positivity
    have ha₂ : 0 ≤ log ((2*K : ℝ)+1) := log_nonneg (le_add_of_nonneg_left (by positivity))
    have h₁ : (C + (2*K : ℝ)*log 2 + log 2) / (q : ℝ) ≤ err q :=
      div_le_div_of_nonneg_right (by dsimp [D]; linarith) hq₀
    have h₂ : (C + log ((2*K : ℝ)+1) + log 2) / (q : ℝ) ≤ err q :=
      div_le_div_of_nonneg_right (by dsimp [D]; linarith) hq₀
    change |L-I.sup' hI (fun i => c p q i + (jmModeSlope K i : ℝ)*y)| ≤ err q
    rw [← show E = I.sup' hI (fun i => c p q i + (jmModeSlope K i : ℝ)*y) from
      jmLaurentAffineEnvelope_eq_sup_modes q K (coeff p q) hyb]
    rw [add_div] at h₁ h₂
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hR).1], by linarith [(abs_le.mp hR).2]⟩
  · exact Icc_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2

private theorem jm_analytic_periodic_entry_bound {l r a : ℝ} (ha : 0 ≤ a)
    (hla : l < -a) (har : a < r) {A : ℂ → TransferMatrix}
    (hA : ContinuousOn A (analyticDetStrip l r))
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) :
    ∃ B : ℝ, ∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ B := by
  let K := Icc (0 : ℝ) PhasePeriod ×ℂ Icc (-a) a
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKsub : K ⊆ analyticDetStrip l r := by
    intro z hz
    obtain ⟨_, h₁, h₂⟩ := Complex.mem_reProdIm.mp hz
    exact ⟨hla.trans_le h₁,h₂.trans_lt har⟩
  have hKne : K.Nonempty := ⟨0, by simp [K, Complex.mem_reProdIm, phasePeriod_pos.out.le, ha]⟩
  obtain ⟨M,hM,hMmax⟩ := hK.exists_isMaxOn hKne (hA.mono hKsub).norm
  refine ⟨‖A M‖, ?_⟩
  intro z hz i j
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  let t : Ioc (0 : ℝ) (0+PhasePeriod) := AddCircle.equivIoc PhasePeriod 0 (z.re : PhaseCircle)
  let w : ℂ := ((t : ℝ) : ℂ)+(z.im : ℂ)*Complex.I
  have ht : (t : ℝ) ∈ Ioc (0 : ℝ) PhasePeriod := by simpa only [zero_add] using t.property
  have hw : w ∈ K := by
    rw [Complex.mem_reProdIm]
    exact ⟨by simpa [w, Complex.mul_re] using ⟨ht.1.le, ht.2⟩,
      by simpa [w, Complex.mul_im] using abs_le.mp hz⟩
  have hzi : z.im ∈ Ioo l r :=
    ⟨hla.trans_le (abs_le.mp hz).1, (abs_le.mp hz).2.trans_lt har⟩
  let B := analyticShiftCircleTransfer A z.im hzi hper
  have he := congrArg B (AddCircle.coe_equivIoc (p := PhasePeriod) (a := 0)
    (y := (z.re : PhaseCircle)))
  have hz' : (z.re : ℂ)+(z.im : ℂ)*Complex.I = z := by apply Complex.ext <;> simp
  have hAz : A w = A z := by
    simpa only [B, analyticShiftCircleTransfer_repr, w, t, hz'] using he
  exact (matrix_l2_entry_le _ _ _).trans (hAz ▸ (show ‖A w‖ ≤ ‖A M‖ from hMmax hw))

/-- At every interior height, an analytic periodic determinant-one cocycle
has integer right acceleration for irrational frequency (radians convention).
Uniform bounds on a smaller closed strip follow from compactness and period. -/
theorem jm_analytic_sl2_integer_acceleration_at {l r : ℝ}
    (A : ℂ → TransferMatrix)
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (hd : ∀ z ∈ analyticDetStrip l r, (A z).det = 1)
    {β : ℝ} (hβ : Irrational β) {x : ℝ} (hx : x ∈ Ioo l r) :
    ∃ j : ℤ, derivWithin (fun y => analyticShiftLyapunov A (PhasePeriod*β) y hper)
      (Ioi x) x = (j : ℝ) := by
  let W (z : ℂ) := z+(x : ℂ)*Complex.I
  let A' := A ∘ W
  let l' := l-x
  let r' := r-x
  have hw (z : ℂ) : (W z).im = z.im+x := by simp [W, Complex.mul_im]
  have hmaps (z : ℂ) (hz : z ∈ analyticDetStrip l' r') : W z ∈ analyticDetStrip l r := by
    change l' < z.im ∧ z.im < r' at hz
    change l < (W z).im ∧ (W z).im < r
    rw [hw]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA' : AnalyticOnNhd ℂ A' (analyticDetStrip l' r') := by
    intro z hz
    exact (hA _ (hmaps z hz)).comp (analyticAt_id.add analyticAt_const)
  have hper' : ∀ z ∈ analyticDetStrip l' r', A' (z+(PhasePeriod : ℂ)) = A' z := by
    intro z hz
    change A ((z + (PhasePeriod : ℂ)) + (x : ℂ)*Complex.I) = A (W z)
    rw [add_right_comm]
    exact hper _ (hmaps z hz)
  have hd' : ∀ z ∈ analyticDetStrip l' r', (A' z).det = 1 :=
    fun z hz => hd _ (hmaps z hz)
  let a := min (x-l) (r-x) / 2
  have ha : 0 < a := div_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)) (by norm_num)
  have hla : l' < -a := by dsimp [a, l']; linarith [min_le_left (x-l) (r-x), hx.1]
  have har : a < r' := by dsimp [a, r']; linarith [min_le_right (x-l) (r-x), hx.2]
  obtain ⟨B,hB⟩ := jm_analytic_periodic_entry_bound ha.le hla har hA'.continuousOn hper'
  have hab : a/2 < a := by linarith
  have h0 : |(0 : ℝ)| < a/2 := by simp [ha]
  obtain ⟨j,hj⟩ := jm_analytic_sl2_integer_acceleration hla har hab A' hA' hper' hd' hB hβ h0
  let L (y : ℝ) := analyticShiftLyapunov A (PhasePeriod*β) y hper
  let L' (y : ℝ) := analyticShiftLyapunov A' (PhasePeriod*β) y hper'
  have ht : L' =ᶠ[𝓝 0] (fun y => L (y+x)) := by
    have hnh : Ioo l' r' ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hnh] with y hy
    have hy' : y+x ∈ Ioo l r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hshift : analyticShiftCircleTransfer A' y hy hper' =
        analyticShiftCircleTransfer A (y+x) hy' hper := by
      funext φ
      obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
      rw [analyticShiftCircleTransfer_repr, analyticShiftCircleTransfer_repr]
      dsimp [A', W]
      rw [Complex.ofReal_add, add_mul, add_assoc]
    simp only [L', L, analyticShiftLyapunov, dite_eq_left hy, dite_eq_left hy', hshift]
  have he := ht.derivWithin_eq_of_nhds (s := Ioi 0)
  rw [show (fun y => L (y+x)) = (L <| · + x) from rfl, derivWithin_comp_add_const] at he
  have hs : x +ᵥ Ioi (0 : ℝ) = Ioi x := by
    ext y
    change (∃ z ∈ Ioi (0 : ℝ), x + z = y) ↔ x < y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact lt_add_of_pos_right _ hz
    · intro hy
      exact ⟨y-x, sub_pos.mpr hy, by ring⟩
  rw [hs, zero_add] at he
  exact ⟨j, he.symm.trans hj⟩

end ExtendedHarper
