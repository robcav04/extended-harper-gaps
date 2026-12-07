import ExtendedHarper.AnalyticPeriodicConvexGrowth
import ExtendedHarper.JMTraceTruncation

/-! Recentering the complex phase of a periodic analytic cocycle. The
rational orbit uses the identical real rotation, and the phase slice
below is identified before taking its finite products or Lyapunov limit. -/

noncomputable section
namespace ExtendedHarper

open Set
open scoped Matrix Matrix.Norms.L2Operator

local notation "PhaseCircle" => AddCircle PhasePeriod

/-- Translate the vertical center without changing horizontal phase. -/
def jmRecenterCocycle (A : ℂ → TransferMatrix) (y : ℝ) : ℂ → TransferMatrix :=
  fun z => A (z + (y : ℂ)*Complex.I)

theorem jm_recenter_im (y : ℝ) (z : ℂ) :
    (z+(y : ℂ)*Complex.I).im = z.im+y := by simp [Complex.mul_im]

theorem jm_recenter_mem_strip_iff {l r y : ℝ} (z : ℂ) :
    z+(y : ℂ)*Complex.I ∈ analyticDetStrip l r ↔ z ∈ analyticDetStrip (l-y) (r-y) := by
  change (l < (z+(y : ℂ)*Complex.I).im ∧ (z+(y : ℂ)*Complex.I).im < r) ↔
    (l-y < z.im ∧ z.im < r-y)
  rw [jm_recenter_im]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith, by linarith⟩

theorem jm_recenter_analytic {l r : ℝ} {A : ℂ → TransferMatrix}
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r)) (y : ℝ) :
    AnalyticOnNhd ℂ (jmRecenterCocycle A y) (analyticDetStrip (l-y) (r-y)) := by
  intro z hz
  have hin : AnalyticAt ℂ (fun w : ℂ => w+(y : ℂ)*Complex.I) z :=
    analyticAt_id.add analyticAt_const
  change AnalyticAt ℂ (A ∘ fun w : ℂ => w+(y : ℂ)*Complex.I) z
  exact (hA _ ((jm_recenter_mem_strip_iff z).mpr hz)).comp (f := fun w : ℂ => w+(y : ℂ)*Complex.I) hin

theorem jm_recenter_periodic_global {A : ℂ → TransferMatrix}
    (hper : Function.Periodic A (PhasePeriod : ℂ)) (y : ℝ) :
    Function.Periodic (jmRecenterCocycle A y) (PhasePeriod : ℂ) := by
  intro z
  unfold jmRecenterCocycle
  rw [add_right_comm, hper]

theorem jm_recenter_det_one {l r : ℝ} {A : ℂ → TransferMatrix}
    (hd : ∀ z ∈ analyticDetStrip l r, (A z).det = 1)
    (y : ℝ) (z : ℂ) (hz : z ∈ analyticDetStrip (l-y) (r-y)) :
    (jmRecenterCocycle A y z).det = 1 := hd _ ((jm_recenter_mem_strip_iff z).mpr hz)

theorem jm_recenter_periodTrace (A : ℂ → TransferMatrix) (p : ℤ) (q : ℕ)
    (y : ℝ) (z : ℂ) :
    jmAnalyticPeriodTrace (jmRecenterCocycle A y) p q z =
      jmAnalyticPeriodTrace A p q (z+(y : ℂ)*Complex.I) := by
  unfold jmAnalyticPeriodTrace
  congr 1
  let ξ := PhasePeriod * rationalFlux p q
  have h (n : ℕ) :
      analyticDetOrbitProduct (jmRecenterCocycle A y)
          (fun j : ℕ => z+((j : ℝ)*ξ : ℝ)) n =
        analyticDetOrbitProduct A
          (fun j : ℕ => z+(y : ℂ)*Complex.I+((j : ℝ)*ξ : ℝ)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [analyticDetOrbitProduct, analyticDetOrbitProduct, ih]
      congr 1
      unfold jmRecenterCocycle
      rw [add_right_comm]
  exact h q

/-- Uniform norm on each closed thinner band, proved on a compact
fundamental rectangle and transferred by periodic phase representatives. -/
theorem jm_periodic_uniform_norm_on_closed_band {l r c d : ℝ}
    (hl : l < c) (hcd : c ≤ d) (hr : d < r)
    {A : ℂ → TransferMatrix} (hA : ContinuousOn A (analyticDetStrip l r))
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, z.im ∈ Icc c d → ‖A z‖ ≤ B := by
  let K := Icc (0 : ℝ) PhasePeriod ×ℂ Icc c d
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKsub : K ⊆ analyticDetStrip l r := by
    intro z hz
    obtain ⟨_, h₁, h₂⟩ := Complex.mem_reProdIm.mp hz
    exact ⟨hl.trans_le h₁,h₂.trans_lt hr⟩
  have hKne : K.Nonempty :=
    ⟨(c : ℂ)*Complex.I, by simp [K, Complex.mem_reProdIm, Complex.mul_re, Complex.mul_im,
      phasePeriod_pos.out.le, hcd]⟩
  obtain ⟨M,hM,hMmax⟩ := hK.exists_isMaxOn hKne (hA.mono hKsub).norm
  refine ⟨‖A M‖,norm_nonneg _,?_⟩
  intro z hz
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  let t : Ioc (0 : ℝ) (0+PhasePeriod) := AddCircle.equivIoc PhasePeriod 0 (z.re : PhaseCircle)
  let w : ℂ := ((t : ℝ) : ℂ)+(z.im : ℂ)*Complex.I
  have ht : (t : ℝ) ∈ Ioc (0 : ℝ) PhasePeriod := by simpa only [zero_add] using t.property
  have hw : w ∈ K := by
    rw [Complex.mem_reProdIm]
    exact ⟨by simpa [w, Complex.mul_re] using ⟨ht.1.le, ht.2⟩,
      by simpa [w, Complex.mul_im] using hz⟩
  have hzi : z.im ∈ Ioo l r := ⟨hl.trans_le hz.1,hz.2.trans_lt hr⟩
  let B := analyticShiftCircleTransfer A z.im hzi hper
  have he := congrArg B (AddCircle.coe_equivIoc (p := PhasePeriod) (a := 0)
    (y := (z.re : PhaseCircle)))
  have hz' : (z.re : ℂ)+(z.im : ℂ)*Complex.I = z := by apply Complex.ext <;> simp
  have hAz : A w = A z := by
    simpa only [B, analyticShiftCircleTransfer_repr, w, t, hz'] using he
  exact hAz ▸ (show ‖A w‖ ≤ ‖A M‖ from hMmax hw)

/-- The rational phase convention in the trace is exactly the frequency
used by the analytic shifted product. -/
theorem jm_periodTrace_eq_shiftProduct_trace (A : ℂ → TransferMatrix)
    (p : ℤ) (q : ℕ) (z : ℂ) :
    jmAnalyticPeriodTrace A p q z =
      (analyticShiftProduct A (PhasePeriod * rationalFlux p q) q z).trace := by
  unfold jmAnalyticPeriodTrace
  congr 1
  generalize PhasePeriod * rationalFlux p q = ξ
  induction q with
  | zero => rfl
  | succ n ih => rw [analyticDetOrbitProduct, analyticShiftProduct, ih]

/-- In particular the recentered analytic period trace on the real line
equals the trace of the original phase-circle monodromy at height y. -/
theorem jm_recenter_periodTrace_real_eq_circleTrace {l r : ℝ} (A : ℂ → TransferMatrix)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (p : ℤ) (q : ℕ) {y : ℝ} (hy : y ∈ Ioo l r) (x : ℝ) :
    jmAnalyticPeriodTrace (jmRecenterCocycle A y) p q x =
      (jacobiCocycleProduct (analyticShiftCircleTransfer A y hy hper)
        ((PhasePeriod * rationalFlux p q : ℝ) : PhaseCircle) q (x : PhaseCircle)).trace := by
  rw [jm_recenter_periodTrace, jm_periodTrace_eq_shiftProduct_trace,
    analyticShiftProduct_repr hper (PhasePeriod * rationalFlux p q) hy q x]

end ExtendedHarper
