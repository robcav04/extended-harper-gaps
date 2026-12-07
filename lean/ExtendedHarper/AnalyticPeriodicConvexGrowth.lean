import Mathlib.Analysis.Convex.Continuous
import ExtendedHarper.AnalyticPeriodicDetIntegrable
import ExtendedHarper.AnalyticStripLogNormConvex
import ExtendedHarper.ShiftedJacobiGrowth
import ExtendedHarper.HorizontalSubmean
import ExtendedHarper.PeriodicPhysicalBloch
import ExtendedHarper.RationalBlochLog
import ExtendedHarper.PeriodRadiusContinuity
import ExtendedHarper.RationalPotentialUpper
import ExtendedHarper.ConvexShiftDerivativeBridge

/-! Generic analytic phase-shift cocycles, their growth limits and convexity
on the whole strip, allowing the horizontal sampling circle to meet
determinant zeros. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem horiz_mem_strip {l r ε : ℝ} (hε : ε ∈ Ioo l r) (t : ℝ) :
    (t : ℂ)+(ε : ℂ)*Complex.I ∈ analyticDetStrip l r := by
  simpa [analyticDetStrip,Complex.mul_im] using hε

private theorem add_real_mem_strip {l r : ℝ} {z : ℂ} (hz : z ∈ analyticDetStrip l r) (t : ℝ) :
    z+(t : ℂ) ∈ analyticDetStrip l r := by
  simpa [analyticDetStrip] using hz

theorem analyticShift_periodic {l r : ℝ} (A : ℂ → TransferMatrix) (ε : ℝ)
    (hε : ε ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) :
    Function.Periodic (fun t : ℝ => A ((t : ℂ)+(ε : ℂ)*Complex.I)) PhasePeriod := by
  intro t
  change A (((t+PhasePeriod : ℝ) : ℂ)+(ε : ℂ)*Complex.I) = A ((t : ℂ)+(ε : ℂ)*Complex.I)
  rw [Complex.ofReal_add,add_right_comm]
  exact hper _ (horiz_mem_strip hε t)

/-- Horizontal sampling of a strip-holomorphic transfer matrix. -/
def analyticShiftCircleTransfer {l r : ℝ} (A : ℂ → TransferMatrix) (ε : ℝ)
    (hε : ε ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) :
    JacobiCocycle :=
  (analyticShift_periodic A ε hε hper).lift

theorem analyticShiftCircleTransfer_repr {l r : ℝ} (A : ℂ → TransferMatrix) (ε : ℝ)
    (hε : ε ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) (t : ℝ) :
    analyticShiftCircleTransfer A ε hε hper (t : 𝕋) = A ((t : ℂ)+(ε : ℂ)*Complex.I) :=
  Function.Periodic.lift_coe _ _

theorem analyticShiftCircleTransfer_continuous {l r : ℝ} {A : ℂ → TransferMatrix}
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r)) {ε : ℝ} (hε : ε ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) :
    Continuous (analyticShiftCircleTransfer A ε hε hper) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  have hmap : Continuous (fun t : ℝ => (t : ℂ)+(ε : ℂ)*Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hreal : Continuous (fun t : ℝ => A ((t : ℂ)+(ε : ℂ)*Complex.I)) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (hA _ (horiz_mem_strip hε t)).continuousAt.comp
        (f := fun u : ℝ => (u : ℂ)+(ε : ℂ)*Complex.I) hmap.continuousAt)
  change Continuous (fun t : ℝ => analyticShiftCircleTransfer A ε hε hper (t : 𝕋))
  simpa only [analyticShiftCircleTransfer_repr] using hreal

theorem analyticTransfer_det {U : Set ℂ} {A : ℂ → TransferMatrix}
    (hA : AnalyticOnNhd ℂ A U) : AnalyticOnNhd ℂ (fun z => (A z).det) U := by
  intro t ht
  have hE (i j : Fin 2) : AnalyticAt ℂ (fun z => A z i j) t := by
    let L : TransferMatrix →ₗ[ℂ] ℂ :=
      ⟨⟨fun M => M i j, fun P Q => rfl⟩, fun c P => rfl⟩
    let Lc : TransferMatrix →L[ℂ] ℂ := ⟨L,L.continuous_of_finiteDimensional⟩
    exact (Lc.analyticAt (A t)).comp (hA t ht)
  simp only [Matrix.det_fin_two]
  exact (hE 0 0 |>.mul (hE 1 1)).sub (hE 0 1 |>.mul (hE 1 0))

theorem analyticShiftCircleTransfer_log_det_hypotheses {l r : ℝ} {A : ℂ → TransferMatrix}
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hn : ∃ z ∈ analyticDetStrip l r, (A z).det ≠ 0)
    {ε : ℝ} (hε : ε ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) :
    (∀ᵐ φ ∂μ₀, (analyticShiftCircleTransfer A ε hε hper φ).det ≠ 0) ∧
    Integrable (fun φ => Real.log ‖(analyticShiftCircleTransfer A ε hε hper φ).det‖) μ₀ := by
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  let f := fun z => (A z).det
  have hfp (z : ℂ) (hz : z ∈ analyticDetStrip l r) :
      f (z+(PhasePeriod : ℂ)) = f z := congrArg Matrix.det (hper z hz)
  have hrepr (φ : 𝕋) :
      (analyticShiftCircleTransfer A ε hε hper φ).det =
        (analyticDet_horizontal_periodic hε hfp).lift φ := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [analyticShiftCircleTransfer_repr,Function.Periodic.lift_coe]
  simp_rw [hrepr]
  exact ⟨analyticDet_ae_ne_zero_addCircle (analyticTransfer_det hA) hn hε hfp,
    analyticDet_integrable_log_norm_addCircle (analyticTransfer_det hA) hε hfp⟩

/-- Growth rate at a fixed shift; shifts outside the analytic strip are
irrelevant and set to zero. The orbit is translated by ξ in phase units. -/
def analyticShiftLyapunov {l r : ℝ} (A : ℂ → TransferMatrix) (ξ ε : ℝ)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) : ℝ :=
  if hε : ε ∈ Ioo l r then limUnder atTop (fun n : ℕ =>
    jacobiCocycleLogMean (analyticShiftCircleTransfer A ε hε hper) (ξ : 𝕋) n / n)
  else 0

theorem analyticShiftLyapunov_tendsto {l r : ℝ} {A : ℂ → TransferMatrix}
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hn : ∃ z ∈ analyticDetStrip l r, (A z).det ≠ 0)
    (ξ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo l r)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) :
    Tendsto (fun n : ℕ =>
      jacobiCocycleLogMean (analyticShiftCircleTransfer A ε hε hper) (ξ : 𝕋) n / n)
      atTop (𝓝 (analyticShiftLyapunov A ξ ε hper)) := by
  obtain ⟨ha,hi⟩ := analyticShiftCircleTransfer_log_det_hypotheses hA hn hε hper
  obtain ⟨L,hL⟩ := shiftedCocycle_growth_limit _ (ξ : 𝕋)
    (analyticShiftCircleTransfer_continuous hA hε hper) ha hi
  simpa only [analyticShiftLyapunov,dite_eq_left hε,hL.limUnder_eq] using hL

/-- The analytic finite product (latest transfer on the left). -/
def analyticShiftProduct (A : ℂ → TransferMatrix) (ξ : ℝ) : ℕ → ℂ → TransferMatrix
  | 0, _ => 1
  | n+1, z => A (z + ((n : ℝ)*ξ : ℝ)) * analyticShiftProduct A ξ n z

theorem analyticShiftProduct_analytic {l r : ℝ} {A : ℂ → TransferMatrix}
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r)) (ξ : ℝ) (n : ℕ) :
    AnalyticOnNhd ℂ (analyticShiftProduct A ξ n) (analyticDetStrip l r) := by
  induction n with
  | zero => exact analyticOnNhd_const
  | succ n ih =>
    intro z hz
    have hmap : AnalyticAt ℂ (fun t : ℂ => t + (((n : ℝ)*ξ : ℝ) : ℂ)) z :=
      analyticAt_id.add analyticAt_const
    exact ((hA _ (add_real_mem_strip hz ((n : ℝ)*ξ))).comp
      (f := fun t : ℂ => t + (((n : ℝ)*ξ : ℝ) : ℂ)) hmap).mul (ih z hz)

theorem analyticShiftProduct_periodic {l r : ℝ} {A : ℂ → TransferMatrix}
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (ξ : ℝ) (n : ℕ) (z : ℂ) (hz : z ∈ analyticDetStrip l r) :
    analyticShiftProduct A ξ n (z+(PhasePeriod : ℂ)) = analyticShiftProduct A ξ n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [analyticShiftProduct,ih]
    rw [add_right_comm z (PhasePeriod : ℂ),hper _ (add_real_mem_strip hz ((n : ℝ)*ξ))]

theorem analyticShiftProduct_repr {l r : ℝ} {A : ℂ → TransferMatrix}
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (ξ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo l r) (n : ℕ) (t : ℝ) :
    jacobiCocycleProduct (analyticShiftCircleTransfer A ε hε hper) (ξ : 𝕋) n (t : 𝕋) =
      analyticShiftProduct A ξ n ((t : ℂ)+(ε : ℂ)*Complex.I) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [jacobiCocycleProduct, analyticShiftProduct,ih]
    have hs : n • (ξ : 𝕋) = (((n : ℝ)*ξ : ℝ) : 𝕋) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [hs,← QuotientAddGroup.mk_add,analyticShiftCircleTransfer_repr,Complex.ofReal_add,
      add_right_comm (t : ℂ)]

private theorem analyticShift_phaseMean_eq_horizontal {l r : ℝ} {A : ℂ → TransferMatrix}
    (g : TransferMatrix → ℝ)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (ξ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo l r) (n : ℕ) :
    (∫ φ, g (jacobiCocycleProduct (analyticShiftCircleTransfer A ε hε hper)
      (ξ : 𝕋) n φ) ∂μ₀) =
      horizontalPhaseMean (fun t => g (analyticShiftProduct A ξ n t)) ε := by
  rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage PhasePeriod 0,
    zero_add,intervalIntegral.integral_of_le phasePeriod_pos.out.le,horizontalPhaseMean,
    integral_Icc_eq_integral_Ioc]
  simp only [PhasePeriod,smul_eq_mul,analyticShiftProduct_repr]

private theorem convexOn_of_pointwise_seq {S : Set ℝ} (hS : Convex ℝ S)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, ConvexOn ℝ S (f n))
    (h : ∀ ε ∈ S, Tendsto (fun n => f n ε) atTop (𝓝 (g ε))) : ConvexOn ℝ S g := by
  refine ⟨hS, ?_⟩
  intro u hu v hv a b ha hb hab
  exact le_of_tendsto_of_tendsto (h _ (hS hu hv ha hb hab))
    (((h _ hu).const_smul a).add ((h _ hv).const_smul b))
    (Eventually.of_forall fun n => (hf n).2 hu hv ha hb hab)

private theorem tendsto_clipped_phase_logNorm (P : AddCircle PhasePeriod → TransferMatrix)
    (hP : Continuous P) (hNZ : ∀ᵐ φ ∂μ₀, P φ ≠ 0)
    (hInt : Integrable (fun φ => Real.log ‖P φ‖) μ₀) :
    Tendsto (fun k : ℕ => ∫ φ, Real.log (max (verticalHeight k) ‖P φ‖) ∂μ₀)
      atTop (𝓝 (∫ φ, Real.log ‖P φ‖ ∂μ₀)) := by
  obtain ⟨ψ,_,hψ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hP.norm.continuousOn
  let B := Real.log (max 1 ‖P ψ‖)
  have hB : 0 ≤ B := Real.log_nonneg (le_max_left _ _)
  refine tendsto_integral_of_dominated_convergence (fun φ => |Real.log ‖P φ‖|+B)
    (fun k => ?_) (hInt.abs.add (integrable_const B)) ?_ ?_
  · exact ((continuous_const.max hP.norm).log
      (fun _ => ((verticalHeight_pos k).trans_le (le_max_left _ _)).ne')).aestronglyMeasurable
  · intro k
    filter_upwards [hNZ] with φ hφ
    have hk : verticalHeight k ≤ 1 :=
      (verticalHeight_antitone (Nat.zero_le k)).trans (by simp [verticalHeight])
    have hlo := Real.log_le_log (norm_pos_iff.mpr hφ) (le_max_right (verticalHeight k) ‖P φ‖)
    have hhi : Real.log (max (verticalHeight k) ‖P φ‖) ≤ B :=
      Real.log_le_log ((verticalHeight_pos k).trans_le (le_max_left _ _))
        (max_le_max hk (hψ (Set.mem_univ _)))
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [neg_abs_le (Real.log ‖P φ‖),abs_nonneg (Real.log ‖P φ‖)]
  · filter_upwards [hNZ] with φ hφ
    have hh := verticalHeight_tendsto.max (tendsto_const_nhds (x := ‖P φ‖))
    rw [max_eq_right (norm_nonneg _)] at hh
    exact hh.log (norm_ne_zero_iff.mpr hφ)

/-- Convexity of the unnormalized Lyapunov exponent as the horizontal
circle is displaced within the analytic strip. -/
theorem analyticShiftLyapunov_convex {l r : ℝ} {A : ℂ → TransferMatrix}
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hn : ∃ z ∈ analyticDetStrip l r, (A z).det ≠ 0)
    (ξ : ℝ) (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) :
    ConvexOn ℝ (Ioo l r) (fun ε => analyticShiftLyapunov A ξ ε hper) := by
  let S := Ioo l r
  let f (n : ℕ) (ε : ℝ) :=
    if hε : ε ∈ S then jacobiCocycleLogMean (analyticShiftCircleTransfer A ε hε hper) (ξ : 𝕋) n
    else 0
  have hL (ε : ℝ) (hε : ε ∈ S) : Tendsto (fun n : ℕ => f n ε / n) atTop
      (𝓝 (analyticShiftLyapunov A ξ ε hper)) := by
    simpa only [f,dite_eq_left hε] using analyticShiftLyapunov_tendsto hA hn ξ hε hper
  refine convexOn_of_pointwise_seq (convex_Ioo _ _) (f := fun n ε => f n ε / n) ?_ hL
  intro n
  have hfn : ConvexOn ℝ S (f n) := by
    let u (k : ℕ) (ε : ℝ) :=
      horizontalPhaseMean (fun t => Real.log (max (verticalHeight k)
        ‖analyticShiftProduct A ξ n t‖)) ε
    refine convexOn_of_pointwise_seq (convex_Ioo _ _) (f := u) ?_ ?_
    · intro k
      exact convexOn_horizontalPhaseMean_analytic_logNorm_clip (convex_Ioo _ _)
        (verticalHeight_pos k) (analyticShiftProduct_analytic hA ξ n)
        (analyticShiftProduct_periodic hper ξ n)
    · intro ε hε
      change ε ∈ S at hε
      let B := analyticShiftCircleTransfer A ε hε hper
      let P := jacobiCocycleProduct B (ξ : 𝕋) n
      have hB := analyticShiftCircleTransfer_continuous hA hε hper
      obtain ⟨ha,hi⟩ := analyticShiftCircleTransfer_log_det_hypotheses hA hn hε hper
      have hz : ∀ᵐ φ ∂μ₀, P φ ≠ 0 := by
        filter_upwards [jacobiCocycleProduct_det_ae_ne_zero B (ξ : 𝕋) ha n] with φ hφ
        intro hz
        exact hφ (by change (P φ).det = 0; rw [hz, Matrix.det_zero])
      have hconv := tendsto_clipped_phase_logNorm P (continuous_jacobiCocycleProduct hB _ n)
        hz (jacobiCocycleProduct_log_norm_integrable B (ξ : 𝕋) hB ha hi n)
      simp only [f,dite_eq_left hε,jacobiCocycleLogMean]
      refine hconv.congr' ?_
      exact Eventually.of_forall (fun k => analyticShift_phaseMean_eq_horizontal
        (fun M => Real.log (max (verticalHeight k) ‖M‖)) hper ξ hε n)
  refine ⟨convex_Ioo _ _,?_⟩
  intro u hu v hv a b ha hb hab
  have hh := hfn.2 hu hv ha hb hab
  simpa only [smul_eq_mul,mul_div_assoc,add_div] using
    div_le_div_of_nonneg_right hh (Nat.cast_nonneg n : 0 ≤ (n : ℝ))

end ExtendedHarper
