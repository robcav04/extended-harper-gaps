import ExtendedHarper.ShiftedJacobiGrowth
import ExtendedHarper.HorizontalSubmean
import ExtendedHarper.RationalThoulessReal
import ExtendedHarper.ConvexShiftDerivativeBridge
import Mathlib.Analysis.Convex.Continuous

/-! Convexity of the actual undivided growth exponent in imaginary phase,
including at zero shift when real bonds can vanish. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1000000

def complexTransferProduct (C D x y s α : ℝ) (z : ℂ) : ℕ → ℂ → TransferMatrix
  | 0, _ => 1
  | n+1, t => undividedJacobiTransfer C D x y s α z
      (t + ((2*Real.pi*α*(n : ℝ) : ℝ) : ℂ)) * complexTransferProduct C D x y s α z n t

theorem complexTransferProduct_entire (C D x y s α : ℝ) (z : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (complexTransferProduct C D x y s α z n) univ := by
  have he : AnalyticOnNhd ℂ (undividedJacobiTransfer C D x y s α z) univ := by
    let l : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] TransferMatrix := LinearMap.id
    let L : (Fin 2 → Fin 2 → ℂ) →L[ℂ] TransferMatrix := ⟨l, l.continuous_of_finiteDimensional⟩
    intro t ht
    have hh : AnalyticAt ℂ (fun w : ℂ => fun i j : Fin 2 =>
        undividedJacobiTransfer C D x y s α z w i j) t :=
      analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mpr (fun j =>
        undividedJacobiTransfer_entire C D x y s α z i j t ht))
    exact (L.analyticAt _).comp hh
  induction n with
  | zero => exact analyticOnNhd_const
  | succ n ih =>
    intro t ht
    exact ((he _ (mem_univ _)).comp (analyticAt_id.add analyticAt_const)).mul (ih t ht)

theorem complexTransferProduct_periodic (C D x y s α : ℝ) (z : ℂ) (n : ℕ) (t : ℂ) :
    complexTransferProduct C D x y s α z n (t+(PhasePeriod : ℂ)) =
      complexTransferProduct C D x y s α z n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [complexTransferProduct,ih]
    rw [add_right_comm t (PhasePeriod : ℂ), undividedJacobiTransfer_add_period]

theorem complexTransferProduct_repr (C D x y s α ε : ℝ) (z : ℂ) (n : ℕ) (t : ℝ) :
    jacobiCocycleProduct (shiftedCircleTransfer C D x y s α ε z) (longitudinalRotation α 1)
      n (t : AddCircle PhasePeriod) =
    complexTransferProduct C D x y s α z n ((t : ℂ)+(ε : ℂ)*Complex.I) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [jacobiCocycleProduct, complexTransferProduct,ih,longitudinalRotation_nat_smul]
    unfold longitudinalRotation
    rw [← QuotientAddGroup.mk_add,shiftedCircleTransfer_repr,Complex.ofReal_add,
      Int.cast_natCast,add_right_comm (t : ℂ)]

private theorem phaseMean_eq_horizontal (g : TransferMatrix → ℝ)
    (C D x y s α ε : ℝ) (z : ℂ) (n : ℕ) :
    (∫ φ, g (jacobiCocycleProduct (shiftedCircleTransfer C D x y s α ε z)
      (longitudinalRotation α 1) n φ) ∂μ₀) =
      horizontalPhaseMean (fun t => g (complexTransferProduct C D x y s α z n t)) ε := by
  rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage PhasePeriod 0,
    zero_add,intervalIntegral.integral_of_le phasePeriod_pos.out.le,horizontalPhaseMean,
    integral_Icc_eq_integral_Ioc]
  simp only [PhasePeriod,smul_eq_mul,complexTransferProduct_repr]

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

theorem shiftedCircle_convex_growth {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ (α : ℝ) (z : ℂ), ∃ L : ℝ → ℝ,
      ConvexOn ℝ (Ioo (-δ) δ) L ∧
      L 0 = undividedLyapunov hC D x y s α z ∧
      ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun n : ℕ =>
        jacobiCocycleLogMean (shiftedCircleTransfer C D x y s α ε z)
          (longitudinalRotation α 1) n / n) atTop (𝓝 (L ε)) := by
  obtain ⟨δ,hδ,hdet⟩ := shiftedCircle_log_det_hypotheses hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro α z
  let S := Ioo (-δ) δ
  let A := shiftedCircleTransfer C D x y s α
  let A' (ε : ℝ) := A ε z
  let ω := longitudinalRotation α 1
  let f (n : ℕ) (ε : ℝ) := jacobiCocycleLogMean (A' ε) ω n
  have hA (ε : ℝ) : Continuous (A' ε) := continuous_shiftedCircleTransfer C D x y s α ε z
  have hdet' (ε : ℝ) (hε : ε ∈ S) := hdet α z ε (abs_lt.mpr hε)
  have hex (ε : ℝ) (hε : ε ∈ S) :
      ∃ l : ℝ, Tendsto (fun n : ℕ => f n ε / n) atTop (𝓝 l) :=
    shiftedCocycle_growth_limit (A' ε) ω (hA ε) (hdet' ε hε).1 (hdet' ε hε).2
  let L (ε : ℝ) := if h : ε ∈ S then (hex ε h).choose else 0
  have hL (ε : ℝ) (hε : ε ∈ S) : Tendsto (fun n : ℕ => f n ε / n) atTop (𝓝 (L ε)) := by
    simpa only [L,dite_eq_left hε] using (hex ε hε).choose_spec
  have hzero : (0 : ℝ) ∈ S := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hL0 : L 0 = undividedLyapunov hC D x y s α z := by
    apply tendsto_nhds_unique (hL 0 hzero)
    simp only [f,A',A,shiftedCircleTransfer_zero]
    exact tendsto_undividedLyapunov hC D x y s α z
  refine ⟨L,?_,hL0,hL⟩
  refine convexOn_of_pointwise_seq (convex_Ioo _ _) (f := fun n ε => f n ε / n) ?_ hL
  intro n
  have hfn : ConvexOn ℝ S (f n) := by
    let u (k : ℕ) (ε : ℝ) := ∫ φ, Real.log (max (verticalHeight k)
      ‖jacobiCocycleProduct (A' ε) ω n φ‖) ∂μ₀
    refine convexOn_of_pointwise_seq (convex_Ioo _ _) (f := u) ?_ ?_
    · intro k
      have hc := convex_horizontalPhaseMean_analytic_logNorm_clip
        (complexTransferProduct_entire C D x y s α z n)
        (complexTransferProduct_periodic C D x y s α z n) (verticalHeight_pos k)
      have he : u k = horizontalPhaseMean (fun t => Real.log (max (verticalHeight k)
          ‖complexTransferProduct C D x y s α z n t‖)) := by
        funext ε
        exact phaseMean_eq_horizontal (fun M => Real.log (max (verticalHeight k) ‖M‖))
          C D x y s α ε z n
      rw [he]
      exact hc.subset (subset_univ _) (convex_Ioo _ _)
    · intro ε hε
      let P := jacobiCocycleProduct (A' ε) ω n
      obtain ⟨ha,hi⟩ := hdet' ε hε
      refine tendsto_clipped_phase_logNorm P (continuous_jacobiCocycleProduct (hA ε) ω n) ?_
        (jacobiCocycleProduct_log_norm_integrable _ _ (hA ε) ha hi n)
      filter_upwards [jacobiCocycleProduct_det_ae_ne_zero (A' ε) ω ha n] with φ hφ
      intro hz
      exact hφ (by change (P φ).det = 0; rw [hz, Matrix.det_zero])
  refine ⟨convex_Ioo _ _,?_⟩
  intro u hu v hv a b ha hb hab
  have hh := hfn.2 hu hv ha hb hab
  simpa only [smul_eq_mul,mul_div_assoc,add_div] using
    div_le_div_of_nonneg_right hh (Nat.cast_nonneg n : 0 ≤ (n : ℝ))

#print axioms shiftedCircle_convex_growth

/-- The mean growth rate at a fixed imaginary phase shift. All uses below
are inside the common strip, where the defining limit is known to exist. -/
def shiftedLyapunov (C D x y s α : ℝ) (z : ℂ) (ε : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => jacobiCocycleLogMean
    (shiftedCircleTransfer C D x y s α ε z) (longitudinalRotation α 1) n / n)

theorem shiftedLyapunov_zero {C : ℝ} (hC : 0 < C) (D x y s α : ℝ) (z : ℂ) :
    shiftedLyapunov C D x y s α z 0 = undividedLyapunov hC D x y s α z := by
  unfold shiftedLyapunov
  simp only [shiftedCircleTransfer_zero]
  exact (tendsto_undividedLyapunov hC D x y s α z).limUnder_eq

theorem shiftedLyapunov_convex {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ (α : ℝ) (z : ℂ),
      ConvexOn ℝ (Ioo (-δ) δ) (shiftedLyapunov C D x y s α z) := by
  obtain ⟨δ,hδ,h⟩ := shiftedCircle_convex_growth hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro α z
  obtain ⟨L,hL,_,ht⟩ := h α z
  refine hL.congr ?_
  intro ε hε
  exact (ht ε hε).limUnder_eq.symm

/-- The convexity part of the Jitomirskaya–Marx extension. The
joint continuity assumption concerns only (arbitrarily small) nonreal shifts. -/
theorem continuousAt_undividedLyapunov_of_shifted {C : ℝ} (hC : 0 < C)
    (D x y s : ℝ) (p : ℝ × ℂ)
    (hshift : ∃ ρ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ρ →
      ContinuousAt (fun w : ℝ × ℂ => shiftedLyapunov C D x y s w.1 w.2 ε) p) :
    ContinuousAt (fun w : ℝ × ℂ => undividedLyapunov hC D x y s w.1 w.2) p := by
  obtain ⟨ρ,hρ,hρc⟩ := hshift
  obtain ⟨δ,hδ,hδc⟩ := shiftedLyapunov_convex hC D x y s
  let R := min ρ δ / 2
  have hR : 0 < R := div_pos (lt_min hρ hδ) (by norm_num)
  have hRρ : R < ρ := lt_of_lt_of_le (half_lt_self (lt_min hρ hδ)) (min_le_left _ _)
  have hRδ : R < δ := lt_of_lt_of_le (half_lt_self (lt_min hρ hδ)) (min_le_right _ _)
  have hsub : Icc (-R) R ⊆ Ioo (-δ) δ := fun _ hε =>
    ⟨(neg_lt_neg hRδ).trans_le hε.1,hε.2.trans_lt hRδ⟩
  let F (w : ℝ × ℂ) := shiftedLyapunov C D x y s w.1 w.2
  have h := jm_tendsto_at_zero_of_convex_nonzeroShift_limits (L := 𝓝 p) hR
    (F := F) (f := F p)
    (Eventually.of_forall fun w => (hδc w.1 w.2).subset hsub (convex_Icc _ _))
    ((hδc p.1 p.2).subset hsub (convex_Icc _ _))
    (fun ε hε hε0 => (hρc ε (abs_pos.mpr hε0) ((abs_le.mpr hε).trans_lt hRρ)).tendsto)
  simpa only [ContinuousAt,F,shiftedLyapunov_zero hC] using h

#print axioms shiftedLyapunov_convex
#print axioms continuousAt_undividedLyapunov_of_shifted
end ExtendedHarper
