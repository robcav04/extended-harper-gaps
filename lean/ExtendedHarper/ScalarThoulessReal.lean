import Mathlib.Topology.Semicontinuity.Defs
import ExtendedHarper.ScalarThoulessLimit
import ExtendedHarper.RealBoundary
import ExtendedHarper.RationalVerticalLog
import ExtendedHarper.FluxSiteContinuity

/-! Real-axis comparison for the ordinary divided scalar Jacobi cocycle.
The comparison is on all four entries, not just the Dirichlet determinant. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Topology Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate
set_option maxHeartbeats 900000

local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem dirichletTransfer_vertical_entry (b : ℕ → ℂ) (left : ℂ) (V : ℕ → ℝ)
    (z : ℂ) (hb : ∀ j, b j ≠ 0) (n : ℕ) (i j : Fin 2) :
    ‖dirichletTransfer b left V (z.re : ℂ) (n+2) i j‖ ≤
      ‖dirichletTransfer b left V z (n+2) i j‖ := by
  have hquot (c : ℕ → ℂ) (W : ℕ → ℝ) (k : ℕ) (d : ℂ) :
      ‖dirichletDet c W (z.re : ℂ) k / d‖ ≤
        ‖dirichletDet c W z k / d‖ := by
    simp only [norm_div]
    exact div_le_div_of_nonneg_right (dirichletDet_vertical_norm c W z k)
      (norm_nonneg d)
  fin_cases j
  · fin_cases i
    · change ‖dirichletTransfer b left V (z.re : ℂ) (n+2) 0 0‖ ≤
        ‖dirichletTransfer b left V z (n+2) 0 0‖
      simp only [dirichletTransfer_entry_eq_quotient b left V _ hb]
      exact hquot _ _ _ _
    · change ‖dirichletTransfer b left V (z.re : ℂ) (n+1+1) 1 0‖ ≤
        ‖dirichletTransfer b left V z (n+1+1) 1 0‖
      simp only [dirichletTransfer_lower_entry_eq_quotient b left V _ hb]
      exact hquot _ _ _ _
  · change ‖dirichletTransfer b left V (z.re : ℂ) (n+1+1) i 1‖ ≤
      ‖dirichletTransfer b left V z (n+1+1) i 1‖
    simp only [dirichletTransfer_secondColumn_entry, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hb' : ∀ j, b (j+1) ≠ 0 := fun j => hb _
    fin_cases i
    · change ‖dirichletTransfer _ _ _ (z.re : ℂ) (n+1) 0 0‖ ≤
        ‖dirichletTransfer _ _ _ z (n+1) 0 0‖
      simp only [dirichletTransfer_entry_eq_quotient _ _ _ _ hb']
      exact hquot _ _ _ _
    · change ‖dirichletTransfer _ _ _ (z.re : ℂ) (n+1) 1 0‖ ≤
        ‖dirichletTransfer _ _ _ z (n+1) 1 0‖
      simp only [dirichletTransfer_lower_entry_eq_quotient _ _ _ _ hb']
      exact hquot _ _ _ _

theorem dirichletTransfer_vertical_norm (b : ℕ → ℂ) (left : ℂ) (V : ℕ → ℝ)
    (z : ℂ) (hb : ∀ j, b j ≠ 0) (n : ℕ) :
    ‖dirichletTransfer b left V (z.re : ℂ) (n+2)‖ ≤
      8 * ‖dirichletTransfer b left V z (n+2)‖ := by
  let A := dirichletTransfer b left V (z.re : ℂ) (n+2)
  let B := dirichletTransfer b left V z (n+2)
  have h : ‖transferHilbert A‖ ≤ ‖transferHilbert B‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ => ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      (dirichletTransfer_vertical_entry b left V z hb n p.1 p.2) 2
  calc
    ‖A‖ ≤ 4 * ‖transferHilbert A‖ := matrix_norm_le_four_transferHilbert _
    _ ≤ 4 * ‖transferHilbert B‖ := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 8 * ‖B‖ := by linarith [transferHilbert_norm_le B]

private theorem divided_det_ae (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (z : ℂ) (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) :
    ∀ᵐ φ ∂μ₀, (dividedJacobiCocycle b V ω z φ).det ≠ 0 := by
  have hT : MeasurePreserving (fun φ : 𝕋 => φ-ω) μ₀ μ₀ := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μ₀ (-ω)
  have hp : ∀ᵐ φ ∂μ₀, b (φ-ω) ≠ 0 := hT.quasiMeasurePreserving.ae
    (p := fun φ => b φ ≠ 0) hb
  filter_upwards [hb,hp] with φ hφ hp'
  change (dividedJacobiStep (b φ) (b (φ-ω)) (V φ) z).det ≠ 0
  rw [dividedJacobiStep_det hφ]
  exact div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hp') hφ

theorem dividedCocycle_vertical_mean (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (z : ℂ) (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) (n : ℕ)
    (hr : Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω (z.re : ℂ)) ω (n+2) φ‖) μ₀)
    (hz : Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω z) ω (n+2) φ‖) μ₀) :
    jacobiCocycleLogMean (dividedJacobiCocycle b V ω (z.re : ℂ)) ω (n+2) ≤
      jacobiCocycleLogMean (dividedJacobiCocycle b V ω z) ω (n+2) + Real.log 8 := by
  have hshift (j : ℕ) : ∀ᵐ φ : 𝕋 ∂μ₀, b (φ+j • ω) ≠ 0 :=
    (measurePreserving_add_right μ₀ (j • ω)).quasiMeasurePreserving.ae
      (p := fun φ : 𝕋 => b φ ≠ 0) hb
  have hd (w : ℂ) := jacobiCocycleProduct_det_ae_ne_zero
    (dividedJacobiCocycle b V ω w) ω (divided_det_ae b V ω w hb) (n+2)
  have hpoint : ∀ᵐ φ ∂μ₀, Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω (z.re : ℂ)) ω (n+2) φ‖ ≤
      Real.log ‖jacobiCocycleProduct (dividedJacobiCocycle b V ω z) ω (n+2) φ‖ +
        Real.log 8 := by
    filter_upwards [ae_all_iff.mpr hshift,hd (z.re : ℂ),hd z] with φ hφ hdr hdz
    have hn {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det ≠ 0) : 0 < ‖M‖ :=
      norm_pos_iff.mpr (fun hm => h (hm ▸ Matrix.det_zero (n := Fin 2)))
    rw [add_comm (Real.log ‖jacobiCocycleProduct (dividedJacobiCocycle b V ω z)
      ω (n+2) φ‖), ← Real.log_mul (show (8 : ℝ) ≠ 0 by norm_num) (hn hdz).ne']
    apply Real.log_le_log (hn hdr)
    rw [← dirichletTransfer_eq_cocycleProduct b V ω φ (z.re : ℂ) (n+2),
      ← dirichletTransfer_eq_cocycleProduct b V ω φ z (n+2)]
    exact dirichletTransfer_vertical_norm _ _ _ z hφ n
  have h := integral_mono_ae hr (hz.add (integrable_const (Real.log 8))) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add hz (integrable_const (Real.log 8))] at h
  simpa only [jacobiCocycleLogMean, integral_const, probReal_univ, one_smul] using h

/-- The finite comparison survives normalized Haar averaging in the large-scale limit. -/
theorem dividedCocycle_vertical_growth_le (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (z : ℂ) (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) {Lreal Lz : ℝ}
    (hr : ∀ n, Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω (z.re : ℂ)) ω (n+2) φ‖) μ₀)
    (hz : ∀ n, Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω z) ω (n+2) φ‖) μ₀)
    (hreal : Tendsto (fun n : ℕ =>
      jacobiCocycleLogMean (dividedJacobiCocycle b V ω (z.re : ℂ)) ω n / (n : ℝ))
      atTop (𝓝 Lreal))
    (hoff : Tendsto (fun n : ℕ =>
      jacobiCocycleLogMean (dividedJacobiCocycle b V ω z) ω n / (n : ℝ))
      atTop (𝓝 Lz)) :
    Lreal ≤ Lz := by
  have hf : Tendsto (fun n : ℕ => Real.log 8 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto
        (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul (Real.log 8)
  have H := hoff.add hf
  rw [add_zero] at H
  apply le_of_tendsto_of_tendsto hreal H
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have he : n = n-2+2 := by omega
  rw [he, ← add_div]
  exact div_le_div_of_nonneg_right
    (dividedCocycle_vertical_mean b V ω z hb (n-2) (hr _) (hz _))
    (Nat.cast_nonneg _)

/-- Continuous representative before dividing by the right bond. -/
def unscaledScalarCocycle (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ) :
    JacobiCocycle := fun φ => !![z-(V φ : ℂ), -conj (b (φ-ω)); b φ, 0]

theorem unscaledScalarCocycle_continuous_joint (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (ω : 𝕋) (cb : Continuous b) (cV : Continuous V) :
    Continuous (fun w : ℂ × 𝕋 => unscaledScalarCocycle b V ω w.1 w.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · exact continuous_fst.sub (Complex.continuous_ofReal.comp (cV.comp continuous_snd))
  · exact (Complex.continuous_conj.comp (cb.comp (continuous_snd.sub continuous_const))).neg
  · exact cb.comp continuous_snd
  · exact continuous_const

theorem unscaledScalarCocycle_det (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ)
    (φ : 𝕋) : (unscaledScalarCocycle b V ω z φ).det = conj (b (φ-ω)) * b φ := by
  simp [unscaledScalarCocycle, Matrix.det_fin_two]

theorem dividedScalarProduct_normalization (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (z : ℂ) (n : ℕ) (φ : 𝕋) :
    jacobiCocycleProduct (dividedJacobiCocycle b V ω z) ω n φ =
      (∏ j ∈ Finset.range n, (b (φ+j • ω))⁻¹) •
        jacobiCocycleProduct (unscaledScalarCocycle b V ω z) ω n φ := by
  induction n with
  | zero => simp [jacobiCocycleProduct]
  | succ n ih =>
      rw [jacobiCocycleProduct, ih, jacobiCocycleProduct, Finset.prod_range_succ]
      change (b (φ+n • ω))⁻¹ • unscaledScalarCocycle b V ω z (φ+n • ω) * _ = _
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm
        ((b (φ+n • ω))⁻¹)]

private theorem unscaled_det_data (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) (hi : Integrable (fun φ => Real.log ‖b φ‖) μ₀) :
    let A := unscaledScalarCocycle b V ω z
    (∀ᵐ φ ∂μ₀, (A φ).det ≠ 0) ∧ Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ := by
  have hT : MeasurePreserving (fun φ : 𝕋 => φ-ω) μ₀ μ₀ := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μ₀ (-ω)
  have hp : ∀ᵐ φ ∂μ₀, b (φ-ω) ≠ 0 := hT.quasiMeasurePreserving.ae
    (p := fun φ => b φ ≠ 0) hb
  constructor
  · filter_upwards [hb,hp] with φ hφ hp'
    rw [unscaledScalarCocycle_det]
    exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hp') hφ
  · let f (φ : 𝕋) := Real.log ‖b φ‖
    have hI : Integrable (f ∘ fun φ : 𝕋 => φ-ω) μ₀ :=
      hT.integrable_comp_of_integrable (show Integrable f μ₀ from hi)
    apply (hI.add hi).congr
    filter_upwards [hb,hp] with φ hφ hp'
    simp only [unscaledScalarCocycle_det, norm_mul, Complex.norm_conj, Pi.add_apply]
    exact (Real.log_mul (norm_ne_zero_iff.mpr hp') (norm_ne_zero_iff.mpr hφ)).symm

theorem dividedScalarProduct_log_integrable (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (z : ℂ) (cb : Continuous b) (cV : Continuous V)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) (hi : Integrable (fun φ => Real.log ‖b φ‖) μ₀) (n : ℕ) :
    Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω z) ω n φ‖) μ₀ ∧
    jacobiCocycleLogMean (dividedJacobiCocycle b V ω z) ω n =
      jacobiCocycleLogMean (unscaledScalarCocycle b V ω z) ω n -
      (n : ℝ) * ∫ φ, Real.log ‖b φ‖ ∂μ₀ := by
  let A := unscaledScalarCocycle b V ω z
  let F (φ : 𝕋) := Real.log ‖jacobiCocycleProduct A ω n φ‖
  let f (φ : 𝕋) := Real.log ‖b φ‖
  have hc : Continuous A := (unscaledScalarCocycle_continuous_joint b V ω cb cV).comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨hd, hdi⟩ := unscaled_det_data b V ω z hb hi
  have hF : Integrable F μ₀ := jacobiCocycleProduct_log_norm_integrable A ω hc hd hdi n
  have hT (j : ℕ) := measurePreserving_add_right μ₀ (j • ω)
  have hshift (j : ℕ) : ∀ᵐ φ : 𝕋 ∂μ₀, b (φ+j • ω) ≠ 0 :=
    (hT j).quasiMeasurePreserving.ae (p := fun φ : 𝕋 => b φ ≠ 0) hb
  have hI (j : ℕ) : Integrable (f ∘ fun φ : 𝕋 => φ+j • ω) μ₀ :=
    (hT j).integrable_comp_of_integrable (show Integrable f μ₀ from hi)
  let S (φ : 𝕋) := ∑ j ∈ Finset.range n, f (φ+j • ω)
  have hS : Integrable S μ₀ := integrable_finsetSum _ (fun j _ => hI j)
  have he : (fun φ => Real.log ‖jacobiCocycleProduct (dividedJacobiCocycle b V ω z)
      ω n φ‖) =ᵐ[μ₀] fun φ => F φ - S φ := by
    filter_upwards [ae_all_iff.mpr hshift, jacobiCocycleProduct_det_ae_ne_zero A ω hd n]
      with φ hφ hP
    rw [dividedScalarProduct_normalization, norm_smul, Real.log_mul]
    · rw [norm_prod, Real.log_prod]
      · simp [F, A, S, f, norm_inv, Real.log_inv, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
      · exact fun j _ => norm_ne_zero_iff.mpr (inv_ne_zero (hφ j))
    · exact norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hφ j))
    · exact norm_ne_zero_iff.mpr (fun hm => hP (by rw [show
        jacobiCocycleProduct A ω n φ = 0 from hm, Matrix.det_zero]))
  refine ⟨(hF.sub hS).congr he.symm, ?_⟩
  change (∫ φ, Real.log ‖jacobiCocycleProduct (dividedJacobiCocycle b V ω z)
    ω n φ‖ ∂μ₀) = (∫ φ, F φ ∂μ₀) - (n : ℝ) * ∫ φ, f φ ∂μ₀
  rw [integral_congr_ae he, integral_sub hF hS]
  congr 1
  dsimp only [S]
  have hJ (j : ℕ) : Integrable (fun φ : 𝕋 => f (φ+j • ω)) μ₀ := hI j
  rw [integral_finsetSum _ (fun j _ => hJ j)]
  simp_rw [integral_add_right_eq_self (μ := μ₀) f]
  simp [nsmul_eq_mul]

def unscaledScalarLyapunov (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ) : ℝ :=
  sInf ((fun n : ℕ => jacobiCocycleLogMean (unscaledScalarCocycle b V ω z) ω n /
    (n : ℝ)) '' Set.Ici 1)

def dividedScalarLyapunov (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ) : ℝ :=
  unscaledScalarLyapunov b V ω z - ∫ φ, Real.log ‖b φ‖ ∂μ₀

theorem unscaledScalarLyapunov_growth (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ)
    (cb : Continuous b) (cV : Continuous V)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) (hi : Integrable (fun φ => Real.log ‖b φ‖) μ₀) :
    Tendsto (fun n : ℕ => jacobiCocycleLogMean (unscaledScalarCocycle b V ω z) ω n / (n : ℝ))
      atTop (𝓝 (unscaledScalarLyapunov b V ω z)) := by
  let A := unscaledScalarCocycle b V ω z
  obtain ⟨hd, hdi⟩ := unscaled_det_data b V ω z hb hi
  have hc : Continuous A := (unscaledScalarCocycle_continuous_joint b V ω cb cV).comp
    (continuous_const.prodMk continuous_id)
  let hInt := jacobiCocycleProduct_log_norm_integrable A ω hc hd hdi
  have hzero (n : ℕ) : ∀ᵐ φ ∂μ₀, jacobiCocycleProduct A ω n φ ≠ 0 :=
    (jacobiCocycleProduct_det_ae_ne_zero A ω hd n).mono fun φ hx hm =>
      hx (by rw [hm, Matrix.det_zero])
  simpa only [unscaledScalarLyapunov, Subadditive.lim, A] using
    jacobiCocycleLogMean_has_growth_rate A ω hInt hzero
      (jacobiCocycleLogMean_div_bddBelow A ω hc hd hdi)

theorem dividedScalarLyapunov_growth (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ)
    (cb : Continuous b) (cV : Continuous V)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) (hi : Integrable (fun φ => Real.log ‖b φ‖) μ₀) :
    Tendsto (fun n : ℕ => jacobiCocycleLogMean (dividedJacobiCocycle b V ω z) ω n / (n : ℝ))
      atTop (𝓝 (dividedScalarLyapunov b V ω z)) := by
  apply (unscaledScalarLyapunov_growth b V ω z cb cV hb hi).sub_const
    (∫ φ, Real.log ‖b φ‖ ∂μ₀) |>.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [(dividedScalarProduct_log_integrable b V ω z cb cV hb hi n).2, sub_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem dividedScalarLyapunov_vertical_le (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ)
    (cb : Continuous b) (cV : Continuous V)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) (hi : Integrable (fun φ => Real.log ‖b φ‖) μ₀) :
    dividedScalarLyapunov b V ω (z.re : ℂ) ≤ dividedScalarLyapunov b V ω z :=
  dividedCocycle_vertical_growth_le b V ω z hb
    (fun n => (dividedScalarProduct_log_integrable b V ω (z.re : ℂ) cb cV hb hi (n+2)).1)
    (fun n => (dividedScalarProduct_log_integrable b V ω z cb cV hb hi (n+2)).1)
    (dividedScalarLyapunov_growth b V ω (z.re : ℂ) cb cV hb hi)
    (dividedScalarLyapunov_growth b V ω z cb cV hb hi)

private theorem unscaledProduct_continuous_joint (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (ω : 𝕋) (cb : Continuous b) (cV : Continuous V) (n : ℕ) :
    Continuous (fun w : ℂ × 𝕋 => jacobiCocycleProduct
      (unscaledScalarCocycle b V ω w.1) ω n w.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [jacobiCocycleProduct]
    exact ((unscaledScalarCocycle_continuous_joint b V ω cb cV).comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))).mul ih

private theorem scalarLogIntegral_usc (P : ℂ × 𝕋 → Matrix (Fin 2) (Fin 2) ℂ)
    (hP : Continuous P) (hNZ : ∀ z, ∀ᵐ φ ∂μ₀, P (z,φ) ≠ 0)
    (hInt : ∀ z, Integrable (fun φ => Real.log ‖P (z,φ)‖) μ₀) :
    UpperSemicontinuous (fun z => ∫ φ, Real.log ‖P (z,φ)‖ ∂μ₀) := by
  let g (k : ℕ) (w : ℂ × 𝕋) := Real.log (max (verticalHeight k) ‖P w‖)
  have hg (k : ℕ) : Continuous (g k) :=
    (continuous_const.max hP.norm).log
      (fun _ => ((verticalHeight_pos k).trans_le (le_max_left _ _)).ne')
  have hgI (k : ℕ) (z : ℂ) : Integrable (fun φ => g k (z,φ)) μ₀ :=
    ((hg k).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hG (k : ℕ) : Continuous (fun z => ∫ φ, g k (z,φ) ∂μ₀) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ₀) (hg k)
        (isCompact_univ (X := 𝕋)))
  have hle (k : ℕ) (z : ℂ) :
      (∫ φ, Real.log ‖P (z,φ)‖ ∂μ₀) ≤ ∫ φ, g k (z,φ) ∂μ₀ := by
    apply integral_mono_ae (hInt z) (hgI k z)
    filter_upwards [hNZ z] with φ hφ
    exact Real.log_le_log (norm_pos_iff.mpr hφ) (le_max_right _ _)
  rw [upperSemicontinuous_iff]
  intro z
  rw [upperSemicontinuousAt_iff]
  intro a ha
  have hc : Continuous (fun φ : 𝕋 => ‖P (z,φ)‖) :=
    hP.norm.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ψ,_,hψ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  let B := Real.log (max 1 ‖P (z,ψ)‖)
  have hB : 0 ≤ B := Real.log_nonneg (le_max_left _ _)
  have ht : Tendsto (fun k => ∫ φ, g k (z,φ) ∂μ₀) atTop
      (𝓝 (∫ φ, Real.log ‖P (z,φ)‖ ∂μ₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun φ => |Real.log ‖P (z,φ)‖|+B)
      (fun k => (hgI k z).aestronglyMeasurable) ((hInt z).abs.add (integrable_const B)) ?_ ?_
    · intro k
      filter_upwards [hNZ z] with φ hφ
      have h0 : verticalHeight k ≤ 1 :=
        (verticalHeight_antitone (Nat.zero_le k)).trans (by simp [verticalHeight])
      have hlo := Real.log_le_log (norm_pos_iff.mpr hφ) (le_max_right (verticalHeight k) _)
      have hhi : g k (z,φ) ≤ B :=
        Real.log_le_log ((verticalHeight_pos k).trans_le (le_max_left _ _))
          (max_le_max h0 (hψ (Set.mem_univ _)))
      change Real.log ‖P (z,φ)‖ ≤ g k (z,φ) at hlo
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le (Real.log ‖P (z,φ)‖),
        abs_nonneg (Real.log ‖P (z,φ)‖)]
    · filter_upwards [hNZ z] with φ hφ
      have hh := verticalHeight_tendsto.max (tendsto_const_nhds (x := ‖P (z,φ)‖))
      rw [max_eq_right (norm_nonneg _)] at hh
      exact hh.log (norm_ne_zero_iff.mpr hφ)
  obtain ⟨k,hk⟩ := ((tendsto_order.mp ht).2 a ha).exists
  exact (((hG k).continuousAt.tendsto).eventually (gt_mem_nhds hk)).mono
    fun w hw => (hle k w).trans_lt hw

theorem unscaledScalarLyapunov_usc (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (cb : Continuous b) (cV : Continuous V)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) (hi : Integrable (fun φ => Real.log ‖b φ‖) μ₀) :
    UpperSemicontinuous (unscaledScalarLyapunov b V ω) := by
  let A := unscaledScalarCocycle b V ω
  have hc (z : ℂ) : Continuous (A z) := (unscaledScalarCocycle_continuous_joint b V ω cb cV).comp
    (continuous_const.prodMk continuous_id)
  have hD (z : ℂ) := unscaled_det_data b V ω z hb hi
  have hI (z : ℂ) := jacobiCocycleProduct_log_norm_integrable (A z) ω (hc z) (hD z).1 (hD z).2
  have hzero (z : ℂ) (n : ℕ) : ∀ᵐ φ ∂μ₀, jacobiCocycleProduct (A z) ω n φ ≠ 0 :=
    (jacobiCocycleProduct_det_ae_ne_zero (A z) ω (hD z).1 n).mono fun φ hx hm =>
      hx (by rw [hm, Matrix.det_zero])
  rw [upperSemicontinuous_iff]
  intro z
  rw [upperSemicontinuousAt_iff]
  intro a ha
  have hlim := unscaledScalarLyapunov_growth b V ω z cb cV hb hi
  obtain ⟨n,hn,hna⟩ := ((eventually_gt_atTop (0 : ℕ)).and ((tendsto_order.mp hlim).2 a ha)).exists
  have hlog : UpperSemicontinuous (fun w => jacobiCocycleLogMean (A w) ω n) :=
    scalarLogIntegral_usc (fun w => jacobiCocycleProduct (A w.1) ω n w.2)
      (unscaledProduct_continuous_joint b V ω cb cV n) (fun w => hzero w n)
      (fun w => hI w n)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : jacobiCocycleLogMean (A z) ω n < a * (n : ℝ) := (div_lt_iff₀ hnR).mp hna
  filter_upwards [upperSemicontinuous_iff.mp hlog z _ he] with w hw
  have hbdd := jacobiCocycleLogMean_div_bddBelow (A w) ω (hc w) (hD w).1 (hD w).2
  change sInf ((fun k : ℕ => jacobiCocycleLogMean (A w) ω k / (k : ℝ)) '' Set.Ici 1) < a
  exact (csInf_le (hbdd.mono (Set.image_subset_range _ _))
    ⟨n, Nat.one_le_iff_ne_zero.mpr hn.ne', rfl⟩).trans_lt ((div_lt_iff₀ hnR).mpr hw)

theorem dividedScalarLyapunov_vertical_tendsto (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (E : ℝ) (cb : Continuous b) (cV : Continuous V)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) (hi : Integrable (fun φ => Real.log ‖b φ‖) μ₀) :
    Tendsto (fun n => dividedScalarLyapunov b V ω (verticalEnergy E n)) atTop
      (𝓝 (dividedScalarLyapunov b V ω (E : ℂ))) := by
  let m := ∫ φ, Real.log ‖b φ‖ ∂μ₀
  let L := dividedScalarLyapunov b V ω
  have hE : Tendsto (verticalEnergy E) atTop (𝓝 (E : ℂ)) := by
    have HH := Complex.continuous_ofReal.continuousAt.tendsto.comp verticalHeight_tendsto
    change Tendsto (fun n : ℕ => (E : ℂ) + (verticalHeight n : ℂ) * Complex.I)
      atTop (𝓝 (E : ℂ))
    simpa only [Function.comp_apply, Complex.ofReal_zero, zero_mul, add_zero] using
      (HH.mul_const Complex.I).const_add (E : ℂ)
  have hlo (n : ℕ) : L (E : ℂ) ≤ L (verticalEnergy E n) := by
    simpa [L, verticalEnergy, Complex.mul_re] using
      dividedScalarLyapunov_vertical_le b V ω (verticalEnergy E n) cb cV hb hi
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hlo n), ?_⟩
  intro a ha
  have hu := unscaledScalarLyapunov_usc b V ω cb cV hb hi
  have hlt : unscaledScalarLyapunov b V ω (E : ℂ) < a + m := by
    change unscaledScalarLyapunov b V ω (E : ℂ) - m < a at ha
    linarith
  have hh := upperSemicontinuous_iff.mp hu (E : ℂ) (a+m) hlt
  filter_upwards [hE.eventually hh] with n hn
  change unscaledScalarLyapunov b V ω (verticalEnergy E n) - m < a
  linarith

/-- The scalar Thouless formula on the real axis for the southeast
divided transfer. Equality in the extended line proves the potential is finite. -/
theorem southeastThouless_real (α C D x y s E : ℝ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) :
    let t := restoringHops C D x y s
    let b (φ : 𝕋) := diagonalBond α t φ 0
    let V (φ : 𝕋) := eastwardSiteEnergy α t φ 0
    let ω := longitudinalRotation α 1
    let L := dividedScalarLyapunov b V ω (E : ℂ)
    Tendsto (fun n => jacobiCocycleLogMean (southeastCocycle C D x y s α (E : ℂ))
      ω n / (n : ℝ)) atTop (𝓝 L) ∧
    siteLogPotential (siteEnergyMeasure (hamiltonian α t)
      (hamiltonian_selfAdjoint α t)) E = ((L + Real.log C : ℝ) : EReal) := by
  intro t b V ω L
  have hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0 := by
    filter_upwards [restoringCircleBond_ae_ne_zero hC D x s α] with φ hφ
    apply norm_ne_zero_iff.mp
    change ‖diagonalBond α (restoringHops C D x y s) φ 0‖ ≠ 0
    rw [restoringDiagonalBond_norm]
    exact norm_ne_zero_iff.mpr hφ
  have hlog : Integrable (fun φ => Real.log ‖b φ‖) μ₀ := by
    change Integrable (fun φ : 𝕋 =>
      Real.log ‖diagonalBond α (restoringHops C D x y s) φ 0‖) μ₀
    simp_rw [restoringDiagonalBond_norm]
    exact restoringCircleBond_log_integrable C D x s α
  have hc : Continuous b := by
    change Continuous (fun φ : 𝕋 => diagonalBond α t φ 0)
    unfold diagonalBond eastwardWeight
    exact (continuous_const.add (((fourier 1).continuous.const_mul _).const_mul _)).add
      (((fourier 2).continuous.const_mul _).const_mul _)
  have hV : Continuous V := eastwardSite_continuous_phase α t 0
  refine ⟨dividedScalarLyapunov_growth b V ω _ hc hV hb hlog, ?_⟩
  let ν := siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)
  have hEq (n : ℕ) :
      siteLogPotentialOffReal ν (verticalEnergy E n) =
        dividedScalarLyapunov b V ω (verticalEnergy E n) + Real.log C := by
    have hl := southeastThouless_offReal_limit α C D x y s hC hD hx hs
      (verticalEnergy_im_ne_zero E n)
    have hg := dividedScalarLyapunov_growth b V ω (verticalEnergy E n) hc hV hb hlog
    have he := tendsto_nhds_unique hl hg
    change siteLogPotentialOffReal ν (verticalEnergy E n) - Real.log C =
      dividedScalarLyapunov b V ω (verticalEnergy E n) at he
    linarith
  have hL := (dividedScalarLyapunov_vertical_tendsto b V ω E hc hV hb hlog).add_const
    (Real.log C)
  have hE := continuous_coe_real_ereal.continuousAt.tendsto.comp hL
  have hU := siteLogPotential_vertical_tendsto (E := E) ν (fluxSite_support t α)
  apply tendsto_nhds_unique hU
  exact hE.congr (fun n => by simp only [Function.comp_apply, hEq n])

end ExtendedHarper
