import ExtendedHarper.OffRealTransferBound
import ExtendedHarper.JacobiAveragedMoments
import ExtendedHarper.FloorBridge

/-! Off-axis scalar Thouless limit at fixed frequency. The convergence
of the physical Dirichlet distributions is separated from the
transfer estimates. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Topology Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def offRealKernel (E : ℂ) (e : ℝ) : ℝ := Real.log ‖E - (e : ℂ)‖

theorem offRealKernel_continuous {E : ℂ} (hE : E.im ≠ 0) :
    Continuous (offRealKernel E) :=
  (continuous_const.sub Complex.continuous_ofReal).norm.log fun e =>
    norm_ne_zero_iff.mpr fun he => hE (by simpa using congrArg Complex.im (sub_eq_zero.mp he))

def complexDirichletAverage (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (n : ℕ)
    (f : ℝ → ℝ) : ℝ :=
  (∫ φ, ∑ j : Fin n, f ((finiteComplexJacobi_isHermitian
    (fun k => b (φ+k • ω)) (fun k => V (φ+k • ω)) n).eigenvalues j) ∂μ₀) / (n : ℝ)

theorem complexDirichletAverage_log (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (E : ℂ) (hE : E.im ≠ 0) (n : ℕ) :
    complexDirichletAverage b V ω n (offRealKernel E) =
      (∫ φ, Real.log ‖dirichletDet (fun j => b (φ+j • ω))
        (fun j => V (φ+j • ω)) E n‖ ∂μ₀)/(n : ℝ) := by
  unfold complexDirichletAverage
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun φ => (dirichletDet_log_offReal
    (fun j => b (φ+j • ω)) (fun j => V (φ+j • ω)) E hE n).2.symm

def entryLogMean (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋) (E : ℂ) (n : ℕ) : ℝ :=
  ∫ φ, Real.log ‖jacobiCocycleProduct (dividedJacobiCocycle b V ω E) ω n φ 0 0‖ ∂μ₀

theorem entryLogMean_div_offReal (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (cb : Continuous b) (cV : Continuous V) (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0)
    (hlog : Integrable (fun φ => Real.log ‖b φ‖) μ₀) {E : ℂ} (hE : E.im ≠ 0)
    {n : ℕ} (hn : n ≠ 0) :
    entryLogMean b V ω E n / (n : ℝ) =
      complexDirichletAverage b V ω n (offRealKernel E) -
        ∫ φ, Real.log ‖b φ‖ ∂μ₀ := by
  unfold entryLogMean
  rw [dirichlet_log_cocycle_entry_mean_offReal b V cb cV ω E hE n hb hlog,
    complexDirichletAverage_log b V ω E hE n, sub_div, mul_comm (n : ℝ),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn)]

set_option maxHeartbeats 400000 in
/-- Both bounds are independent of the phase and of the number of sites. -/
theorem cocycle_offReal_log_error_ae (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) {E : ℂ} (hE : E.im ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ φ, ‖b φ‖ ≤ B) (n : ℕ) :
    ∀ᵐ φ ∂μ₀,
      let P := jacobiCocycleProduct (dividedJacobiCocycle b V ω E) ω (n+2) φ
      0 ≤ Real.log ‖P‖ - Real.log ‖P 0 0‖ ∧
        Real.log ‖P‖ - Real.log ‖P 0 0‖ ≤ Real.log (8*(1+B*|E.im|⁻¹)^2) := by
  have hT (j : ℕ) : MeasurePreserving (fun φ : 𝕋 => φ+j • ω) μ₀ μ₀ :=
    measurePreserving_add_right μ₀ _
  have hshift (j : ℕ) : ∀ᵐ φ : 𝕋 ∂μ₀, b (φ+j • ω) ≠ 0 :=
    (hT j).quasiMeasurePreserving.ae (p := fun φ : 𝕋 => b φ ≠ 0) hb
  filter_upwards [ae_all_iff.mpr hshift] with φ hφ
  rw [← dirichletTransfer_eq_cocycleProduct b V ω φ E (n+2)]
  exact dirichletTransfer_offReal_log_error _ _ _ hE hφ hB
    (hbound (φ-ω)) (fun j => hbound (φ+j • ω)) n

local instance : MeasurableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin 2 → Fin 2 → ℂ))

local instance : BorelSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (BorelSpace (Fin 2 → Fin 2 → ℂ))

private theorem dividedCocycle_measurable (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (cb : Continuous b) (cV : Continuous V) (ω : 𝕋) (E : ℂ) :
    Measurable (dividedJacobiCocycle b V ω E) := by
  change Measurable (fun φ : 𝕋 => fun i j : Fin 2 =>
    dividedJacobiCocycle b V ω E φ i j)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hb : Measurable (fun φ : 𝕋 => (b φ)⁻¹) := cb.measurable.inv
  have hp : Measurable (fun φ : 𝕋 => -conj (b (φ-ω))) :=
    (Complex.continuous_conj.comp (cb.comp (continuous_id.sub continuous_const))).measurable.neg
  have hv : Measurable (fun φ : 𝕋 => E - (V φ : ℂ)) :=
    (continuous_const.sub (Complex.continuous_ofReal.comp cV)).measurable
  fin_cases i <;> fin_cases j
  · exact hb.mul hv
  · exact hb.mul hp
  · exact hb.mul cb.measurable
  · exact hb.mul measurable_const

private theorem dividedCocycleProduct_measurable (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (cb : Continuous b) (cV : Continuous V) (ω : 𝕋) (E : ℂ) (n : ℕ) :
    Measurable (jacobiCocycleProduct (dividedJacobiCocycle b V ω E) ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((dividedCocycle_measurable b V cb cV ω E).comp
      ((continuous_id.add continuous_const).measurable)).mul ih

set_option maxHeartbeats 400000 in
/-- The entry logarithm is integrable even when the continuous bond
sampler has cuts, because its only singular term is the sum of log bonds. -/
theorem dirichlet_log_entry_integrable_offReal (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (cb : Continuous b) (cV : Continuous V) (ω : 𝕋) (E : ℂ) (hE : E.im ≠ 0) (n : ℕ)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) (hlog : Integrable (fun φ => Real.log ‖b φ‖) μ₀) :
    Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω E) ω n φ 0 0‖) μ₀ := by
  let D (φ : 𝕋) := dirichletDet (fun j => b (φ+j • ω)) (fun j => V (φ+j • ω)) E n
  let f (φ : 𝕋) := Real.log ‖b φ‖
  have hD (φ : 𝕋) : D φ ≠ 0 := (dirichletDet_log_offReal _ _ E hE n).1
  have hA : Continuous (fun φ : 𝕋 =>
      dirichletMatrix (fun j => b (φ+j • ω)) (fun j => V (φ+j • ω)) E n) := by
    apply continuous_matrix
    intro i j
    simp only [dirichletMatrix, Reflection.tilingMatrix, Matrix.of_apply, zero_add]
    split_ifs
    · exact continuous_const.sub
        (Complex.continuous_ofReal.comp (cV.comp (continuous_id.add continuous_const)))
    · exact (cb.comp (continuous_id.add continuous_const)).neg
    · exact (Complex.continuous_conj.comp (cb.comp (continuous_id.add continuous_const))).neg
    · exact continuous_const
  have hc : Continuous D := hA.matrix_det
  have hi : Integrable (fun φ => Real.log ‖D φ‖) μ₀ :=
    (hc.norm.log fun φ => norm_ne_zero_iff.mpr (hD φ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hT (j : ℕ) : MeasurePreserving (fun φ : 𝕋 => φ+j • ω) μ₀ μ₀ :=
    measurePreserving_add_right μ₀ _
  have hfi : Integrable f μ₀ := hlog
  have hshift (j : ℕ) : ∀ᵐ φ : 𝕋 ∂μ₀, b (φ+j • ω) ≠ 0 :=
    (hT j).quasiMeasurePreserving.ae (p := fun φ : 𝕋 => b φ ≠ 0) hb
  have hsum (j : ℕ) : Integrable (fun φ : 𝕋 => f (φ+j • ω)) μ₀ := by
    change Integrable (f ∘ fun φ : 𝕋 => φ+j • ω) μ₀
    exact (hT j).integrable_comp_of_integrable hfi
  have hg : Integrable (fun φ : 𝕋 => ∑ j ∈ Finset.range n, f (φ+j • ω)) μ₀ :=
    integrable_finsetSum (Finset.range n) (fun j _ => hsum j)
  apply (hi.sub hg).congr
  filter_upwards [ae_all_iff.mpr hshift] with φ hφ
  rw [← dirichletTransfer_eq_cocycleProduct b V ω φ E n]
  exact (dirichletTransfer_log_entry _ _ _ _ hφ n (hD φ)).symm

theorem cocycle_log_norm_integrable_offReal_succ_succ
    (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (cb : Continuous b) (cV : Continuous V) (ω : 𝕋)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) (hlog : Integrable (fun φ => Real.log ‖b φ‖) μ₀)
    {E : ℂ} (hE : E.im ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ φ, ‖b φ‖ ≤ B) (n : ℕ) :
    Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω E) ω (n+2) φ‖) μ₀ := by
  let P := jacobiCocycleProduct (dividedJacobiCocycle b V ω E) ω (n+2)
  let g (φ : 𝕋) := Real.log ‖P φ 0 0‖
  let K := Real.log (8*(1+B*|E.im|⁻¹)^2)
  have hg : Integrable g μ₀ :=
    dirichlet_log_entry_integrable_offReal b V cb cV ω E hE (n+2) hb hlog
  have hdom : Integrable (fun φ => |g φ| + K) μ₀ := hg.abs.add (integrable_const K)
  have hm : Measurable (fun φ => Real.log ‖P φ‖) :=
    Real.measurable_log.comp (dividedCocycleProduct_measurable b V cb cV ω E (n+2)).norm
  apply hdom.mono' hm.aestronglyMeasurable
  filter_upwards [cocycle_offReal_log_error_ae b V ω hb hE hB hbound n] with φ hφ
  change 0 ≤ Real.log ‖P φ‖ - g φ ∧ Real.log ‖P φ‖ - g φ ≤ K at hφ
  change ‖Real.log ‖P φ‖‖ ≤ |g φ|+K
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [abs_le.mp (le_refl |g φ|), hφ.1, hφ.2]

theorem cocycle_offReal_mean_log_error (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0) {E : ℂ} (hE : E.im ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ φ, ‖b φ‖ ≤ B) (n : ℕ)
    (hLog : Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω E) ω (n+2) φ‖) μ₀)
    (hEntry : Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω E) ω (n+2) φ 0 0‖) μ₀) :
    let L := jacobiCocycleLogMean (dividedJacobiCocycle b V ω E) ω (n+2)
    let D := entryLogMean b V ω E (n+2)
    0 ≤ L - D ∧ L - D ≤ Real.log (8*(1+B*|E.im|⁻¹)^2) := by
  intro L D
  let f (φ : 𝕋) := Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω E) ω (n+2) φ‖
  let g (φ : 𝕋) := Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω E) ω (n+2) φ 0 0‖
  let C := Real.log (8*(1+B*|E.im|⁻¹)^2)
  have hf : Integrable f μ₀ := hLog
  have hg : Integrable g μ₀ := hEntry
  have hbnd : ∀ᵐ φ ∂μ₀, 0 ≤ f φ - g φ ∧ f φ - g φ ≤ C :=
    cocycle_offReal_log_error_ae b V ω hb hE hB hbound n
  change 0 ≤ (∫ φ, f φ ∂μ₀) - (∫ φ, g φ ∂μ₀) ∧
    (∫ φ, f φ ∂μ₀) - (∫ φ, g φ ∂μ₀) ≤ C
  rw [← integral_sub hf hg]
  refine ⟨integral_nonneg_of_ae (hbnd.mono fun _ hx => hx.1), ?_⟩
  change (∫ φ, (f - g) φ ∂μ₀) ≤ C
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae (hf.sub hg) (integrable_const C) (hbnd.mono fun _ hx => hx.2)

/-- The scalar Thouless formula off the real axis, from the convergence of the finite
Dirichlet counts for continuous coefficients. -/
theorem scalarThouless_offReal_limit (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (ω : 𝕋)
    (cb : Continuous b) (cV : Continuous V) (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0)
    (hlog : Integrable (fun φ => Real.log ‖b φ‖) μ₀)
    {E : ℂ} (hE : E.im ≠ 0) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ φ, ‖b φ‖ ≤ B)
    (hLog : ∀ n, Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω E) ω (n+2) φ‖) μ₀)
    (hEntry : ∀ n, Integrable (fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω E) ω n φ 0 0‖) μ₀)
    (ν : Measure ℝ)
    (hWeak : Tendsto (fun n => complexDirichletAverage b V ω n (offRealKernel E))
      atTop (𝓝 (∫ e, offRealKernel E e ∂ν))) :
    Tendsto (fun n => jacobiCocycleLogMean (dividedJacobiCocycle b V ω E) ω n / (n : ℝ))
      atTop (𝓝 ((∫ e, offRealKernel E e ∂ν) - ∫ φ, Real.log ‖b φ‖ ∂μ₀)) := by
  let A := dividedJacobiCocycle b V ω E
  let m := ∫ φ, Real.log ‖b φ‖ ∂μ₀
  let C := Real.log (8*(1+B*|E.im|⁻¹)^2)
  let d (n : ℕ) := entryLogMean b V ω E n/(n : ℝ)
  let x (n : ℕ) := jacobiCocycleLogMean A ω n/(n : ℝ)
  have hd : Tendsto d atTop (𝓝 ((∫ e, offRealKernel E e ∂ν) - m)) := by
    apply (hWeak.sub_const m).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (entryLogMean_div_offReal b V ω cb cV hb hlog hE hn.ne').symm
  have hc : Tendsto (fun n : ℕ => C/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto
        (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul C
  have hu : Tendsto (fun n : ℕ => d n + C/(n : ℝ)) atTop
      (𝓝 ((∫ e, offRealKernel E e ∂ν) - m)) := by
    simpa only [add_zero] using hd.add hc
  have hfin : ∀ᶠ k : ℕ in atTop, d k ≤ x k ∧ x k ≤ d k + C/(k : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have he : k = k-2+2 := by omega
    rw [he]
    obtain ⟨hl, hu'⟩ := cocycle_offReal_mean_log_error b V ω hb hE hB hbound
        (k-2) (hLog _) (hEntry _)
    let p : ℝ := ((k-2+2 : ℕ) : ℝ)
    have hp : 0 ≤ p := Nat.cast_nonneg _
    change entryLogMean b V ω E (k-2+2) / p ≤ jacobiCocycleLogMean A ω (k-2+2) / p ∧
      jacobiCocycleLogMean A ω (k-2+2) / p ≤ entryLogMean b V ω E (k-2+2) / p + C / p
    change 0 ≤ jacobiCocycleLogMean A ω (k-2+2) - entryLogMean b V ω E (k-2+2) at hl
    change jacobiCocycleLogMean A ω (k-2+2) - entryLogMean b V ω E (k-2+2) ≤ C at hu'
    rw [← add_div]
    exact ⟨div_le_div_of_nonneg_right (sub_nonneg.mp hl) hp,
      div_le_div_of_nonneg_right (by linarith) hp⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hd hu
    (hfin.mono fun _ h => h.1) (hfin.mono fun _ h => h.2)

theorem dirichletDet_eq_of_same_moduli {b c : ℕ → ℂ}
    (h : ∀ i, ‖b i‖ = ‖c i‖) (V : ℕ → ℝ) (E : ℂ) (n : ℕ) :
    dirichletDet b V E n = dirichletDet c V E n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [dirichletDet_zero]
  | one => simp only [dirichletDet_one]
  | more n h₀ h₁ =>
    have hprod : b n * conj (b n) = c n * conj (c n) := by
      simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, h n]
    simp only [dirichletDet_recurrence, h₀, h₁, hprod]

private theorem finiteComplexJacobi_ofReal (b V : ℕ → ℝ) (n : ℕ) :
    finiteComplexJacobi (fun j => (b j : ℂ)) V n =
      (realJacobiFiniteMatrix b V n).map Complex.ofRealHom := by
  ext i j
  simp only [finiteComplexJacobi, realJacobiFiniteMatrix, Reflection.tilingMatrix,
    Matrix.of_apply, Matrix.map_apply, Complex.conj_ofReal]
  split_ifs <;> simp

/-- Matching finite eigenvalue multisets of the ordinary complex cut
and the real modulus cut, retaining algebraic multiplicities even at cuts. -/
theorem complex_eigenvalues_modulus_multiset (b : ℕ → ℂ) (V : ℕ → ℝ) (n : ℕ) :
    (Finset.univ : Finset (Fin n)).val.map (finiteComplexJacobi_isHermitian b V n).eigenvalues =
      (Finset.univ : Finset (Fin n)).val.map (jacobiFiniteEigenvalues (fun j => ‖b j‖) V n) := by
  let c : ℕ → ℝ := fun j => ‖b j‖
  have hn (j : ℕ) : ‖b j‖ = ‖(c j : ℂ)‖ := by simp [c]
  have hchar : (finiteComplexJacobi b V n).charpoly =
      ((realJacobiFiniteMatrix c V n).charpoly.map Complex.ofRealHom) := by
    rw [← Matrix.charpoly_map, ← finiteComplexJacobi_ofReal]
    apply Polynomial.funext
    intro E
    rw [← dirichletDet_eq_eval_charpoly, ← dirichletDet_eq_eval_charpoly]
    exact dirichletDet_eq_of_same_moduli hn V E n
  have hr := congrArg Polynomial.roots hchar
  let hS := finiteComplexJacobi_isHermitian b V n
  let hR := realJacobiFiniteMatrix_isHermitian c V n
  rw [hS.roots_charpoly_eq_eigenvalues,
    hR.splits_charpoly.roots_map_of_injective Complex.ofReal_injective,
    hR.roots_charpoly_eq_eigenvalues] at hr
  have he := congrArg (Multiset.map Complex.re) hr
  simpa [Multiset.map_map, Function.comp_def, c, jacobiFiniteEigenvalues, hS, hR] using he

theorem complexDirichletAverage_eq_eastward (α : ℝ) (t : Hoppings)
    (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (hb : ∀ φ, ‖b φ‖ = ‖eastwardBond α t φ 0‖)
    (hV : ∀ φ, V φ = eastwardSiteEnergy α t φ 0) (n : ℕ) (f : ℝ → ℝ) :
    complexDirichletAverage b V (longitudinalRotation α 1) n f =
      rowAveragedEmpiricalTest α t n f := by
  let ω := longitudinalRotation α 1
  have hVφ (φ : 𝕋) : (fun j : ℕ => V (φ+j • ω)) = eastwardFiniteSite α t φ := by
    funext j
    rw [hV, show j • ω = longitudinalRotation α (j : ℤ) from longitudinalRotation_nat_smul α j]
    exact ((eastwardModulusRow_samples α t φ (j : ℤ)).1).symm
  have hbφ (φ : 𝕋) : (fun j : ℕ => ‖b (φ+j • ω)‖) = eastwardFiniteBond α t φ := by
    funext j
    rw [hb, show j • ω = longitudinalRotation α (j : ℤ) from longitudinalRotation_nat_smul α j]
    exact ((eastwardModulusRow_samples α t φ (j : ℤ)).2).symm
  have hsum (φ : 𝕋) :
      (∑ j : Fin n, f ((finiteComplexJacobi_isHermitian
        (fun k => b (φ+k • ω)) (fun k => V (φ+k • ω)) n).eigenvalues j)) =
      ∑ j : Fin n, f (eastwardCompressedEigenvalues α t n φ j) := by
    have h := complex_eigenvalues_modulus_multiset
      (fun k => b (φ+k • ω)) (fun k => V (φ+k • ω)) n
    rw [hVφ, hbφ] at h
    have hsum := congrArg (fun q : Multiset ℝ => (q.map f).sum)
      (h.trans (eastwardCompressedEigenvalues_multiset α t n φ).symm)
    rw [hVφ φ]
    simpa only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using hsum
  unfold complexDirichletAverage rowAveragedEmpiricalTest rowEmpiricalTest
  change (∫ φ, ∑ j : Fin n, f ((finiteComplexJacobi_isHermitian
      (fun k => b (φ+k • ω)) (fun k => V (φ+k • ω)) n).eigenvalues j) ∂μ₀) / (n : ℝ) =
    (∫ φ, (∑ j : Fin n, f (eastwardCompressedEigenvalues α t n φ j))/(n : ℝ) ∂μ₀)
  simp_rw [hsum]
  rw [integral_div]

theorem complexDirichletAverage_tendsto_physical (α : ℝ) (t : Hoppings)
    (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (hb : ∀ φ, ‖b φ‖ = ‖eastwardBond α t φ 0‖)
    (hV : ∀ φ, V φ = eastwardSiteEnergy α t φ 0)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => complexDirichletAverage b V (longitudinalRotation α 1) n f)
      atTop (𝓝 (∫ e, f e ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t))) := by
  simp_rw [complexDirichletAverage_eq_eastward α t b V hb hV]
  exact tendsto_rowAveragedEmpirical α t f hf

private theorem southeast_bond_continuous (α : ℝ) (t : Hoppings) (j : ℤ) :
    Continuous (fun φ : 𝕋 => diagonalBond α t φ j) := by
  unfold diagonalBond eastwardWeight
  exact (continuous_const.add (((fourier 1).continuous.const_mul _).const_mul _)).add
    (((fourier 2).continuous.const_mul _).const_mul _)

/-- Fixed-field finite Dirichlet IDS convergence applies to the ordinary
southeast complex row because its bonds and the eastward bonds
have exactly the same moduli. -/
theorem southeastDirichletAverage_tendsto (α C D x y s : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    let t := restoringHops C D x y s
    Tendsto (fun n => complexDirichletAverage
        (fun φ => diagonalBond α t φ 0) (fun φ => eastwardSiteEnergy α t φ 0)
        (longitudinalRotation α 1) n f) atTop
      (𝓝 (∫ e, f e ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t))) := by
  intro t
  exact complexDirichletAverage_tendsto_physical α t _ _
    (fun φ => restoringDiagonalBond_norm C D x y s α φ 0) (fun _ => rfl) f hf

/-- Restoring southeast transfer growth at every off-axis energy,
with the precise `log C` correction and the plane IDS. -/
theorem southeastThouless_offReal_limit (α C D x y s : ℝ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1)
    {E : ℂ} (hE : E.im ≠ 0) :
    let t := restoringHops C D x y s
    Tendsto (fun n => jacobiCocycleLogMean (southeastCocycle C D x y s α E)
      (longitudinalRotation α 1) n / (n : ℝ)) atTop
      (𝓝 ((∫ e, offRealKernel E e ∂siteEnergyMeasure
        (hamiltonian α t) (hamiltonian_selfAdjoint α t)) - Real.log C)) := by
  intro t
  let b (φ : 𝕋) := diagonalBond α t φ 0
  let V (φ : 𝕋) := eastwardSiteEnergy α t φ 0
  let B := |t.east| + |t.southeast| + |t.northeast|
  have hbound (φ : 𝕋) : ‖b φ‖ ≤ B := by
    dsimp only [b]
    rw [restoringDiagonalBond_norm]
    exact eastwardBond_norm_uniform α t φ 0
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
  have hc : Continuous b := southeast_bond_continuous α t 0
  have hV : Continuous V := eastwardSite_continuous_phase α t 0
  have hB : 0 ≤ B := by positivity
  let ω := longitudinalRotation α 1
  have hLog := cocycle_log_norm_integrable_offReal_succ_succ b V hc hV ω hb hlog hE hB hbound
  have hEntry (n : ℕ) := dirichlet_log_entry_integrable_offReal b V hc hV ω E hE n hb hlog
  have hlimit := scalarThouless_offReal_limit b V ω hc hV hb hlog hE hB hbound hLog hEntry
    (siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t))
    (southeastDirichletAverage_tendsto α C D x y s _ (offRealKernel_continuous hE))
  rw [show (∫ φ, Real.log ‖b φ‖ ∂μ₀) = Real.log C from
    southeastBond_log_mean α hC hD hx hs] at hlimit
  exact hlimit

end ExtendedHarper
