import ExtendedHarper.JacobiCocycleProducts

/-! Conditions ensuring that mean cocycle growth has a finite
subadditive limit. An integrable log determinant controls the
negative part of the log norm. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set WithLp
open scoped Matrix Matrix.Norms.L2Operator

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem matrix_l2_entry_le {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) (i j : Fin q) :
    ‖M i j‖ ≤ ‖M‖ := by
  let A := (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)) M
  let u := EuclideanSpace.single j (1 : ℂ)
  have hu : ‖u‖ = 1 := by simp [u,EuclideanSpace.single]
  have hu' : (A u) i = M i j := by
    change (ofLp (A (toLp 2 (Pi.single j (1 : ℂ)))) i) = _
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [Matrix.mulVec_single]
  have hi : ‖(A u) i‖ ≤ ‖A u‖ := PiLp.norm_apply_le _ _
  calc
    ‖M i j‖ = ‖(A u) i‖ := by rw [hu']
    _ ≤ ‖A u‖ := hi
    _ ≤ ‖A‖*‖u‖ := A.le_opNorm _
    _ = ‖M‖ := by rw [hu,mul_one]; rfl

theorem matrix_two_det_norm_le (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖M.det‖ ≤ 2*‖M‖^2 := by
  rw [Matrix.det_fin_two]
  calc
    _ ≤ ‖M 0 0 * M 1 1‖ + ‖M 0 1 * M 1 0‖ := norm_sub_le _ _
    _ ≤ ‖M‖*‖M‖+‖M‖*‖M‖ := by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (matrix_l2_entry_le M 0 0) (matrix_l2_entry_le M 1 1) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (matrix_l2_entry_le M 0 1) (matrix_l2_entry_le M 1 0) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem matrix_two_log_det_le (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0) :
    Real.log ‖M.det‖ ≤ Real.log 2 + 2*Real.log ‖M‖ := by
  have hn : ‖M‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hM (by simp [h]))
  have h := Real.log_le_log (norm_pos_iff.mpr hM) (matrix_two_det_norm_le M)
  rwa [Real.log_mul (by norm_num) (pow_ne_zero _ hn),Real.log_pow,Nat.cast_ofNat] at h

private theorem cocycle_phase_shift (ω : AddCircle PhasePeriod) (k : ℕ) :
    MeasurePreserving (fun φ : AddCircle PhasePeriod => φ+k • ω) μ₀ μ₀ :=
  measurePreserving_add_right μ₀ _

theorem jacobiCocycleProduct_det_ae_ne_zero (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hA : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0) (n : ℕ) :
    ∀ᵐ φ ∂μ₀, (jacobiCocycleProduct A ω n φ).det ≠ 0 := by
  have ha (k : ℕ) : ∀ᵐ φ ∂μ₀, (A (φ+k • ω)).det ≠ 0 :=
    (cocycle_phase_shift ω k).quasiMeasurePreserving.ae
      (p := fun φ => (A φ).det ≠ 0) hA
  have h := ae_all_iff.mpr ha
  filter_upwards [h] with φ hφ
  rw [jacobiCocycleProduct_det]
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => hφ k)

theorem jacobiCocycleProduct_log_det_mean (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hA : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀) (n : ℕ) :
    Integrable (fun φ => Real.log ‖(jacobiCocycleProduct A ω n φ).det‖) μ₀ ∧
    (∫ φ, Real.log ‖(jacobiCocycleProduct A ω n φ).det‖ ∂μ₀) =
      (n : ℝ) * ∫ φ, Real.log ‖(A φ).det‖ ∂μ₀ := by
  let f (φ : AddCircle PhasePeriod) := Real.log ‖(A φ).det‖
  have hf (k : ℕ) : Integrable (f ∘ fun φ => φ+k • ω) μ₀ :=
    (cocycle_phase_shift ω k).integrable_comp_of_integrable (show Integrable f μ₀ from hi)
  have ha (k : ℕ) : ∀ᵐ φ ∂μ₀, (A (φ+k • ω)).det ≠ 0 :=
    (cocycle_phase_shift ω k).quasiMeasurePreserving.ae
      (p := fun φ => (A φ).det ≠ 0) hA
  have he : (fun φ => Real.log ‖(jacobiCocycleProduct A ω n φ).det‖) =ᵐ[μ₀]
      (fun φ => ∑ k ∈ Finset.range n, f (φ+k • ω)) := by
    filter_upwards [ae_all_iff.mpr ha] with φ hφ
    rw [jacobiCocycleProduct_det,norm_prod,Real.log_prod
      (fun k _ => norm_ne_zero_iff.mpr (hφ k))]
  constructor
  · exact (integrable_finsetSum _ (fun k _ => hf k)).congr he.symm
  · rw [integral_congr_ae he]
    have hfi (k : ℕ) : Integrable (fun φ : AddCircle PhasePeriod => f (φ+k • ω)) μ₀ := hf k
    rw [integral_finsetSum _ (fun k _ => hfi k)]
    simp_rw [integral_add_right_eq_self (μ := μ₀) f]
    simp [f,nsmul_eq_mul]

theorem continuous_jacobiCocycleProduct {A : JacobiCocycle} (hA : Continuous A) (ω : AddCircle PhasePeriod)
    (n : ℕ) : Continuous (jacobiCocycleProduct A ω n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (hA.comp (continuous_id.add continuous_const)).mul ih

theorem jacobiCocycleProduct_log_norm_integrable (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) (hA : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀) (n : ℕ) :
    Integrable (fun φ => Real.log ‖jacobiCocycleProduct A ω n φ‖) μ₀ := by
  let P := jacobiCocycleProduct A ω n
  let d (φ : AddCircle PhasePeriod) := Real.log ‖(P φ).det‖
  have hd : Integrable d μ₀ := (jacobiCocycleProduct_log_det_mean A ω hA hi n).1
  have hP : Continuous P := continuous_jacobiCocycleProduct hc ω n
  obtain ⟨ψ,_,hψ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hP.norm.continuousOn
  let K := max 0 (Real.log (max 1 ‖P ψ‖)) + Real.log 2
  have hK : 0 ≤ K := add_nonneg (le_max_left _ _) (Real.log_nonneg (by norm_num))
  have hDom : Integrable (fun φ => |d φ|+K) μ₀ := hd.abs.add (integrable_const K)
  apply hDom.mono' ((Real.measurable_log.comp hP.norm.measurable).aestronglyMeasurable)
  filter_upwards [jacobiCocycleProduct_det_ae_ne_zero A ω hA n] with φ hφ
  change ‖Real.log ‖P φ‖‖ ≤ |d φ|+K
  rw [Real.norm_eq_abs,abs_le]
  have hh : d φ ≤ Real.log 2+2*Real.log ‖P φ‖ := matrix_two_log_det_le (P φ) hφ
  have hpos : 0 < ‖P φ‖ := norm_pos_iff.mpr (fun h => hφ (by simp [P] at h ⊢; rw [h]; simp))
  have hu : Real.log ‖P φ‖ ≤ Real.log (max 1 ‖P ψ‖) :=
    Real.log_le_log hpos ((hψ (Set.mem_univ _)).trans (le_max_right _ _))
  constructor
  · dsimp [K]
    linarith [neg_abs_le (d φ),abs_nonneg (d φ),le_max_left (0 : ℝ) (Real.log (max 1 ‖P ψ‖)),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · dsimp [K]
    linarith [abs_nonneg (d φ),le_max_right (0 : ℝ) (Real.log (max 1 ‖P ψ‖)),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

theorem jacobiCocycleLogMean_div_bddBelow (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) (hA : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀) :
    BddBelow (range fun n : ℕ => jacobiCocycleLogMean A ω n / n) := by
  let d := ∫ φ, Real.log ‖(A φ).det‖ ∂μ₀
  refine ⟨min 0 ((d-Real.log 2)/2),?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (min_le_right _ _).trans
  apply (le_div_iff₀ hn').mpr
  have ⟨hd,hm⟩ := jacobiCocycleProduct_log_det_mean A ω hA hi n
  have hInt := jacobiCocycleProduct_log_norm_integrable A ω hc hA hi n
  have hI : Integrable (fun φ => Real.log 2+2*Real.log ‖jacobiCocycleProduct A ω n φ‖) μ₀ :=
    (integrable_const _).add (hInt.const_mul 2)
  have hh := integral_mono_ae hd hI
    ((jacobiCocycleProduct_det_ae_ne_zero A ω hA n).mono fun φ hφ => matrix_two_log_det_le _ hφ)
  rw [hm,integral_add (integrable_const _) (hInt.const_mul 2),integral_const_mul] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  change (n : ℝ)*d ≤ Real.log 2+2*jacobiCocycleLogMean A ω n at hh
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

#print axioms jacobiCocycleProduct_log_det_mean
#print axioms jacobiCocycleLogMean_div_bddBelow

end ExtendedHarper
