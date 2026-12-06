import ExtendedHarper.JacobiFiniteEmpirical
import ExtendedHarper.JacobiSuspensionPhase
import ExtendedHarper.FiniteSquareLimit
import ExtendedHarper.FiniteSpectralTrace
import Mathlib.MeasureTheory.Group.Integral

/-! Phase-averaged finite-row power moments. The bulk diagonal
agrees exactly with the whole-line row; only the two end strips
have to be discarded. -/

noncomputable section
open MeasureTheory Set Filter Topology Finset
open scoped BigOperators InnerProductSpace Polynomial
namespace ExtendedHarper
set_option maxHeartbeats 2000000
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def rowEmpiricalTest (α : ℝ) (t : Hoppings) (N : ℕ) (f : ℝ → ℝ)
    (φ : AddCircle PhasePeriod) : ℝ :=
  (∑ i : Fin N, f (eastwardCompressedEigenvalues α t N φ i))/(N : ℝ)

def rowAveragedEmpiricalTest (α : ℝ) (t : Hoppings) (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ φ, rowEmpiricalTest α t N f φ ∂μ₀

theorem continuous_rowEmpiricalTest (α : ℝ) (t : Hoppings) (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (rowEmpiricalTest α t N f) :=
  (continuous_finsetSum _ fun i _ => hf.comp (continuous_eastwardCompressedEigenvalues α t N i)).div_const _

theorem compressedRow_sum_power (N : ℕ) (J : RowOperator) (hJ : IsSelfAdjoint J) (k : ℕ) :
    (∑ i : Fin N, (compressedRowEigenvalues N J hJ i)^k) =
      ∑ p : Fin N, (((finiteRowCompression N J)^k) (PiLp.single 2 p 1) p).re := by
  have h := sum_eigenvalues_pow_eq_diagonal (finiteRowCompression N J)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (finiteRowCompression_selfAdjoint N hJ)) (finrank_finiteRowSpace N) k
  change (∑ i : Fin N, (compressedRowEigenvalues N J hJ i : ℂ)^k) = _ at h
  simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using
    congrArg Complex.re h

private theorem modulusRow_pow_shift (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    (m : ℤ) (k : ℕ) :
    (eastwardModulusRow α t (φ+longitudinalRotation α m))^k * longitudinalShift m =
      longitudinalShift m * (eastwardModulusRow α t φ)^k := by
  have hs : eastwardModulusRow α t (φ+longitudinalRotation α m) * longitudinalShift m =
      longitudinalShift m * eastwardModulusRow α t φ := by
    ext v j
    exact congrArg (fun u : Row => u j) (eastwardModulusRow_rotate_apply α t φ m v)
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ',mul_assoc,ih,← mul_assoc,hs,mul_assoc]

theorem modulusRow_pow_diagonal_rotate (α : ℝ) (t : Hoppings)
    (φ : AddCircle PhasePeriod) (m : ℤ) (k : ℕ) :
    (((eastwardModulusRow α t φ)^k) (rowSource m)) m =
      (((eastwardModulusRow α t (φ+longitudinalRotation α m))^k) (rowSource 0)) 0 := by
  have h := congrArg (fun A : RowOperator => A (rowSource m) 0) (modulusRow_pow_shift α t φ m k)
  change ((eastwardModulusRow α t (φ+longitudinalRotation α m))^k) (longitudinalShift m (rowSource m)) 0 =
    longitudinalShift m (((eastwardModulusRow α t φ)^k) (rowSource m)) 0 at h
  have hs : longitudinalShift m (rowSource m) = rowSource 0 := by simpa using rowSource_shift 0 m
  rw [hs,longitudinalShift_apply,zero_add] at h
  exact h.symm

private theorem rowBadIndices_card_le (N k : ℕ) :
    ((Finset.univ : Finset (Fin N)).filter (fun i => i.val < k ∨ N ≤ i.val+k)).card ≤ 2*k := by
  let A := (Finset.univ : Finset (Fin N)).filter (fun i => i.val < k)
  let B := (Finset.univ : Finset (Fin N)).filter (fun i => N ≤ i.val+k)
  have hA : A.card ≤ k := by
    rw [← card_range k]
    apply card_le_card_of_injOn (fun i : Fin N => i.val)
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    · exact fun i _ j _ h => Fin.ext h
  have hB : B.card ≤ k := by
    rw [← card_range k]
    apply card_le_card_of_injOn (fun i : Fin N => N-1-i.val)
    · intro i hi
      have hi₁ := (mem_filter.mp hi).2
      have hi₂ := i.isLt
      exact mem_range.mpr (show N-1-i.val < k by omega)
    · intro i _ j _ h
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      change N-1-i.val = N-1-j.val at h
      omega
  have he : ((Finset.univ : Finset (Fin N)).filter (fun i => i.val < k ∨ N ≤ i.val+k)) = A ∪ B := by
    ext i
    simp [A,B]
  rw [he]
  have h := Finset.card_union_le A B
  omega

private theorem row_and_compression_diag_abs_le (N : ℕ) (J : RowOperator) (k : ℕ) (p : Fin N) :
    |(((finiteRowCompression N J)^k) (PiLp.single 2 p 1) p).re| ≤ ‖J‖^k ∧
    |((J^k) (rowSource (p.val : ℤ)) (p.val : ℤ)).re| ≤ ‖J‖^k := by
  constructor
  · apply (Complex.abs_re_le_norm _).trans
    let w : FiniteRowSpace N := PiLp.single 2 p 1
    have hn : ‖w‖ = 1 := by unfold w; rw [PiLp.norm_single,norm_one]
    calc
      _ ≤ ‖((finiteRowCompression N J)^k) w‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖(finiteRowCompression N J)^k‖ * ‖w‖ := ((finiteRowCompression N J)^k).le_opNorm w
      _ ≤ ‖J‖^k := by
        rw [hn,mul_one]
        rcases k with _ | k
        · simp only [pow_zero]
          change ‖ContinuousLinearMap.id ℂ (FiniteRowSpace N)‖ ≤ 1
          exact ContinuousLinearMap.norm_id_le
        · exact (norm_pow_le' _ k.succ_pos).trans
            (pow_le_pow_left₀ (norm_nonneg _) (finiteRowCompression_norm_le N J) _)
  · apply (Complex.abs_re_le_norm _).trans
    let w := rowSource (p.val : ℤ)
    have hn : ‖w‖ = 1 := by
      unfold w rowSource
      rw [lp.norm_single (show (0 : ENNReal) < 2 by norm_num),norm_one]
    calc
      _ ≤ ‖(J^k) w‖ := lp.norm_apply_le_norm (show (2 : ENNReal) ≠ 0 by norm_num) _ _
      _ ≤ ‖J^k‖*‖w‖ := (J^k).le_opNorm w
      _ ≤ ‖J‖^k := by
        rw [hn,mul_one]
        rcases k with _ | k
        · simp only [pow_zero]
          change ‖ContinuousLinearMap.id ℂ (Row)‖ ≤ 1
          exact ContinuousLinearMap.norm_id_le
        · exact norm_pow_le' _ k.succ_pos

theorem rowSum_power_error (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    (N k : ℕ) (M : ℝ) (hM : ‖eastwardModulusRow α t φ‖ ≤ M) :
    let J := eastwardModulusRow α t φ
    |(∑ i : Fin N, (eastwardCompressedEigenvalues α t N φ i)^k) -
      ∑ i : Fin N, ((J^k) (rowSource (i.val : ℤ)) (i.val : ℤ)).re| ≤ (4*k : ℝ)*M^k := by
  intro J
  let A := finiteRowCompression N J
  let d (i : Fin N) := ((A^k) (PiLp.single 2 i 1) i).re - ((J^k) (rowSource (i.val : ℤ)) (i.val : ℤ)).re
  let bad := (Finset.univ : Finset (Fin N)).filter (fun i => i.val < k ∨ N ≤ i.val+k)
  have he : (∑ i : Fin N, d i) = ∑ i ∈ bad, d i := by
    rw [show bad = _ from rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < k ∨ N ≤ i.val+k
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi]
      have h := finiteRow_power_diagonal_of_interior N (a := fun j => ‖eastwardBond α t φ j‖)
        (b := eastwardSiteEnergy α t φ) (eastwardModulusRow_apply α t φ) i k (by omega) (by omega)
      change ((A^k) (PiLp.single 2 i 1) i).re - ((J^k) (rowSource (i.val : ℤ)) (i.val : ℤ)).re = 0
      rw [h,sub_self]
  have hb (i : Fin N) : |d i| ≤ 2*M^k := by
    have hJ := row_and_compression_diag_abs_le N J k i
    have hk := pow_le_pow_left₀ (norm_nonneg _) hM k
    exact (abs_sub _ _).trans (by linarith only [hJ.1,hJ.2,hk])
  rw [eastwardCompressedEigenvalues,compressedRow_sum_power,← Finset.sum_sub_distrib]
  change |∑ i, d i| ≤ _
  rw [he]
  calc
    _ ≤ ∑ i ∈ bad, |d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ bad, 2*M^k := Finset.sum_le_sum fun i _ => hb i
    _ = bad.card*(2*M^k) := by simp
    _ ≤ (2*k : ℝ)*(2*M^k) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast rowBadIndices_card_le N k)
        (by positivity [le_trans (norm_nonneg _) hM])
    _ = _ := by ring


private theorem rowPhaseIntegrable {f : AddCircle PhasePeriod → ℝ} (hf : Continuous f) :
    Integrable f μ₀ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_modulusRow_diagonal (α : ℝ) (t : Hoppings) (j : ℤ) (k : ℕ) :
    Continuous (fun φ => ((((eastwardModulusRow α t φ)^k) (rowSource j)) j).re) :=
  Complex.continuous_re.comp ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).continuous.comp
      (((eastwardModulusRow_continuous α t).pow k).clm_apply continuous_const))

theorem eastwardRow_common_bound (α : ℝ) (t : Hoppings) :
    ∃ M : ℝ, 0 ≤ M ∧ ‖hamiltonian α t‖*‖(1 : PlaneOperator)‖ ≤ M ∧
      ∀ φ, ‖eastwardModulusRow α t φ‖ ≤ M := by
  obtain ⟨A,hA⟩ := (isCompact_univ.image (eastwardModulusRow_continuous α t).norm).bddAbove
  exact ⟨max (max 0 A) (‖hamiltonian α t‖*‖(1 : PlaneOperator)‖),
    le_trans (le_max_left _ _) (le_max_left _ _),le_max_right _ _,
    fun φ => (hA ⟨φ,Set.mem_univ _,rfl⟩).trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩

theorem tendsto_rowAveragedEmpirical_pow (α : ℝ) (t : Hoppings) (k : ℕ) :
    Tendsto (fun N => rowAveragedEmpiricalTest α t N (fun e => e^k))
      atTop (𝓝 (∫ e : ℝ, e^k ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t))) := by
  obtain ⟨M,hM₀,_,hM⟩ := eastwardRow_common_bound α t
  let w (p : ℤ) (φ : AddCircle PhasePeriod) := ((((eastwardModulusRow α t φ)^k) (rowSource p)) p).re
  let L := ∫ e : ℝ, e^k ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)
  have hw (p : ℤ) : (∫ φ, w p φ ∂μ₀) = L := by
    simp_rw [w,modulusRow_pow_diagonal_rotate α t _ p k]
    rw [integral_add_right_eq_self (μ := μ₀) (w 0)]
    unfold L
    rw [phase_mean_site_integral _ _ _ (by fun_prop)]
    congr 1
    funext φ
    rw [eastward_modulusRowMeasure_eq,
      integral_rowEnergyMeasure_continuous _ _ _ (by fun_prop),
      cfc_pow_id (R := ℝ) _ k (eastwardModulusRow_selfAdjoint α t φ)]
    unfold rowMeanReal
    change _ = (inner ℂ (lp.single 2 (0 : ℤ) (1 : ℂ) : Row) _).re
    rw [lp.inner_single_left]
    simp [rowOrigin,w,rowSource]
  have hb (N : ℕ) (hN : 0 < N) :
      dist (rowAveragedEmpiricalTest α t N (fun e => e^k)) L ≤ (4*k : ℝ)*M^k/(N : ℝ) := by
    let f := rowEmpiricalTest α t N (fun e => e^k)
    let D := fun φ => (∑ i : Fin N, w (i.val : ℤ) φ)/(N : ℝ)
    have hD : Continuous D :=
      (continuous_finsetSum _ fun i _ => continuous_modulusRow_diagonal α t i.val k).div_const _
    have he : (∫ φ, D φ ∂μ₀) = L := by
      unfold D
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const,integral_finsetSum]
      · simp_rw [hw]
        simp
        field_simp
      · exact fun i _ => rowPhaseIntegrable (continuous_modulusRow_diagonal α t i.val k)
    unfold rowAveragedEmpiricalTest
    rw [← he,dist_eq_norm,← integral_sub (rowPhaseIntegrable
      (continuous_rowEmpiricalTest α t N (by fun_prop))) (rowPhaseIntegrable hD)]
    refine (norm_integral_le_of_norm_le_const (μ := μ₀) (C := (4*k : ℝ)*M^k/(N : ℝ)) ?_).trans_eq (by simp)
    apply Eventually.of_forall
    intro φ
    change ‖f φ-D φ‖ ≤ _
    simp only [Real.norm_eq_abs,f,D,rowEmpiricalTest,← sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    exact div_le_div_of_nonneg_right (rowSum_power_error α t φ N k M (hM φ)) (by positivity)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact hb N hN
  · simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((4*k : ℝ)*M^k))

#print axioms tendsto_rowAveragedEmpirical_pow

private theorem rowAveragedEmpirical_polynomial (α : ℝ) (t : Hoppings) (N : ℕ) (q : ℝ[X]) :
    rowAveragedEmpiricalTest α t N q.eval =
      ∑ k ∈ q.support, q.coeff k * rowAveragedEmpiricalTest α t N (fun e => e^k) := by
  have he (φ : AddCircle PhasePeriod) :
      rowEmpiricalTest α t N q.eval φ =
        ∑ k ∈ q.support, q.coeff k * rowEmpiricalTest α t N (fun e => e^k) φ := by
    unfold rowEmpiricalTest
    simp_rw [show ∀ e : ℝ, q.eval e = ∑ k ∈ q.support, q.coeff k * e^k from fun _ => q.eval_eq_sum]
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum,mul_div_assoc]
  unfold rowAveragedEmpiricalTest
  simp_rw [he]
  rw [integral_finsetSum]
  · simp [integral_const_mul]
  · exact fun k _ => rowPhaseIntegrable (continuous_const.mul
      (continuous_rowEmpiricalTest α t N (by fun_prop)))

private theorem rowAveragedEmpirical_dist (α : ℝ) (t : Hoppings) {N : ℕ} (hN : 0 < N)
    {M : ℝ} (hM : ∀ φ, ‖eastwardModulusRow α t φ‖ ≤ M)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ε : ℝ) (hε : ∀ e ∈ Set.Icc (-M) M, ‖f e - g e‖ ≤ ε) :
    dist (rowAveragedEmpiricalTest α t N f) (rowAveragedEmpiricalTest α t N g) ≤ ε := by
  unfold rowAveragedEmpiricalTest
  rw [dist_eq_norm, ← integral_sub (rowPhaseIntegrable (continuous_rowEmpiricalTest α t N hf))
    (rowPhaseIntegrable (continuous_rowEmpiricalTest α t N hg))]
  refine (norm_integral_le_of_norm_le_const (μ := μ₀) (C := ε) ?_).trans_eq (by simp)
  apply Eventually.of_forall
  intro φ
  have he (i : Fin N) : eastwardCompressedEigenvalues α t N φ i ∈ Set.Icc (-M) M :=
    abs_le.mp ((compressedRowEigenvalues_abs_le N (eastwardModulusRow_selfAdjoint α t φ) i).trans (hM φ))
  have hh (i : Fin N) := hε _ (he i)
  simp only [rowEmpiricalTest,← sub_div,← Finset.sum_sub_distrib,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
  calc
    _ ≤ ∑ i : Fin N, |f (eastwardCompressedEigenvalues α t N φ i) -
        g (eastwardCompressedEigenvalues α t N φ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, ε := Finset.sum_le_sum fun i _ => hh i
    _ = ε*(N : ℝ) := by simp [mul_comm]

theorem tendsto_rowAveragedEmpirical (α : ℝ) (t : Hoppings) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun N => rowAveragedEmpiricalTest α t N f)
      atTop (𝓝 (∫ e, f e ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t))) := by
  let H := hamiltonian α t
  let hs := hamiltonian_selfAdjoint α t
  let μ := siteEnergyMeasure H hs
  obtain ⟨M,_,hH,hM⟩ := eastwardRow_common_bound α t
  have hμ : ∀ᵐ e ∂μ, e ∈ Set.Icc (-M) M := by
    change ∀ᵐ e ∂siteEnergyMeasure H hs, e ∈ Set.Icc (-M) M
    rw [siteEnergyMeasure]
    apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).mpr
    exact Eventually.of_forall fun e => abs_le.mp ((Real.norm_eq_abs (e : ℝ)) ▸
      ((spectrum.norm_le_norm_mul_of_mem e.property).trans hH))
  have hp (q : ℝ[X]) : Tendsto (fun N => rowAveragedEmpiricalTest α t N q.eval)
      atTop (𝓝 (∫ e, q.eval e ∂μ)) := by
    have he : (∫ e, q.eval e ∂μ) = ∑ i ∈ q.support, q.coeff i*(∫ e : ℝ, e^i ∂μ) := by
      simp_rw [show ∀ e : ℝ, q.eval e = ∑ i ∈ q.support, q.coeff i*e^i from fun _ => q.eval_eq_sum]
      rw [integral_finsetSum]
      · simp [integral_const_mul]
      · exact fun i _ => integrable_continuous_of_ae_compact isCompact_Icc hμ
          (continuous_const.mul (continuous_id.pow i))
    simp_rw [rowAveragedEmpirical_polynomial,he]
    exact tendsto_finsetSum _ fun i _ => (tendsto_rowAveragedEmpirical_pow α t i).const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q,hq⟩ := approximate_on_compact _ (isCompact_Icc (a := -M) (b := M))
    f hf.continuousOn (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hp q) (ε/3) (by positivity),eventually_gt_atTop 0] with N hN hN₀
  have hb := rowAveragedEmpirical_dist α t hN₀ hM q.continuous hf (ε/3) (fun x hx => (hq x hx).le)
  have hc := integral_dist_le_of_ae_compact isCompact_Icc hμ q.continuous hf (ε/3) (fun x hx => (hq x hx).le)
  have hd := dist_triangle4 (rowAveragedEmpiricalTest α t N f) (rowAveragedEmpiricalTest α t N q.eval)
    (∫ e, q.eval e ∂μ) (∫ e, f e ∂μ)
  rw [dist_comm] at hb
  change dist (rowAveragedEmpiricalTest α t N f) (∫ e, f e ∂μ) < ε
  linarith

#print axioms tendsto_rowAveragedEmpirical
end ExtendedHarper
