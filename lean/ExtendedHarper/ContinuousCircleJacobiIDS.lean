import ExtendedHarper.JacobiPointwiseIDS
import ExtendedHarper.ContinuousCircleJacobi
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The pointwise finite-volume IDS limit for a continuous real Jacobi family:
the compression error depends only on the two boundary strips, so zeros of
the sampling function do not affect the finite-volume convergence. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology Finset
open scoped BigOperators InnerProductSpace Polynomial ENNReal
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1000000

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

theorem finiteJacobi_power_error (J : RowOperator) (hJ : IsSelfAdjoint J) (a b : ℤ → ℝ)
    (happly : ∀ f j, J f j = (a (j-1) : ℂ)*f (j-1) + (b j : ℂ)*f j + (a j : ℂ)*f (j+1))
    (N k : ℕ) (M : ℝ) (hM : ‖J‖ ≤ M) :
    |(∑ i : Fin N, (compressedRowEigenvalues N J hJ i)^k) -
      ∑ i : Fin N, ((J^k) (rowSource (i.val : ℤ)) (i.val : ℤ)).re| ≤ (4*k : ℝ)*M^k := by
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
      have h := finiteRow_power_diagonal_of_interior N (a := a) (b := b) happly i k (by omega) (by omega)
      change ((A^k) (PiLp.single 2 i 1) i).re - ((J^k) (rowSource (i.val : ℤ)) (i.val : ℤ)).re = 0
      rw [h,sub_self]
  have hb (i : Fin N) : |d i| ≤ 2*M^k := by
    have hJ := row_and_compression_diag_abs_le N J k i
    have hk := pow_le_pow_left₀ (norm_nonneg _) hM k
    exact (abs_sub _ _).trans (by linarith only [hJ.1,hJ.2,hk])
  rw [compressedRow_sum_power,← Finset.sum_sub_distrib]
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



private theorem circleRow_pow_shift (α : ℝ) (a b : C(𝕋,ℝ)) (φ : AddCircle PhasePeriod)
    (m : ℤ) (k : ℕ) :
    (continuousCircleJacobi α a b (φ+longitudinalRotation α m))^k * longitudinalShift m =
      longitudinalShift m * (continuousCircleJacobi α a b φ)^k := by
  have hs : continuousCircleJacobi α a b (φ+longitudinalRotation α m) * longitudinalShift m =
      longitudinalShift m * continuousCircleJacobi α a b φ := by
    ext v j
    exact congrArg (fun u : Row => u j) (continuousCircleJacobi_rotate_apply α a b φ m v)
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ',mul_assoc,ih,← mul_assoc,hs,mul_assoc]

theorem circleRow_pow_diagonal_rotate (α : ℝ) (a b : C(𝕋,ℝ))
    (φ : AddCircle PhasePeriod) (m : ℤ) (k : ℕ) :
    (((continuousCircleJacobi α a b φ)^k) (rowSource m)) m =
      (((continuousCircleJacobi α a b (φ+longitudinalRotation α m))^k) (rowSource 0)) 0 := by
  have h := congrArg (fun A : RowOperator => A (rowSource m) 0) (circleRow_pow_shift α a b φ m k)
  change ((continuousCircleJacobi α a b (φ+longitudinalRotation α m))^k) (longitudinalShift m (rowSource m)) 0 =
    longitudinalShift m (((continuousCircleJacobi α a b φ)^k) (rowSource m)) 0 at h
  have hs : longitudinalShift m (rowSource m) = rowSource 0 := by simpa using rowSource_shift 0 m
  rw [hs,longitudinalShift_apply,zero_add] at h
  exact h.symm



/-- Spectral probability at site zero of an actual sampled row. -/
def continuousCircleRowMeasure (α : ℝ) (a b : C(𝕋,ℝ)) (φ : 𝕋) : Measure ℝ :=
  rowEnergyMeasure (continuousCircleJacobi α a b φ) (continuousCircleJacobi_selfAdjoint α a b φ)

instance (α : ℝ) (a b : C(𝕋,ℝ)) (φ : 𝕋) :
    IsProbabilityMeasure (continuousCircleRowMeasure α a b φ) := by
  unfold continuousCircleRowMeasure
  infer_instance

def continuousCircleFiniteEigenvalues (α : ℝ) (a b : C(𝕋,ℝ)) (N : ℕ) (φ : 𝕋) : Fin N → ℝ :=
  compressedRowEigenvalues N (continuousCircleJacobi α a b φ)
    (continuousCircleJacobi_selfAdjoint α a b φ)

def continuousCircleEmpiricalTest (α : ℝ) (a b : C(𝕋,ℝ)) (N : ℕ) (f : ℝ → ℝ) (φ : 𝕋) : ℝ :=
  (∑ i : Fin N, f (continuousCircleFiniteEigenvalues α a b N φ i))/(N : ℝ)

private theorem continuous_circleRow_diagonal (α : ℝ) (a b : C(𝕋,ℝ)) (j : ℤ) (k : ℕ) :
    Continuous (fun φ => ((((continuousCircleJacobi α a b φ)^k) (rowSource j)) j).re) :=
  Complex.continuous_re.comp ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).continuous.comp
      (((continuous_continuousCircleJacobi α a b).pow k).clm_apply continuous_const))

private theorem continuousCircleRow_support (α : ℝ) (a b : C(𝕋,ℝ)) (φ : 𝕋)
    {M : ℝ} (hM : ‖continuousCircleJacobi α a b φ‖ * ‖(1 : RowOperator)‖ ≤ M) :
    ∀ᵐ e ∂continuousCircleRowMeasure α a b φ, e ∈ Icc (-M) M := by
  rw [continuousCircleRowMeasure,rowEnergyMeasure]
  apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).mpr
  exact Eventually.of_forall fun e => abs_le.mp ((Real.norm_eq_abs (e : ℝ)) ▸
    ((spectrum.norm_le_norm_mul_of_mem e.property).trans hM))

private theorem continuousCircle_common_bound (α : ℝ) (a b : C(𝕋,ℝ)) :
    ∃ M : ℝ, (∀ φ, ‖continuousCircleJacobi α a b φ‖ ≤ M) ∧
      ∀ φ, ∀ᵐ e ∂continuousCircleRowMeasure α a b φ, e ∈ Icc (-M) M := by
  let K := 3 * max ‖a‖ ‖b‖
  refine ⟨max K (K * ‖(1 : RowOperator)‖), ?_, ?_⟩
  · intro φ
    exact (continuousCircleJacobi_norm_le α a b φ).trans (le_max_left _ _)
  · intro φ
    exact continuousCircleRow_support α a b φ
      ((mul_le_mul_of_nonneg_right (continuousCircleJacobi_norm_le α a b φ)
        (norm_nonneg _)).trans (le_max_right _ _))

private theorem circleRow_origin_moment (α : ℝ) (a b : C(𝕋,ℝ)) (k : ℕ) (φ : 𝕋) :
    (∫ e : ℝ, e^k ∂continuousCircleRowMeasure α a b φ) =
      ((((continuousCircleJacobi α a b φ)^k) (rowSource 0)) 0).re := by
  rw [continuousCircleRowMeasure,integral_rowEnergyMeasure_continuous _ _ _ (by fun_prop),
    cfc_pow_id (R := ℝ) _ k (continuousCircleJacobi_selfAdjoint α a b φ)]
  unfold rowMeanReal
  change (inner ℂ (lp.single 2 (0 : ℤ) (1 : ℂ) : Row) _).re = _
  rw [lp.inner_single_left]
  simp [rowOrigin,rowSource]

/-- At every phase the finite Dirichlet moments tend to the Haar mean of
the site moments. No assumptions on positivity or on the zero set enter. -/
theorem tendsto_continuousCircleEmpirical_pow (α : ℝ) (hα : Irrational α)
    (a b : C(𝕋,ℝ)) (φ : 𝕋) (k : ℕ) :
    Tendsto (fun N => continuousCircleEmpiricalTest α a b N (fun e => e^k) φ)
      atTop (𝓝 (∫ θ, (∫ e : ℝ, e^k ∂continuousCircleRowMeasure α a b θ) ∂μ₀)) := by
  obtain ⟨M,hM,_⟩ := continuousCircle_common_bound α a b
  let w (j : ℤ) (θ : 𝕋) := ((((continuousCircleJacobi α a b θ)^k) (rowSource j)) j).re
  let D (N : ℕ) := (∑ i : Fin N, w (i.val : ℤ) φ)/(N : ℝ)
  let L := ∫ θ, (∫ e : ℝ, e^k ∂continuousCircleRowMeasure α a b θ) ∂μ₀
  have hd : Tendsto D atTop (𝓝 L) := by
    let f : C(𝕋,ℝ) := ⟨w 0,continuous_circleRow_diagonal α a b 0 k⟩
    have he := tendsto_harperCircle_real_orbitMean α hα φ f
    change Tendsto (fun N => (∑ i : Fin N,w 0 (φ+longitudinalRotation α (i.val : ℤ)))/(N : ℝ))
      atTop (𝓝 (∫ θ,w 0 θ ∂μ₀)) at he
    unfold L
    simp_rw [circleRow_origin_moment]
    convert he using 1
    funext N
    simp only [D,w]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg Complex.re (circleRow_pow_diagonal_rotate α a b φ i.val k)
  let F (N : ℕ) := continuousCircleEmpiricalTest α a b N (fun e => e^k) φ
  have herr (N : ℕ) : |F N-D N| ≤ (4*k : ℝ)*M^k/(N : ℝ) := by
    simp only [F,D,continuousCircleEmpiricalTest,continuousCircleFiniteEigenvalues,← sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    exact div_le_div_of_nonneg_right (finiteJacobi_power_error _ _
      (continuousCircleSample α a φ) (continuousCircleSample α b φ)
      (continuousCircleJacobi_apply α a b φ) N k M (hM φ)) (by positivity)
  have hs : Tendsto (fun N => F N-D N) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun N => by simpa [Real.norm_eq_abs] using herr N)
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((4*k : ℝ)*M^k))
  simpa only [sub_add_cancel,zero_add,F] using hs.add hd

open scoped Polynomial in
private theorem circle_integral_poly_on_interval (q : ℝ[X]) {ν : Measure ℝ} [IsFiniteMeasure ν]
    {M : ℝ} (hν : ∀ᵐ e ∂ν, e ∈ Icc (-M) M) :
    (∫ e, q.eval e ∂ν) = ∑ i ∈ q.support, q.coeff i * (∫ e : ℝ, e^i ∂ν) := by
  have hp : ∀ e : ℝ, q.eval e = ∑ i ∈ q.support, q.coeff i * e^i := fun _ => q.eval_eq_sum
  simp_rw [hp]
  rw [integral_finsetSum]
  · simp [integral_const_mul]
  · intro i _
    exact integrable_continuous_of_ae_compact isCompact_Icc hν
      (continuous_const.mul (continuous_id.pow i))

open scoped Polynomial in
private theorem continuous_integral_circleRow_poly (α : ℝ) (a b : C(𝕋,ℝ)) (q : ℝ[X]) :
    Continuous (fun φ => ∫ e, q.eval e ∂continuousCircleRowMeasure α a b φ) := by
  obtain ⟨_, _, hrow⟩ := continuousCircle_common_bound α a b
  simp_rw [fun φ => circle_integral_poly_on_interval q (hrow φ)]
  simp_rw [circleRow_origin_moment]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_circleRow_diagonal α a b 0 k)

/-- Integration of a fixed continuous test against the row site probability
is continuous in the phase, by uniform polynomial approximation. -/
theorem continuous_integral_circleRow (α : ℝ) (a b : C(𝕋,ℝ)) (f : ℝ → ℝ)
    (hf : Continuous f) : Continuous (fun φ => ∫ e, f e ∂continuousCircleRowMeasure α a b φ) := by
  obtain ⟨M, _, hrow⟩ := continuousCircle_common_bound α a b
  rw [continuous_iff_continuousAt]
  intro φ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q,hq⟩ := approximate_on_compact (Icc (-M) M) isCompact_Icc f hf.continuousOn
    (ε/3) (by positivity)
  have hconv := Metric.tendsto_nhds.mp
    ((continuous_integral_circleRow_poly α a b q).continuousAt (x := φ)) (ε/3) (by positivity)
  filter_upwards [hconv] with ψ hψ
  have h1 := integral_dist_le_of_ae_compact isCompact_Icc (hrow ψ) hf q.continuous
    (ε/3) (fun x hx => by simpa only [norm_sub_rev] using (hq x hx).le)
  have h3 := integral_dist_le_of_ae_compact isCompact_Icc (hrow φ) hf q.continuous
    (ε/3) (fun x hx => by simpa only [norm_sub_rev] using (hq x hx).le)
  have hh := dist_triangle4 (∫ e, f e ∂continuousCircleRowMeasure α a b ψ)
    (∫ e, q.eval e ∂continuousCircleRowMeasure α a b ψ)
    (∫ e, q.eval e ∂continuousCircleRowMeasure α a b φ) (∫ e, f e ∂continuousCircleRowMeasure α a b φ)
  rw [dist_comm] at h3
  linarith

private theorem continuousCircleEmpirical_polynomial (α : ℝ) (a b : C(𝕋,ℝ)) (N : ℕ) (q : ℝ[X])
    (φ : AddCircle PhasePeriod) :
    continuousCircleEmpiricalTest α a b N q.eval φ =
      ∑ k ∈ q.support, q.coeff k * continuousCircleEmpiricalTest α a b N (fun e => e^k) φ := by
  unfold continuousCircleEmpiricalTest
  simp_rw [show ∀ e : ℝ, q.eval e = ∑ k ∈ q.support, q.coeff k * e^k from fun _ => q.eval_eq_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum,mul_div_assoc]

private theorem continuousCircleEmpirical_dist (α : ℝ) (a b : C(𝕋,ℝ)) (φ : AddCircle PhasePeriod)
    {N : ℕ} (hN : 0 < N) {M : ℝ} (hM : ‖continuousCircleJacobi α a b φ‖ ≤ M)
    {f g : ℝ → ℝ} (ε : ℝ) (hε : ∀ e ∈ Set.Icc (-M) M, ‖f e-g e‖ ≤ ε) :
    dist (continuousCircleEmpiricalTest α a b N f φ) (continuousCircleEmpiricalTest α a b N g φ) ≤ ε := by
  have he (i : Fin N) : continuousCircleFiniteEigenvalues α a b N φ i ∈ Set.Icc (-M) M :=
    abs_le.mp ((compressedRowEigenvalues_abs_le N (continuousCircleJacobi_selfAdjoint α a b φ) i).trans hM)
  have hh (i : Fin N) := hε _ (he i)
  simp only [dist_eq_norm,continuousCircleEmpiricalTest,← sub_div,← Finset.sum_sub_distrib,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
  calc
    _ ≤ ∑ i : Fin N, |f (continuousCircleFiniteEigenvalues α a b N φ i) -
        g (continuousCircleFiniteEigenvalues α a b N φ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, ε := Finset.sum_le_sum fun i _ => hh i
    _ = ε*(N : ℝ) := by simp [mul_comm]



/-- Pointwise weak convergence of the finite Dirichlet empirical
distribution to the Haar mean of the actual site spectral probabilities. -/
theorem tendsto_continuousCircleEmpirical (α : ℝ) (hα : Irrational α)
    (a b : C(𝕋,ℝ)) (φ : 𝕋) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun N => continuousCircleEmpiricalTest α a b N f φ) atTop
      (𝓝 (∫ θ, (∫ e, f e ∂continuousCircleRowMeasure α a b θ) ∂μ₀)) := by
  obtain ⟨M,hM,hrow⟩ := continuousCircle_common_bound α a b
  let G (g : ℝ → ℝ) (θ : 𝕋) := ∫ e, g e ∂continuousCircleRowMeasure α a b θ
  have hi g (hg : Continuous g) : Integrable (G g) μ₀ :=
    (continuous_integral_circleRow α a b g hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp (q : ℝ[X]) : Tendsto (fun N => continuousCircleEmpiricalTest α a b N q.eval φ)
      atTop (𝓝 (∫ θ, G q.eval θ ∂μ₀)) := by
    unfold G
    simp_rw [fun θ => circle_integral_poly_on_interval q (hrow θ)]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul,continuousCircleEmpirical_polynomial]
      exact tendsto_finsetSum _ fun i _ => (tendsto_continuousCircleEmpirical_pow α hα a b φ i).const_mul _
    · exact fun i _ => (hi _ (continuous_id.pow i)).const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q,hq⟩ := approximate_on_compact (Icc (-M) M) isCompact_Icc
    f hf.continuousOn (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hp q) (ε/3) (by positivity),eventually_gt_atTop 0] with N hN hN₀
  have hb := continuousCircleEmpirical_dist α a b φ hN₀ (hM φ)
    (ε/3) (fun x hx => (hq x hx).le)
  have hc : dist (∫ θ, G q.eval θ ∂μ₀) (∫ θ, G f θ ∂μ₀) ≤ ε/3 := by
    rw [dist_eq_norm,← integral_sub (hi _ q.continuous) (hi _ hf)]
    suffices H : ∀ᵐ θ ∂μ₀, ‖G q.eval θ - G f θ‖ ≤ ε/3 by
      simpa using norm_integral_le_of_norm_le_const H
    apply Eventually.of_forall
    intro θ
    have hd := integral_dist_le_of_ae_compact isCompact_Icc (hrow θ) q.continuous hf
      (ε/3) (fun x hx => (hq x hx).le)
    simpa only [dist_eq_norm,G] using hd
  have hd := dist_triangle4 (continuousCircleEmpiricalTest α a b N f φ)
    (continuousCircleEmpiricalTest α a b N q.eval φ)
    (∫ θ, G q.eval θ ∂μ₀) (∫ θ, G f θ ∂μ₀)
  rw [dist_comm] at hb
  change dist (continuousCircleEmpiricalTest α a b N f φ) (∫ θ, G f θ ∂μ₀) < ε
  linarith

/-- The closed CDF of the Haar-averaged site probabilities. -/
def continuousCircleIDS (α : ℝ) (a b : C(𝕋,ℝ)) (E : ℝ) : ℝ :=
  ∫ θ, (continuousCircleRowMeasure α a b θ).real (Iic E) ∂μ₀

/-- The normalized count of actual finite-volume eigenvalues at or below E. -/
def continuousCircleEmpiricalBelow (α : ℝ) (a b : C(𝕋,ℝ)) (N : ℕ) (E : ℝ) (φ : 𝕋) : ℝ :=
  continuousCircleEmpiricalTest α a b N (fun e => if e ≤ E then 1 else 0) φ

private def circleGapCutoff (a b e : ℝ) : ℝ := max 0 (min 1 ((b-e)/(b-a)))

private theorem continuous_circleGapCutoff (a b : ℝ) : Continuous (circleGapCutoff a b) := by
  unfold circleGapCutoff
  fun_prop

private theorem circleGapCutoff_bounds (a b e : ℝ) : 0 ≤ circleGapCutoff a b e ∧ circleGapCutoff a b e ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem circleGapCutoff_one {a b e : ℝ} (hab : a < b) (he : e ≤ a) : circleGapCutoff a b e = 1 := by
  unfold circleGapCutoff
  rw [min_eq_left ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)),max_eq_right zero_le_one]

private theorem circleGapCutoff_zero {a b e : ℝ} (hab : a < b) (he : b ≤ e) : circleGapCutoff a b e = 0 := by
  unfold circleGapCutoff
  rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
    (sub_pos.mpr hab).le))]

private theorem continuousCircle_cutoff_integral (α : ℝ) (a b : C(𝕋,ℝ)) (θ : 𝕋)
    {l r E : ℝ} (hlr : l < r) (hl : l ≤ E) (hr : E ≤ r)
    (hgap : ∀ e ∈ Ioc l r, e ∉ spectrum ℝ (continuousCircleJacobi α a b θ)) :
    (∫ e, circleGapCutoff l r e ∂continuousCircleRowMeasure α a b θ) =
      (continuousCircleRowMeasure α a b θ).real (Iic E) := by
  let ν := continuousCircleRowMeasure α a b θ
  let f := (Iic E).indicator (fun _ : ℝ => (1 : ℝ))
  have he : ∀ᵐ e ∂ν, circleGapCutoff l r e = f e := by
    change ∀ᵐ e ∂continuousCircleRowMeasure α a b θ, circleGapCutoff l r e = f e
    unfold continuousCircleRowMeasure rowEnergyMeasure
    apply (ae_map_iff continuous_subtype_val.aemeasurable ?_).mpr
    · apply Eventually.of_forall
      intro e
      by_cases h : (e : ℝ) ≤ l
      · rw [circleGapCutoff_one hlr h, show f e = 1 from
          indicator_of_mem (show (e : ℝ) ∈ Iic E from h.trans hl) _]
      · have hei : r < (e : ℝ) := lt_of_not_ge (fun hi =>
          hgap e ⟨lt_of_not_ge h,hi⟩ e.property)
        rw [circleGapCutoff_zero hlr hei.le,show f e = 0 from indicator_of_notMem
          (show (e : ℝ) ∉ Iic E from not_le.mpr (hr.trans_lt hei)) _]
    · exact measurableSet_eq_fun (continuous_circleGapCutoff l r).measurable
        (measurable_const.indicator measurableSet_Iic)
  rw [integral_congr_ae he]
  simp [f,ν,integral_indicator measurableSet_Iic,Measure.real_def]

/-- At every phase, the actual finite-volume eigenvalue counts converge
at a gap energy, with no uncut-orbit hypothesis. -/
theorem tendsto_continuousCircleEmpiricalBelow_of_gap (α : ℝ) (hα : Irrational α)
    (a b : C(𝕋,ℝ)) (φ : 𝕋) {l E r : ℝ} (hl : l < E) (hr : E < r)
    (hgap : ∀ θ, ∀ e ∈ Ioc l r, e ∉ spectrum ℝ (continuousCircleJacobi α a b θ)) :
    Tendsto (fun N => continuousCircleEmpiricalBelow α a b N E φ) atTop
      (𝓝 (continuousCircleIDS α a b E)) := by
  have hA := tendsto_continuousCircleEmpirical α hα a b φ (circleGapCutoff l E)
    (continuous_circleGapCutoff l E)
  have hB := tendsto_continuousCircleEmpirical α hα a b φ (circleGapCutoff E r)
    (continuous_circleGapCutoff E r)
  simp_rw [fun θ => continuousCircle_cutoff_integral α a b θ hl hl.le le_rfl
    (fun e he => hgap θ e ⟨he.1,he.2.trans hr.le⟩)] at hA
  simp_rw [fun θ => continuousCircle_cutoff_integral α a b θ hr le_rfl hr.le
    (fun e he => hgap θ e ⟨hl.trans he.1,he.2⟩)] at hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hA hB
  · apply Eventually.of_forall
    intro N
    unfold continuousCircleEmpiricalBelow continuousCircleEmpiricalTest
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    dsimp only
    split
    · exact (circleGapCutoff_bounds _ _ _).2
    · exact (circleGapCutoff_zero hl (le_of_not_ge (by assumption))).le
  · apply Eventually.of_forall
    intro N
    unfold continuousCircleEmpiricalBelow continuousCircleEmpiricalTest
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    dsimp only
    split
    · exact (circleGapCutoff_one hr (by assumption)).ge
    · exact (circleGapCutoff_bounds _ _ _).1

/-- A single phase resolvent assumption suffices, since covariance and
irrationality identify the spectra of all sampled rows. -/
theorem tendsto_continuousCircleEmpiricalBelow_of_resolvent (α : ℝ) (hα : Irrational α)
    (a b : C(𝕋,ℝ)) (φ : 𝕋) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b 0)) :
    Tendsto (fun N => continuousCircleEmpiricalBelow α a b N E φ) atTop
      (𝓝 (continuousCircleIDS α a b E)) := by
  let J := continuousCircleJacobi α a b 0
  let U : Set ℝ := Complex.ofReal ⁻¹' (spectrum ℂ J)ᶜ
  have hU : IsOpen U := (spectrum.isClosed J).isOpen_compl.preimage Complex.continuous_ofReal
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU E hE
  refine tendsto_continuousCircleEmpiricalBelow_of_gap α hα a b φ
    (sub_lt_self E (half_pos hδ)) (lt_add_of_pos_right E (half_pos hδ)) ?_
  intro θ e he hsp
  have he' : e ∈ U := hball (by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [he.1,he.2])
  apply he'
  rw [← continuousCircleJacobi_spectrum_eq α hα a b θ 0]
  exact (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := RowOperator)
    (a := continuousCircleJacobi α a b θ) (r := e)).mpr hsp

#print axioms tendsto_continuousCircleEmpirical
#print axioms tendsto_continuousCircleEmpiricalBelow_of_gap

/-- Strict-above eigenvalue count, with endpoint convention matching Sturm. -/
def continuousCircleEmpiricalAbove (α : ℝ) (a b : C(𝕋,ℝ)) (N : ℕ) (E : ℝ) (φ : 𝕋) : ℝ :=
  continuousCircleEmpiricalTest α a b N (fun e => if E < e then 1 else 0) φ

theorem continuousCircleEmpirical_below_add_above (α : ℝ) (a b : C(𝕋,ℝ)) {N : ℕ}
    (hN : 0 < N) (E : ℝ) (φ : 𝕋) :
    continuousCircleEmpiricalBelow α a b N E φ +
      continuousCircleEmpiricalAbove α a b N E φ = 1 := by
  simp only [continuousCircleEmpiricalBelow,continuousCircleEmpiricalAbove,continuousCircleEmpiricalTest,
    ← add_div,← Finset.sum_add_distrib]
  have h (i : Fin N) :
      (if continuousCircleFiniteEigenvalues α a b N φ i ≤ E then (1 : ℝ) else 0) +
      (if E < continuousCircleFiniteEigenvalues α a b N φ i then (1 : ℝ) else 0) = 1 := by
    by_cases hi : continuousCircleFiniteEigenvalues α a b N φ i ≤ E
    · simp [hi,not_lt.mpr hi]
    · simp [hi,lt_of_not_ge hi]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast hN.ne')

theorem tendsto_continuousCircleEmpiricalAbove_of_resolvent (α : ℝ) (hα : Irrational α)
    (a b : C(𝕋,ℝ)) (φ : 𝕋) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b 0)) :
    Tendsto (fun N => continuousCircleEmpiricalAbove α a b N E φ) atTop
      (𝓝 (1 - continuousCircleIDS α a b E)) := by
  refine (tendsto_const_nhds.sub
    (tendsto_continuousCircleEmpiricalBelow_of_resolvent α hα a b φ E hE)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  linarith only [continuousCircleEmpirical_below_add_above α a b hN E φ]

private theorem circleCutoff_integral_tendsto_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (E : ℝ) :
    Tendsto (fun n => ∫ e, countCutoff E n e ∂ν) atTop (𝓝 (ν.real (Iic E))) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
    (fun n => (continuous_countCutoff E n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun e => by
      rw [Real.norm_of_nonneg (countCutoff_nonneg E n e)]
      exact countCutoff_le_one E n e)
    (Eventually.of_forall (countCutoff_tendsto E))
  simpa only [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply_univ] using ht

private theorem measurable_continuousCircleRow_cdf (α : ℝ) (a b : C(𝕋,ℝ)) (E : ℝ) :
    Measurable (fun φ => (continuousCircleRowMeasure α a b φ).real (Iic E)) := by
  apply measurable_of_tendsto_metrizable
    (fun n => (continuous_integral_circleRow α a b _ (continuous_countCutoff E n)).measurable)
  exact tendsto_pi_nhds.mpr fun φ =>
    circleCutoff_integral_tendsto_cdf (continuousCircleRowMeasure α a b φ) E

theorem measurable_continuousCircleRowMeasure (α : ℝ) (a b : C(𝕋,ℝ)) :
    Measurable (continuousCircleRowMeasure α a b) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic
  rintro _ ⟨E,rfl⟩
  have h := (measurable_continuousCircleRow_cdf α a b E).ennreal_ofReal
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

/-- Haar average of the site spectral probabilities as an energy measure. -/
def continuousCircleDensity (α : ℝ) (a b : C(𝕋,ℝ)) : Measure ℝ :=
  Measure.bind μ₀ (continuousCircleRowMeasure α a b)

instance (α : ℝ) (a b : C(𝕋,ℝ)) : IsProbabilityMeasure (continuousCircleDensity α a b) := by
  constructor
  unfold continuousCircleDensity
  rw [Measure.bind_apply MeasurableSet.univ (measurable_continuousCircleRowMeasure α a b).aemeasurable]
  simp

theorem continuousCircleIDS_eq_density_cdf (α : ℝ) (a b : C(𝕋,ℝ)) (E : ℝ) :
    continuousCircleIDS α a b E = (continuousCircleDensity α a b).real (Iic E) := by
  let F (φ : 𝕋) := (continuousCircleRowMeasure α a b φ).real (Iic E)
  have hi : Integrable F μ₀ := by
    apply (integrable_const (1 : ℝ)).mono' (measurable_continuousCircleRow_cdf α a b E).aestronglyMeasurable
    filter_upwards [] with φ
    change ‖((continuousCircleRowMeasure α a b φ) (Iic E)).toReal‖ ≤ 1
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (prob_le_one (s := Iic E))).trans_eq ENNReal.toReal_one
  have hh : ENNReal.ofReal (∫ φ, F φ ∂μ₀) = continuousCircleDensity α a b (Iic E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
      continuousCircleDensity,
      Measure.bind_apply measurableSet_Iic (measurable_continuousCircleRowMeasure α a b).aemeasurable]
    exact lintegral_congr fun _ => ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hnn : 0 ≤ ∫ φ, F φ ∂μ₀ := integral_nonneg fun _ => ENNReal.toReal_nonneg
  have he : (ENNReal.ofReal (∫ φ, F φ ∂μ₀)).toReal =
      (continuousCircleDensity α a b (Iic E)).toReal := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_ofReal hnn] at he
  exact he

/-- For the physical samplers, the closed CDF is the plane IDS. -/
theorem continuousCircleIDS_eastward (α : ℝ) (t : Hoppings) (E : ℝ) :
    continuousCircleIDS α (eastwardCircleBondSample α t) (eastwardCircleSiteSample α t) E =
      integratedCount (hamiltonian α t) E := by
  rw [integratedCount_eq_phase_mean_rowCDF]
  unfold continuousCircleIDS
  apply integral_congr_ae
  refine Eventually.of_forall fun φ => ?_
  have hrow : continuousCircleRowMeasure α (eastwardCircleBondSample α t)
      (eastwardCircleSiteSample α t) φ = eastwardRowMeasure α t φ := by
    rw [eastward_modulusRowMeasure_eq α t φ]
    unfold continuousCircleRowMeasure
    have aux (J K : RowOperator) (hJ : IsSelfAdjoint J) (hK : IsSelfAdjoint K) (e : J = K) :
        rowEnergyMeasure J hJ = rowEnergyMeasure K hK := by
      subst K
      rfl
    exact aux _ _ _ _ (continuousCircleJacobi_eastward α t φ)
  exact congrArg (fun ν : Measure ℝ => ν.real (Iic E)) hrow

theorem continuousCircleFiniteCompression_matrix (α : ℝ) (a b : C(𝕋,ℝ)) (φ : 𝕋)
    (N : ℕ) :
    let c := (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
    LinearMap.toMatrix c c (finiteRowCompression N (continuousCircleJacobi α a b φ)).toLinearMap =
      (realJacobiFiniteMatrix (fun n : ℕ => continuousCircleSample α a φ n) (fun n : ℕ => continuousCircleSample α b φ n) N).map
        Complex.ofRealHom := by
  dsimp only
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (EuclideanSpace.basisFun (Fin N) ℂ).repr
    (finiteRowCompression N (continuousCircleJacobi α a b φ) ((EuclideanSpace.basisFun (Fin N) ℂ) j)) i = _
  rw [OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]
  rw [map_one,one_mul]
  change finiteRowCompression N (continuousCircleJacobi α a b φ) (PiLp.single 2 j 1) i = _
  rw [finiteRowCompression_apply,finiteRowInclusion_single,continuousCircleJacobi_apply]
  simp only [Matrix.map_apply,realJacobiFiniteMatrix,Reflection.tilingMatrix,Matrix.of_apply,zero_add]
  have hs (p : ℤ) : (lp.single 2 (j.val : ℤ) (1 : ℂ) : Row) p =
      if p = (j.val : ℤ) then 1 else 0 := by
    by_cases he : p = (j.val : ℤ)
    · subst p
      rw [ite_eq_left rfl,lp.single_apply_self]
    · rw [ite_eq_right he,lp.single_apply_ne 2 _ _ he]
  simp only [hs]
  by_cases h : i.val = j.val
  · have he : i = j := Fin.ext h
    subst j
    simp [show (i.val : ℤ)-1 ≠ i.val by omega,show (i.val : ℤ)+1 ≠ i.val by omega]
  · have hi : (i.val : ℤ) ≠ (j.val : ℤ) := by exact_mod_cast h
    rw [ite_eq_right h,ite_eq_right hi]
    by_cases hu : j.val = i.val+1
    · have hplus : (i.val : ℤ)+1 = j.val := by omega
      have hminus : (i.val : ℤ)-1 ≠ j.val := by omega
      rw [ite_eq_left hu,ite_eq_left hplus,ite_eq_right hminus]
      simp
    · have hplus : (i.val : ℤ)+1 ≠ j.val := by omega
      rw [ite_eq_right hu,ite_eq_right hplus]
      by_cases hl : i.val = j.val+1
      · have hminus : (i.val : ℤ)-1 = (j.val : ℤ) := by omega
        rw [ite_eq_left hl,ite_eq_left hminus,hminus]
        simp
      · have hminus : (i.val : ℤ)-1 ≠ j.val := by omega
        rw [ite_eq_right hl,ite_eq_right hminus]
        simp

theorem continuousCircleFiniteEigenvalues_multiset (α : ℝ) (u v : C(𝕋,ℝ)) (N : ℕ) (φ : 𝕋) :
    Multiset.map (continuousCircleFiniteEigenvalues α u v N φ) (Finset.univ : Finset (Fin N)).val =
      Multiset.map (jacobiFiniteEigenvalues (fun n : ℕ => continuousCircleSample α u φ n)
        (fun n : ℕ => continuousCircleSample α v φ n) N)
        (Finset.univ : Finset (Fin N)).val := by
  let J := continuousCircleJacobi α u v φ
  let A := finiteRowCompression N J
  let hA := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (finiteRowCompression_selfAdjoint N (continuousCircleJacobi_selfAdjoint α u v φ))
  let a := (fun n : ℕ => continuousCircleSample α u φ n)
  let b := (fun n : ℕ => continuousCircleSample α v φ n)
  let M := realJacobiFiniteMatrix a b N
  let hM := realJacobiFiniteMatrix_isHermitian a b N
  have hchar : A.toLinearMap.charpoly = M.charpoly.map Complex.ofRealHom := by
    rw [← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun (Fin N) ℂ).toBasis]
    exact (congrArg Matrix.charpoly (continuousCircleFiniteCompression_matrix α u v φ N)).trans
      (Matrix.charpoly_map M Complex.ofRealHom)
  have hroots := congrArg Polynomial.roots hchar
  rw [hA.roots_charpoly_eq_eigenvalues (finrank_finiteRowSpace N),
    hM.splits_charpoly.roots_map_of_injective Complex.ofReal_injective,
    hM.roots_charpoly_eq_eigenvalues] at hroots
  have hr := congrArg (Multiset.map Complex.re) hroots
  simpa [Multiset.map_map,Function.comp_def,continuousCircleFiniteEigenvalues,compressedRowEigenvalues,
    jacobiFiniteEigenvalues,hA,hM,J,a,b] using hr

/-- Count exactly the eigenvalues of the tridiagonal Dirichlet matrix
used in finite oscillation, preserving multiplicity and the strict endpoint. -/
theorem continuousCircleEmpiricalAbove_eq_sturm (α : ℝ) (a b : C(𝕋,ℝ))
    (N : ℕ) (E : ℝ) (φ : 𝕋) :
    continuousCircleEmpiricalAbove α a b N E φ =
      ({i : Fin N | E < jacobiFiniteEigenvalues (fun n : ℕ => continuousCircleSample α a φ n)
          (fun n : ℕ => continuousCircleSample α b φ n) N i}.ncard : ℝ)/(N : ℝ) := by
  have hcount (f : Fin N → ℝ) :
      (∑ i : Fin N, if E < f i then (1 : ℝ) else 0) = ({i : Fin N | E < f i}.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card' ({i : Fin N | E < f i} : Set (Fin N))]
    simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
    have h : ((Finset.univ : Finset (Fin N)).filter fun i => E < f i) =
        ({i : Fin N | E < f i} : Set (Fin N)).toFinset := by
      ext i
      simp
    rw [h]
  unfold continuousCircleEmpiricalAbove continuousCircleEmpiricalTest
  rw [← hcount]
  congr 1
  have h := congrArg (fun z : Multiset ℝ => (z.map (fun x => if E < x then (1 : ℝ) else 0)).sum)
    (continuousCircleFiniteEigenvalues_multiset α a b N φ)
  simpa only [Multiset.map_map,Function.comp_def,Finset.sum] using h

#print axioms tendsto_continuousCircleEmpiricalAbove_of_resolvent
#print axioms continuousCircleIDS_eq_density_cdf
#print axioms continuousCircleIDS_eastward
#print axioms continuousCircleEmpiricalAbove_eq_sturm
end ExtendedHarper
