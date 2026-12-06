import ExtendedHarper.OrbitFejer
import ExtendedHarper.JacobiPhase
import ExtendedHarper.JacobiAveragedMoments

/-! Pointwise orbit means for the Harper circle, the first input to the
pointwise finite-Dirichlet IDS limit in DFZ (1.7). -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology
open scoped BigOperators InnerProductSpace Polynomial
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local instance : Fact (0 < PhasePeriod) := phasePeriod_pos
set_option maxHeartbeats 1500000

private theorem harper_fourier_nonresonance {α : ℝ} (hα : Irrational α)
    {k : ℤ} (hk : k ≠ 0) : fourier k (longitudinalRotation α 1) ≠ (1 : ℂ) := by
  intro h
  unfold longitudinalRotation at h
  rw [fourier_coe_apply, Complex.exp_eq_one_iff] at h
  obtain ⟨m,hm⟩ := h
  have hh := congrArg Complex.im hm
  simp [Complex.mul_im] at hh
  try unfold PhasePeriod at hh
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hp] at hh
  simp [Complex.mul_im] at hh
  apply hα.ne_rational m k
  apply (eq_div_iff (by exact_mod_cast hk : (k : ℝ) ≠ 0)).mpr
  apply mul_left_cancel₀ (a := 2 * Real.pi) (mul_ne_zero (by norm_num) hp)
  nlinarith only [hh]

private theorem orbitMean_fourier (α : ℝ) (φ : PhaseCircle) (k : ℤ) (N : ℕ) :
    orbitMean (fourier k) (longitudinalRotation α 1) N φ =
      fourier k φ * orbitGeometric (fourier k (longitudinalRotation α 1)) N := by
  simp only [orbitMean, orbitGeometric, fourier_add_phase, fourier_nsmul_phase,
    ← Finset.mul_sum, mul_left_comm]

private theorem tendsto_orbitMean_fourier (α : ℝ) (hα : Irrational α) (φ : PhaseCircle) (k : ℤ) :
    Tendsto (fun N => orbitMean (fourier k) (longitudinalRotation α 1) N φ) atTop
      (𝓝 (∫ θ, fourier k θ ∂μ₀)) := by
  by_cases hk : k = 0
  · subst k
    have h : ∀ᶠ N : ℕ in atTop,
        orbitMean (fourier (0 : ℤ)) (longitudinalRotation α 1) N φ = 1 := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp [orbitMean, nsmul_eq_mul, hn]
    have hl := tendsto_const_nhds.congr' (h.mono fun _ h => h.symm)
    simpa using hl
  · let z := fourier k (longitudinalRotation α 1)
    have hz : z ≠ 1 := harper_fourier_nonresonance hα hk
    have hzi : ‖z‖ = 1 := fourier_norm_phase _ _
    have hi : (∫ θ, fourier k θ ∂μ₀) = 0 := by
      have h := integral_add_right_eq_self (μ := μ₀)
        (fun θ => fourier k θ) (longitudinalRotation α 1)
      simp_rw [fourier_add_phase] at h
      rw [integral_mul_const] at h
      change (∫ θ, fourier k θ ∂μ₀) * z = (∫ θ, fourier k θ ∂μ₀) at h
      have hprod : (∫ θ, fourier k θ ∂μ₀) * (z-1) = 0 := by
        rw [mul_sub,mul_one,h,sub_self]
      exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hz)
    have hg : Tendsto (fun N => orbitGeometric z N) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h_inv : Tendsto (fun N : ℕ => 2 / ((N : ℝ)*‖z-1‖)) atTop (𝓝 0) := by
        have he : (fun N : ℕ => (2 : ℝ) / ((N : ℝ)*‖z-1‖)) =
            (fun N : ℕ => (2 / ‖z-1‖) * (N : ℝ)⁻¹) := by
          ext N
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        rw [he]
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2/‖z-1‖)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h_inv
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact orbitGeometric_small_divisor_bound hzi hN hz
    simp_rw [orbitMean_fourier,hi]
    simpa [z] using hg.const_mul (fourier k φ)

private theorem orbitMean_distance (ω φ : PhaseCircle) (f g : C(PhaseCircle,ℂ))
    {N : ℕ} (hN : 0 < N) :
    dist (orbitMean f ω N φ) (orbitMean g ω N φ) ≤ dist f g := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [dist_eq_norm, orbitMean, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
    norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ hN').mpr
  calc
    _ ≤ ∑ j ∈ Finset.range N, ‖f (φ+j • ω)-g (φ+j • ω)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range N, ‖f-g‖ := Finset.sum_le_sum fun j _ =>
      (f-g).norm_coe_le_norm (φ+j • ω)
    _ = _ := by simp [nsmul_eq_mul]

private theorem harperCircle_integral_integrable (f : C(PhaseCircle,ℂ)) :
    Integrable f μ₀ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem harperCircle_integral_distance (f g : C(PhaseCircle,ℂ)) :
    dist (∫ x, f x ∂μ₀) (∫ x, g x ∂μ₀) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm,
    ← integral_sub (harperCircle_integral_integrable f) (harperCircle_integral_integrable g)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ₀)
    (f := fun x => f x-g x) (C := ‖f-g‖)
    (Eventually.of_forall fun x => (f-g).norm_coe_le_norm x)

/-- Pointwise equidistribution on the irrational phase circle, verified
first on Fourier characters and then extended by sup-norm density. -/
theorem tendsto_harperCircle_orbitMean (α : ℝ) (hα : Irrational α)
    (φ : PhaseCircle) (f : C(PhaseCircle,ℂ)) :
    Tendsto (fun N => orbitMean f (longitudinalRotation α 1) N φ) atTop
      (𝓝 (∫ θ, f θ ∂μ₀)) := by
  let ω := longitudinalRotation α 1
  let S : Submodule ℂ C(PhaseCircle,ℂ) := Submodule.span ℂ (Set.range (@fourier PhasePeriod))
  have hfinite : ∀ f ∈ S,
      Tendsto (fun N => orbitMean f ω N φ) atTop (𝓝 (∫ θ, f θ ∂μ₀)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨k,rfl⟩ := h
      exact tendsto_orbitMean_fourier α hα φ k
    | zero => simp [orbitMean]
    | add f g hf hg hf' hg' =>
      rw [show (∫ θ, (f+g) θ ∂μ₀) = (∫ θ, f θ ∂μ₀)+(∫ θ, g θ ∂μ₀) from
        integral_add (harperCircle_integral_integrable f) (harperCircle_integral_integrable g)]
      simpa only [orbitMean, ContinuousMap.add_apply, Finset.sum_add_distrib,mul_add] using hf'.add hg'
    | smul d f hf hf' =>
      rw [show (∫ θ, (d • f) θ ∂μ₀) = d*(∫ θ, f θ ∂μ₀) from integral_const_mul _ _]
      simpa only [orbitMean, ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]
        using hf'.const_mul d
  have hc : f ∈ closure (S : Set C(PhaseCircle,ℂ)) := by
    rw [← Submodule.topologicalClosure_coe]
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_fourier_closure_eq_top (T := PhasePeriod)]
    exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨g,hgs,hfg⟩ := Metric.mem_closure_iff.mp hc (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hfinite g hgs) (ε/3) (by positivity),
    eventually_gt_atTop 0] with N hn hN
  calc
    _ ≤ dist (orbitMean f ω N φ) (orbitMean g ω N φ) +
        dist (orbitMean g ω N φ) (∫ θ, g θ ∂μ₀) +
        dist (∫ θ, g θ ∂μ₀) (∫ θ, f θ ∂μ₀) := dist_triangle4 _ _ _ _
    _ < ε := by
      have hb := orbitMean_distance ω φ f g hN
      have hm := harperCircle_integral_distance g f
      rw [dist_comm g f] at hm
      linarith


private theorem harper_phaseNat (α : ℝ) (j : ℕ) :
    longitudinalRotation α (j : ℤ) = j • longitudinalRotation α 1 := by
  unfold longitudinalRotation
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  simp [nsmul_eq_mul]
  ring

private theorem orbitMean_real_re (α : ℝ) (φ : PhaseCircle)
    (f : C(PhaseCircle,ℝ)) (N : ℕ) :
    (orbitMean (fun θ => (f θ : ℂ)) (longitudinalRotation α 1) N φ).re =
      (∑ i : Fin N, f (φ+longitudinalRotation α (i.val : ℤ)))/(N : ℝ) := by
  simp_rw [harper_phaseNat]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (φ+j • longitudinalRotation α 1))]
  unfold orbitMean
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem tendsto_harperCircle_real_orbitMean (α : ℝ) (hα : Irrational α)
    (φ : PhaseCircle) (f : C(PhaseCircle,ℝ)) :
    Tendsto (fun N => (∑ i : Fin N, f (φ+longitudinalRotation α (i.val : ℤ)))/(N : ℝ))
      atTop (𝓝 (∫ θ, f θ ∂μ₀)) := by
  let g : C(PhaseCircle,ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_harperCircle_orbitMean α hα φ g)
  simpa only [Function.comp_def,g,ContinuousMap.coe_mk,orbitMean_real_re,
    integral_complex_ofReal,Complex.ofReal_re] using h

/-- Pointwise moment limit for the actual finite Dirichlet restrictions.
The boundary error is (O(k/N)) at each fixed power and each phase. -/
theorem tendsto_rowEmpirical_pow (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (φ : AddCircle PhasePeriod) (k : ℕ) :
    Tendsto (fun N => rowEmpiricalTest α t N (fun e => e^k) φ)
      atTop (𝓝 (∫ e : ℝ, e^k ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t))) := by
  obtain ⟨M,hM₀,_,hM⟩ := eastwardRow_common_bound α t
  let w (p : ℤ) (θ : AddCircle PhasePeriod) := ((((eastwardModulusRow α t θ)^k) (rowSource p)) p).re
  let L := ∫ e : ℝ, e^k ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)
  have hw : (∫ θ, w 0 θ ∂μ₀) = L := by
    unfold L
    rw [phase_mean_site_integral _ _ _ (by fun_prop)]
    congr 1
    funext θ
    rw [eastward_modulusRowMeasure_eq,
      integral_rowEnergyMeasure_continuous _ _ _ (by fun_prop),
      cfc_pow_id (R := ℝ) _ k (eastwardModulusRow_selfAdjoint α t θ)]
    unfold rowMeanReal
    change _ = (inner ℂ (lp.single 2 (0 : ℤ) (1 : ℂ) : Row) _).re
    rw [lp.inner_single_left]
    simp [rowOrigin,w,rowSource]
  let D (N : ℕ) := (∑ i : Fin N, w (i.val : ℤ) φ)/(N : ℝ)
  have hd : Tendsto D atTop (𝓝 L) := by
    let f : C(PhaseCircle,ℝ) := ⟨w 0, continuous_modulusRow_diagonal α t 0 k⟩
    have he := tendsto_harperCircle_real_orbitMean α hα φ f
    change Tendsto (fun N => (∑ i : Fin N, w 0 (φ+longitudinalRotation α (i.val : ℤ)))/(N : ℝ))
      atTop (𝓝 (∫ θ, w 0 θ ∂μ₀)) at he
    rw [hw] at he
    convert he using 1
    funext N
    simp only [D,w]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg Complex.re (modulusRow_pow_diagonal_rotate α t φ i.val k)
  let F (N : ℕ) := rowEmpiricalTest α t N (fun e => e^k) φ
  have herr (N : ℕ) : |F N-D N| ≤ (4*k : ℝ)*M^k/(N : ℝ) := by
    simp only [F,D,rowEmpiricalTest,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    exact div_le_div_of_nonneg_right (rowSum_power_error α t φ N k M (hM φ)) (by positivity)
  have hs : Tendsto (fun N => F N-D N) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun N => by simpa [Real.norm_eq_abs] using herr N)
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((4*k : ℝ)*M^k))
  simpa only [sub_add_cancel,zero_add,F] using hs.add hd

#print axioms tendsto_harperCircle_orbitMean
#print axioms tendsto_rowEmpirical_pow
private theorem rowEmpirical_polynomial (α : ℝ) (t : Hoppings) (N : ℕ) (q : ℝ[X])
    (φ : AddCircle PhasePeriod) :
    rowEmpiricalTest α t N q.eval φ =
      ∑ k ∈ q.support, q.coeff k * rowEmpiricalTest α t N (fun e => e^k) φ := by
  unfold rowEmpiricalTest
  simp_rw [show ∀ e : ℝ, q.eval e = ∑ k ∈ q.support, q.coeff k * e^k from fun _ => q.eval_eq_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum,mul_div_assoc]

private theorem rowEmpirical_dist (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod)
    {N : ℕ} (hN : 0 < N) {M : ℝ} (hM : ‖eastwardModulusRow α t φ‖ ≤ M)
    {f g : ℝ → ℝ} (ε : ℝ) (hε : ∀ e ∈ Set.Icc (-M) M, ‖f e-g e‖ ≤ ε) :
    dist (rowEmpiricalTest α t N f φ) (rowEmpiricalTest α t N g φ) ≤ ε := by
  have he (i : Fin N) : eastwardCompressedEigenvalues α t N φ i ∈ Set.Icc (-M) M :=
    abs_le.mp ((compressedRowEigenvalues_abs_le N (eastwardModulusRow_selfAdjoint α t φ) i).trans hM)
  have hh (i : Fin N) := hε _ (he i)
  simp only [dist_eq_norm,rowEmpiricalTest,← sub_div,← Finset.sum_sub_distrib,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
  calc
    _ ≤ ∑ i : Fin N, |f (eastwardCompressedEigenvalues α t N φ i) -
        g (eastwardCompressedEigenvalues α t N φ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, ε := Finset.sum_le_sum fun i _ => hh i
    _ = ε*(N : ℝ) := by simp [mul_comm]

/-- Weak convergence of the actual finite-row empirical probabilities,
at each phase, tested on continuous functions on their common compact spectrum. -/
theorem tendsto_rowEmpirical (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (φ : AddCircle PhasePeriod) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun N => rowEmpiricalTest α t N f φ)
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
  have hp (q : ℝ[X]) : Tendsto (fun N => rowEmpiricalTest α t N q.eval φ)
      atTop (𝓝 (∫ e, q.eval e ∂μ)) := by
    have he : (∫ e, q.eval e ∂μ) = ∑ i ∈ q.support, q.coeff i*(∫ e : ℝ, e^i ∂μ) := by
      simp_rw [show ∀ e : ℝ, q.eval e = ∑ i ∈ q.support, q.coeff i*e^i from fun _ => q.eval_eq_sum]
      rw [integral_finsetSum]
      · simp [integral_const_mul]
      · exact fun i _ => integrable_continuous_of_ae_compact isCompact_Icc hμ
          (continuous_const.mul (continuous_id.pow i))
    simp_rw [rowEmpirical_polynomial,he]
    exact tendsto_finsetSum _ fun i _ => (tendsto_rowEmpirical_pow α hα t φ i).const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q,hq⟩ := approximate_on_compact _ (isCompact_Icc (a := -M) (b := M))
    f hf.continuousOn (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hp q) (ε/3) (by positivity),eventually_gt_atTop 0] with N hN hN₀
  have hb := rowEmpirical_dist α t φ hN₀ (hM φ) (ε/3) (fun x hx => (hq x hx).le)
  have hc := integral_dist_le_of_ae_compact isCompact_Icc hμ q.continuous hf (ε/3) (fun x hx => (hq x hx).le)
  have hd := dist_triangle4 (rowEmpiricalTest α t N f φ) (rowEmpiricalTest α t N q.eval φ)
    (∫ e, q.eval e ∂μ) (∫ e, f e ∂μ)
  rw [dist_comm] at hb
  change dist (rowEmpiricalTest α t N f φ) (∫ e, f e ∂μ) < ε
  linarith

#print axioms tendsto_rowEmpirical

end ExtendedHarper
