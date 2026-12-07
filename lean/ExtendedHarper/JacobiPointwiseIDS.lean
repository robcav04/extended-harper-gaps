import ExtendedHarper.OrbitFejer
import ExtendedHarper.JacobiPhase
import ExtendedHarper.JacobiAveragedMoments

/-! Pointwise orbit means on the phase circle, the first step towards the pointwise
limit of the finite Dirichlet counts in DFZ (1.7). -/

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

/-- Pointwise equidistribution on the irrational phase circle: first for Fourier
characters, then by density in the supremum norm. -/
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

end ExtendedHarper
