import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import ExtendedHarper.JacobiPointwiseIDS

/-! Unique ergodicity of the irrational rotation of the phase circle (Theorem 1.1,
proof, Step 2). -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology
open scoped BigOperators
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local instance uniquePhasePeriodPos : Fact (0 < PhasePeriod) := phasePeriod_pos
private theorem harper_phaseNat (α : ℝ) (j : ℕ) :
    longitudinalRotation α (j : ℤ) = j • longitudinalRotation α 1 := by
  unfold longitudinalRotation
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  simp [nsmul_eq_mul]
  ring

/-- The irrational eastward phase rotation has normalised Haar measure as its unique
invariant Borel probability: integrate the orbit means against an invariant probability
and use dominated convergence. -/
theorem eastwardCircle_invariant_probability_unique (α : ℝ) (hα : Irrational α)
    (ν : Measure PhaseCircle) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (fun φ => φ+longitudinalRotation α 1) ν ν) :
    ν = μ₀ := by
  let ω := longitudinalRotation α 1
  have hEqui (φ : PhaseCircle) (g : C(PhaseCircle,ℝ)) :
      Tendsto (fun N : ℕ => (∑ i : Fin N, g (φ+i.val • ω))/(N : ℝ)) atTop
        (𝓝 (∫ φ, g φ ∂μ₀)) := by
    simpa only [ω, ← harper_phaseNat] using tendsto_harperCircle_real_orbitMean α hα φ g
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(PhaseCircle,ℝ) := ⟨f,f.continuous⟩
  let u (N : ℕ) (φ : PhaseCircle) := (∑ i : Fin N, g (φ+(i.val : ℕ) • ω))/(N : ℝ)
  have hc (N : ℕ) : Continuous (u N) := by
    unfold u
    exact (continuous_finsetSum _ fun i _ =>
      g.continuous.comp (continuous_id.add continuous_const)).div_const _
  have hbd (N : ℕ) (φ : PhaseCircle) : ‖u N φ‖ ≤ ‖g‖ := by
    by_cases hN : N = 0
    · subst N
      simp [u]
    · have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      change ‖(∑ i : Fin N, g (φ+(i.val : ℕ) • ω))/(N : ℝ)‖ ≤ ‖g‖
      rw [norm_div,Real.norm_natCast]
      apply (div_le_iff₀ hn).2
      calc
        ‖∑ i : Fin N, g (φ+(i.val : ℕ) • ω)‖ ≤
          ∑ i : Fin N, ‖g (φ+(i.val : ℕ) • ω)‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin N, ‖g‖ := Finset.sum_le_sum fun i _ => g.norm_coe_le_norm _
        _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hlim : Tendsto (fun N => ∫ φ, u N φ ∂ν) atTop (𝓝 (∫ φ, g φ ∂μ₀)) := by
    have h := tendsto_integral_of_dominated_convergence (μ := ν) (F := u)
      (f := fun _ => ∫ φ, g φ ∂μ₀) (fun _ => ‖g‖)
      (fun N => (hc N).aestronglyMeasurable) (integrable_const _)
      (fun N => Filter.Eventually.of_forall (hbd N))
      (Filter.Eventually.of_forall fun φ => hEqui φ g)
    simpa using h
  have hstep (j : ℕ) : (∫ φ, g (φ+j • ω) ∂ν) = ∫ φ, g φ ∂ν := by
    have hj : MeasurePreserving (fun φ : PhaseCircle => φ+j • ω) ν ν := by
      simpa only [add_right_iterate] using hν.iterate j
    exact hj.integral_comp' (f := MeasurableEquiv.addRight (j • ω)) g
  have hInt : ∀ᶠ N : ℕ in atTop, (∫ φ, u N φ ∂ν) = ∫ φ, g φ ∂ν := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [u]
    rw [integral_div, integral_finsetSum]
    · simp only [hstep,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr hN.ne']
    · intro i _
      exact (g.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hInt.mono fun _ h => h.symm)) hlim

end ExtendedHarper
