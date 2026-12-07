import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import ExtendedHarper.Covariance

/-! Bounded `L²` approximation of Borel functions by continuous functions on the
spectrum, for the bounded Borel calculus in (2.1). -/

noncomputable section

namespace ExtendedHarper

open Set Filter Topology MeasureTheory
open scoped CompactlySupported ContinuousFunctionalCalculus

local instance borelApproxRealNormedAlgebra : NormedAlgebra ℝ PlaneOperator :=
  NormedAlgebra.restrictScalars ℝ ℂ PlaneOperator

private def boundedClip (M x : ℝ) := max (-M) (min M x)

private theorem abs_boundedClip_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |boundedClip M x| ≤ M := by
  unfold boundedClip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_sub_boundedClip_le {M x : ℝ} (hx : |x| ≤ M) (y : ℝ) :
    |x-boundedClip M y| ≤ |x-y| := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  unfold boundedClip
  by_cases h₁ : y ≤ -M
  · have h₂ : y ≤ M := by linarith
    rw [min_eq_right h₂, max_eq_left h₁, abs_of_nonneg (sub_nonneg.mpr hx₁),
      abs_of_nonneg (sub_nonneg.mpr (h₁.trans hx₁))]
    linarith
  · by_cases h₂ : y ≤ M
    · rw [min_eq_right h₂, max_eq_right (le_of_not_ge h₁)]
    · rw [min_eq_left (le_of_not_ge h₂), max_eq_right (by linarith : -M ≤ M),
        abs_of_nonpos (sub_nonpos.mpr hx₂), abs_of_nonpos (sub_nonpos.mpr (hx₂.trans (le_of_not_ge h₂)))]
      linarith

/-- Bounded L²-approximation of Borel functions by continuous functions,
retaining a common norm bound (by clipping). -/
theorem borel_continuous_approx {X : Type*} [TopologicalSpace X] [CompactSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (f : X → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C(X, ℝ), (∀ x, |g x| ≤ M) ∧ (∫ x, (f x-g x)^2 ∂μ) ≤ ε := by
  have hm : MemLp f (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x => by simpa using hfb x)
  obtain ⟨g,hg,_⟩ := hm.exists_boundedContinuous_integral_rpow_sub_le (by norm_num) hε
  let G : C(X,ℝ) := ⟨fun x => boundedClip M (g x),
    continuous_const.max (continuous_const.min g.continuous)⟩
  have hG (x : X) : |G x| ≤ M := abs_boundedClip_le hM _
  have hGm : Measurable G := G.continuous.measurable
  have hgi (q : X → ℝ) (hq : Measurable q) (K : ℝ) (hKb : ∀ x, ‖q x‖ ≤ K) :
      Integrable (fun x => (f x-q x)^2) μ := by
    apply Integrable.of_bound ((hf.sub hq).pow_const 2).aestronglyMeasurable ((M+K)^2)
    apply ae_of_all
    intro x
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (by simpa using hfb x) (hKb x))) _
  refine ⟨G,hG,?_⟩
  have hh : (∫ x, (f x-g x)^2 ∂μ) ≤ ε := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hg
  apply le_trans _ hh
  apply integral_mono (hgi G hGm M (fun x => by simpa using hG x))
    (hgi g g.continuous.measurable ‖g‖ g.norm_coe_le_norm)
  intro x
  change (f x-boundedClip M (g x))^2 ≤ (f x-g x)^2
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_boundedClip_le (hfb x) (g x)) 2
  simpa only [sq_abs] using h

/-- The CFC's strong seminorm at the origin is precisely the L² seminorm
of the site spectral probability. -/
theorem borel_cfc_origin_sq (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (g : C(spectrum ℝ H, ℝ)) :
    ‖cfcHom hH g origin‖^2 = ∫ x, (g x)^2 ∂siteMeasure H hH := by
  let A : PlaneOperator := cfcHom hH g
  let G : C_c(spectrum ℝ H, ℝ) := ⟨g*g, HasCompactSupport.of_compactSpace _⟩
  have hstar : star A = A := by
    change star (cfcHom hH g) = cfcHom hH g
    rw [← map_star]
    congr 1
  have hA : IsSelfAdjoint A := hstar
  have hi : inner ℂ origin (A (A origin)) = inner ℂ (A origin) (A origin) := by
    have hadj := ContinuousLinearMap.isSelfAdjoint_iff'.mp hA
    calc
      _ = inner ℂ origin (ContinuousLinearMap.adjoint A (A origin)) := by rw [hadj]
      _ = _ := ContinuousLinearMap.adjoint_inner_right A origin (A origin)
  have hG : ∫ x, (g x)^2 ∂siteMeasure H hH = siteMeanReal (A*A) := by
    calc
      _ = ∫ x, G x ∂siteMeasure H hH := by simp [G,pow_two]
      _ = siteMeanReal (cfcHom hH G.toContinuousMap) := integral_siteMeasure H hH G
      _ = _ := by
        change siteMeanReal (cfcHom hH (g*g)) = _
        rw [map_mul]
  rw [hG]
  change _ = (inner ℂ origin (A (A origin))).re
  rw [hi, inner_self_eq_norm_sq_to_K]
  change ‖A origin‖^2 = (((‖A origin‖ : ℝ) : ℂ)^2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

end ExtendedHarper

