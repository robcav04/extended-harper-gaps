import ExtendedHarper.BorelLimit

/-! Strong limits of the continuous calculus for real bounded Borel functions on the
spectrum. -/

noncomputable section

namespace ExtendedHarper
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ContinuousFunctionalCalculus ComplexConjugate

private theorem integrals_converge_of_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} {g : ℕ → X → ℝ}
    (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    (M : ℝ) (hfb : ∀ x, |f x| ≤ M) (hgb : ∀ n x, |g n x| ≤ M)
    (hsq : ∀ n, (∫ x, (f x-g n x)^2 ∂μ) ≤ (1/2 : ℝ)^n) :
    Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hfI := Integrable.of_bound (μ := μ) hf.aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa using hfb x)
  have hgI (n : ℕ) := Integrable.of_bound (μ := μ) (hg n).aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa using hgb n x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually_lt_const (show 0 < ε^2 by positivity)] with n hn
  rw [dist_comm, dist_eq_norm, ← integral_sub hfI (hgI n)]
  have hq := (hfI.sub (hgI n)).norm
  have hs : Integrable (fun x => (f x-g n x)^2) μ :=
    borel_squareDiff_integrable μ hf (hg n) M M hfb (hgb n)
  calc
    _ ≤ ∫ x, ‖f x-g n x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (ε/2 + (f x-g n x)^2/(2*ε)) ∂μ := by
      apply integral_mono hq ((integrable_const _).add (hs.div_const _))
      intro x
      change ‖f x-g n x‖ ≤ ε/2+(f x-g n x)^2/(2*ε)
      rw [Real.norm_eq_abs, ← sq_abs (f x-g n x)]
      have hx := sq_nonneg (|f x-g n x|-ε)
      apply (sub_nonpos.mp ?_)
      have he : |f x-g n x| - (ε / 2 + |f x-g n x| ^ 2 / (2*ε)) =
          -((|f x-g n x|-ε)^2)/(2*ε) := by field_simp; ring
      rw [he]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (by positivity)
    _ < ε := by
      rw [integral_add (integrable_const _) (hs.div_const _), integral_const, integral_div]
      simp only [probReal_univ, one_smul]
      have hh := (hsq n).trans_lt hn
      have hd : (∫ x, (f x-g n x)^2 ∂μ)/(2*ε) < ε/2 := by
        apply (div_lt_iff₀ (by positivity : 0 < 2*ε)).2
        nlinarith
      linarith

/-- For a real bounded Borel function on the spectrum, a uniformly
bounded strong CFC approximation realizes a bounded operator and its
diagonal entries are the scalar Borel integrals. -/
theorem borel_real_operator (α : ℝ) (t : Hoppings)
    (f : spectrum ℝ (hamiltonian α t) → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M) :
    ∃ (g : ℕ → C(spectrum ℝ (hamiltonian α t), ℝ)) (B : PlaneOperator),
      (∀ n x, |g n x| ≤ M) ∧
      (∀ n, (∫ x, (f x-g n x)^2 ∂siteMeasure (hamiltonian α t)
        (hamiltonian_selfAdjoint α t)) ≤ (1/2 : ℝ)^n) ∧
      ‖B‖ ≤ M ∧
      (∀ v : Plane, Tendsto (fun n => cfcHom (hamiltonian_selfAdjoint α t) (g n) v)
        atTop (𝓝 (B v))) ∧
      (∀ p : Site, Commute B (magneticHop (-α) (-p))) ∧
      ∀ p : Site, inner ℂ (siteVector p) (B (siteVector p)) =
        ((∫ x, f x ∂siteMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) : ℝ) : ℂ) := by
  let H := hamiltonian α t
  let hH : IsSelfAdjoint H := hamiltonian_selfAdjoint α t
  let μ := siteMeasure H hH
  obtain ⟨g,B,hgb,hsq,hB,hstrong,hcomm⟩ := borel_exists_approximation α t f hf M hM hfb
  refine ⟨g,B,hgb,hsq,hB,hstrong,hcomm,fun p => ?_⟩
  rw [diagonal_eq_origin_of_opposite_commute α B p (hcomm p)]
  have hConv : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    integrals_converge_of_square μ hf (fun n => (g n).continuous.measurable)
      M hfb hgb hsq
  have hLin (n : ℕ) : inner ℂ origin (cfcHom hH (g n) origin) =
      ((∫ x, g n x ∂μ : ℝ) : ℂ) := by
    let G : C_c(spectrum ℝ H,ℝ) := ⟨g n,HasCompactSupport.of_compactSpace _⟩
    have hRe : (inner ℂ origin (cfcHom hH (g n) origin)).re = ∫ x, g n x ∂μ :=
      (integral_siteMeasure H hH G).symm
    let A : PlaneOperator := cfcHom hH (g n)
    have hA : IsSelfAdjoint A := by
      change star (cfcHom hH (g n)) = cfcHom hH (g n)
      rw [← map_star]
      congr 1
    have hadj := ContinuousLinearMap.adjoint_inner_right A origin origin
    rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hA] at hadj
    have hI := congrArg Complex.im ((inner_conj_symm (A origin) origin).trans hadj.symm)
    simp only [Complex.conj_im] at hI
    apply Complex.ext
    · exact hRe
    · change (inner ℂ origin (A origin)).im = 0
      linarith
  have hF : Continuous (fun v : Plane => inner ℂ origin v) := continuous_const.inner continuous_id
  have hEnd := (hF.tendsto (B origin)).comp (hstrong origin)
  have hEnd' := (Complex.continuous_ofReal.tendsto (∫ x, f x ∂μ)).comp hConv
  exact tendsto_nhds_unique hEnd (by simpa only [Function.comp_def,hLin] using hEnd')

end ExtendedHarper

