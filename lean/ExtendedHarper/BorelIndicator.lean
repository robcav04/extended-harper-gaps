import ExtendedHarper.BorelCalculus
import ExtendedHarper.BorelUnique
import ExtendedHarper.CovariantProjection

/-! The bounded Borel calculus of an indicator function is an orthogonal spectral
projection. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology MeasureTheory
open scoped ContinuousFunctionalCalculus

/-- The bounded Borel indicator on the spectrum is represented by an
orthogonal projection: its idempotence follows by applying
strong uniqueness to the squared continuous approximants. -/
theorem borel_indicator_projection (α : ℝ) (t : Hoppings)
    (U : Set (spectrum ℝ (hamiltonian α t))) (hU : MeasurableSet U) :
    ∃ (g : ℕ → C(spectrum ℝ (hamiltonian α t),ℝ)) (P : PlaneOperator),
      (∀ n x, |g n x| ≤ 1) ∧
      (∀ n, (∫ x, (U.indicator (fun _ => (1:ℝ)) x-g n x)^2 ∂siteMeasure
        (hamiltonian α t) (hamiltonian_selfAdjoint α t)) ≤ (1/2:ℝ)^n) ∧
      (∀ v : Plane, Tendsto (fun n => cfcHom (hamiltonian_selfAdjoint α t) (g n) v)
        atTop (𝓝 (P v))) ∧
      IsSelfAdjoint P ∧ P*P = P ∧
      (∀ p : Site, Commute P (magneticHop (-α) (-p))) ∧
      ∀ p : Site, inner ℂ (siteVector p) (P (siteVector p)) =
        (((siteMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)).real U : ℝ) : ℂ) := by
  classical
  let H := hamiltonian α t
  let hH := hamiltonian_selfAdjoint α t
  let μ := siteMeasure H hH
  let f : spectrum ℝ H → ℝ := U.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hU
  have hfb (x : spectrum ℝ H) : |f x| ≤ 1 := by
    by_cases hx : x ∈ U <;> simp [f,hx]
  have hfsq (x : spectrum ℝ H) : (f x)^2 = f x := by
    by_cases hx : x ∈ U <;> simp [f,hx]
  obtain ⟨g,P,hg,hsq,hn,hstrong,hcov,hdiag⟩ :=
    borel_real_operator α t f hf 1 zero_le_one hfb
  let A (n : ℕ) : PlaneOperator := cfcHom hH (g n)
  have hA (n : ℕ) : ‖A n‖ ≤ 1 := by
    change ‖cfcHom hH (g n)‖ ≤ 1
    calc
      _ = ‖g n‖ := norm_cfcHom H (g n) hH
      _ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 (fun x => by simpa using hg n x)
  have hAS (n : ℕ) : IsSelfAdjoint (A n) := by
    change star (cfcHom hH (g n)) = cfcHom hH (g n)
    rw [← map_star]
    congr 1
  have hPS : IsSelfAdjoint P := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    have hx : Continuous (fun z : Plane => inner ℂ z y) := continuous_id.inner continuous_const
    have hy : Continuous (fun z : Plane => inner ℂ x z) := continuous_const.inner continuous_id
    have h₁ := (hx.tendsto (P x)).comp (hstrong x)
    have h₂ := (hy.tendsto (P y)).comp (hstrong y)
    have he (n : ℕ) : inner ℂ (A n x) y = inner ℂ x (A n y) := (hAS n).isSymmetric x y
    have h₁' : Tendsto (fun n => inner ℂ (A n x) y) atTop (𝓝 (inner ℂ (P x) y)) := h₁
    have hEq : (fun n => inner ℂ (A n x) y) = (fun n => inner ℂ x (A n y)) := funext he
    rw [hEq] at h₁'
    exact tendsto_nhds_unique h₁' h₂
  have hProd (v : Plane) : Tendsto (fun n => A n (A n v)) atTop (𝓝 (P (P v))) := by
    have hV : Tendsto (fun n => A n v) atTop (𝓝 (P v)) := hstrong v
    have hD : Tendsto (fun n => A n (A n v-P v)) atTop (𝓝 (0 : Plane)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.1 hV) ε hε] with n hn
      rw [dist_eq_norm, sub_zero]
      rw [dist_eq_norm] at hn
      have hh := (A n).le_of_opNorm_le (hA n) (A n v-P v)
      exact (hh.trans_eq (one_mul _)).trans_lt hn
    have hP' : Tendsto (fun n => A n (P v)) atTop (𝓝 (P (P v))) := hstrong (P v)
    have hh := hD.add hP'
    simpa only [map_sub, sub_add_cancel, zero_add] using hh
  let k (n : ℕ) : C(spectrum ℝ H,ℝ) := g n*g n
  have hk (n : ℕ) (x : spectrum ℝ H) : |k n x| ≤ 1 := by
    change |g n x*g n x| ≤ 1
    rw [abs_mul, ← one_mul (1:ℝ)]
    exact mul_le_mul (hg n x) (hg n x) (abs_nonneg _) zero_le_one
  have hkSq (n : ℕ) : (∫ x, (f x-k n x)^2 ∂μ) ≤ 4*(1/2 : ℝ)^n := by
    have ha := borel_squareDiff_integrable μ hf (g n).continuous.measurable 1 1 hfb (hg n)
    have hb := borel_squareDiff_integrable μ hf (k n).continuous.measurable 1 1 hfb (hk n)
    calc
      _ ≤ ∫ x, 4*(f x-g n x)^2 ∂μ := by
        apply integral_mono hb (ha.const_mul 4)
        intro x
        change (f x-g n x*g n x)^2 ≤ 4*(f x-g n x)^2
        have h1 : f x-g n x*g n x = (f x-g n x)*(f x+g n x) := by
          nlinarith [hfsq x]
        have h2 : |f x+g n x| ≤ 2 := (abs_add_le _ _).trans (by linarith [hfb x,hg n x])
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs] at h3
        rw [h1,mul_pow,mul_comm 4]
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hsq n) (by norm_num)
  have hr : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr' : Tendsto (fun n : ℕ => 4*(1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa using hr.const_mul 4
  have hgLim : Tendsto (fun n => ∫ x, (f x-g n x)^2 ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun n => integral_nonneg fun x => sq_nonneg _) hsq
  have hkLim : Tendsto (fun n => ∫ x, (f x-k n x)^2 ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr'
      (fun n => integral_nonneg fun x => sq_nonneg _) hkSq
  have hkStrong (v : Plane) : Tendsto (fun n => cfcHom hH (k n) v) atTop (𝓝 ((P*P) v)) := by
    have hact (n : ℕ) : cfcHom hH (k n) v = A n (A n v) := by
      change cfcHom hH (g n*g n) v = _
      rw [map_mul]
      rfl
    change Tendsto (fun n => cfcHom hH (k n) v) atTop (𝓝 (P (P v)))
    simpa only [hact] using hProd v
  have hPidem : P*P = P := borel_real_unique α t f hf k g (P*P) P 1 1 1
    hfb hk hg hkLim hgLim hkStrong hstrong
  refine ⟨g,P,hg,hsq,hstrong,hPS,hPidem,hcov,fun p => ?_⟩
  rw [hdiag p]
  change ((∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂μ : ℝ) : ℂ) = ((μ.real U : ℝ) : ℂ)
  rw [integral_indicator hU, integral_const]
  simp

/-- The bounded Borel calculus of the indicator of an energy set is its
orthogonal spectral projection, not just a matching diagonal. -/
theorem borelCFC_indicator (α : ℝ) (t : Hoppings)
    (S : Set ℝ) (hS : MeasurableSet S) :
    let Φ := S.indicator (fun _ => (1 : ℂ))
    let hPhi : Measurable Φ := measurable_const.indicator hS
    let hb : ∀ x, ‖Φ x‖ ≤ 1 := fun x => by
      by_cases hx : x ∈ S <;> simp [Φ,hx]
    let P := borelCFC α t Φ hPhi 1 zero_le_one hb
    IsSelfAdjoint P ∧ P*P = P ∧
      (∀ p : Site, Commute P (magneticHop (-α) (-p))) ∧
      ∀ p : Site, inner ℂ (siteVector p) (P (siteVector p)) =
        ((siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)).real S : ℂ) := by
  intro Φ hPhi hb P
  let H := hamiltonian α t
  let hH : IsSelfAdjoint H := hamiltonian_selfAdjoint α t
  let U : Set (spectrum ℝ H) := Subtype.val ⁻¹' S
  have hU : MeasurableSet U := measurable_subtype_coe hS
  obtain ⟨g,B,hg,hga,hgs,hBS,hBidem,hcov,hdiag⟩ :=
    borel_indicator_projection α t U hU
  have hr (x : spectrum ℝ H) : (Φ x).re = U.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : (x : ℝ) ∈ S <;> simp [Φ,U,hx]
  have hi (x : spectrum ℝ H) : (Φ x).im = 0 := by
    by_cases hx : (x : ℝ) ∈ S <;> simp [Φ,hx]
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hga' : Tendsto (fun n => ∫ x, ((Φ x).re-g n x)^2 ∂siteMeasure H hH) atTop (𝓝 0) := by
    simp_rw [hr]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => integral_nonneg fun _ => sq_nonneg _) hga
  have hfa : Measurable (fun x : spectrum ℝ H => (Φ x).re) :=
    Complex.continuous_re.measurable.comp (hPhi.comp measurable_subtype_coe)
  have hfb (x : spectrum ℝ H) : |(Φ x).re| ≤ 1 :=
    (Complex.abs_re_le_norm (Φ x)).trans (hb x)
  have hia : Measurable (fun x : spectrum ℝ H => (Φ x).im) :=
    Complex.continuous_im.measurable.comp (hPhi.comp measurable_subtype_coe)
  have hib (x : spectrum ℝ H) : |(Φ x).im| ≤ 1 :=
    (Complex.abs_im_le_norm (Φ x)).trans (hb x)
  have hreal := borelRealCFC_eq_of_strong α t _ hfa 1 zero_le_one hfb
    g B 1 hg hga' hgs
  have himag := borelRealCFC_eq_of_strong α t _ hia 1 zero_le_one hib
    (fun _ => 0) 0 0
    (by intro n x; simp)
    (by simp [hi])
    (by intro v; simp)
  have heq : P = B := by
    change borelRealCFC α t _ hfa 1 zero_le_one hfb +
      Complex.I • borelRealCFC α t _ hia 1 zero_le_one hib = B
    rw [hreal, himag]
    ext v
    simp
  rw [heq]
  refine ⟨hBS,hBidem,hcov,fun p => ?_⟩
  rw [hdiag p]
  congr 1
  change _ = (Measure.map (Subtype.val : spectrum ℝ H → ℝ) (siteMeasure H hH)).real S
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    Measure.map_apply measurable_subtype_coe hS]

end ExtendedHarper

