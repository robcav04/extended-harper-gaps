import ExtendedHarper.RationalPotentialUpper
import ExtendedHarper.RationalJensen
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Normalize the two circle means. The q-fold transverse phase map
preserves normalized Haar, so both Jensen steps are on ordinary
unit circles. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Real
open scoped ENNReal
set_option maxHeartbeats 950000

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem rational_nsmul_measurePreserving (q : ℕ) (hq : 0 < q) :
    MeasurePreserving (fun φ : AddCircle PhasePeriod => q • φ) μ₀ μ₀ := by
  let f : AddCircle PhasePeriod →+ AddCircle PhasePeriod := nsmulAddMonoidHom q
  have hc' (n : ℕ) : Continuous (fun u : AddCircle PhasePeriod => n • u) := by
    induction n with
    | zero => simp only [zero_nsmul]; exact continuous_const
    | succ n ih =>
      simp only [succ_nsmul]
      change Continuous ((fun u : AddCircle PhasePeriod => n • u) + id)
      exact ih.add continuous_id
  have hc : Continuous f := hc' q
  have hs : Function.Surjective f := by
    intro φ
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
    refine ⟨((x/(q : ℝ) : ℝ) : AddCircle PhasePeriod),?_⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    change q • ((x/(q : ℝ) : ℝ) : AddCircle PhasePeriod) = (x : AddCircle PhasePeriod)
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hq']
  exact AddMonoidHom.measurePreserving hc hs rfl

theorem fourier_nat_eq_one_nsmul (q : ℕ) (φ : AddCircle PhasePeriod) :
    fourier (q : ℤ) φ = fourier 1 (q • φ) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [← QuotientAddGroup.mk_nsmul,phase_fourier_real,phase_fourier_real]
  simp [nsmul_eq_mul]

theorem fourier_one_integral_circleAverage (f : ℂ → ℝ) :
    (∫ φ : AddCircle PhasePeriod, f (fourier 1 φ) ∂μ₀) = circleAverage f 0 1 := by
  rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage PhasePeriod 0,
    circleAverage_def]
  simp only [zero_add,PhasePeriod]
  apply congrArg (fun r : ℝ => (2*Real.pi)⁻¹ • r)
  apply intervalIntegral.integral_congr
  intro r _
  change f (fourier 1 (r : AddCircle PhasePeriod)) = f (circleMap 0 1 r)
  rw [phase_fourier_real]
  simp [circleMap,Reflection.phase,mul_comm]

theorem fourier_nat_integral_circleAverage (q : ℕ) (hq : 0 < q) (f : ℂ → ℝ)
    (hf : Measurable f) :
    (∫ φ : AddCircle PhasePeriod, f (fourier (q : ℤ) φ) ∂μ₀) = circleAverage f 0 1 := by
  simp_rw [fourier_nat_eq_one_nsmul]
  have hm := rational_nsmul_measurePreserving q hq
  let g (φ : AddCircle PhasePeriod) := f (fourier 1 φ)
  have hm' : Measurable g := hf.comp (fourier 1).continuous.measurable
  have he := integral_map (μ := μ₀) hm.measurable.aemeasurable hm'.aestronglyMeasurable
  rw [hm.map_eq] at he
  exact he.symm.trans (fourier_one_integral_circleAverage f)

theorem windingLaurent_log_measurable (a b c : ℂ) :
    Measurable fun z => Real.log ‖windingLaurent a b c z‖ := by
  unfold windingLaurent
  fun_prop

theorem windingLaurent_log_one_integrable (a b c : ℂ) :
    Integrable (fun φ : AddCircle PhasePeriod => Real.log ‖windingLaurent a b c (fourier 1 φ)‖) μ₀ := by
  let F (φ : AddCircle PhasePeriod) := Real.log ‖windingLaurent a b c (fourier 1 φ)‖
  have hm : Measurable F :=
    (windingLaurent_log_measurable a b c).comp (fourier 1).continuous.measurable
  have h := (AddCircle.measurePreserving_mk PhasePeriod 0)
  have hInt : Integrable F (volume : Measure (AddCircle PhasePeriod)) := by
    rw [← h.map_eq]
    apply (integrable_map_measure hm.aestronglyMeasurable h.measurable.aemeasurable).2
    have hp := (windingQuadratic a b c).intervalIntegrable_mahlerMeasure
    have hp' := hp.1
    have he (r : ℝ) : (circleMap 0 1 r) = fourier 1 (r : AddCircle PhasePeriod) := by
      rw [phase_fourier_real]
      simp [circleMap,Reflection.phase,mul_comm]
    have hnorm (r : ℝ) :
        ‖(windingQuadratic a b c).eval (circleMap 0 1 r)‖ =
          ‖windingLaurent a b c (fourier 1 (r : AddCircle PhasePeriod))‖ := by
      rw [he,windingQuadratic_norm]
      exact Circle.norm_coe _
    change IntegrableOn (fun r : ℝ => F (r : AddCircle PhasePeriod)) (Ioc 0 (0+PhasePeriod)) volume
    simpa only [F,hnorm,zero_add,PhasePeriod] using hp'
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hInt
  exact (integrable_smul_measure (by positivity : ENNReal.ofReal PhasePeriod ≠ 0)
    ENNReal.ofReal_ne_top).1 hInt

theorem windingLaurent_log_nat_integrable (q : ℕ) (hq : 0 < q) (a b c : ℂ) :
    Integrable (fun φ : AddCircle PhasePeriod => Real.log ‖windingLaurent a b c (fourier (q : ℤ) φ)‖) μ₀ := by
  let g : AddCircle PhasePeriod → ℝ := fun φ => Real.log ‖windingLaurent a b c (fourier 1 φ)‖
  let f : AddCircle PhasePeriod → AddCircle PhasePeriod := fun φ => q • φ
  have hm : MeasurePreserving f μ₀ μ₀ := rational_nsmul_measurePreserving q hq
  have hg : Integrable g μ₀ := windingLaurent_log_one_integrable a b c
  have h : Integrable (g ∘ f) μ₀ := hm.integrable_comp_of_integrable hg
  convert h using 1
  funext φ
  rw [fourier_nat_eq_one_nsmul]
  rfl

private theorem phaseHaar_nullSingleton : NullSingletonClass μ₀ := by
  constructor
  intro y
  have hp := AddCircle.measurePreserving_mk PhasePeriod 0
  have hv : (volume : Measure (AddCircle PhasePeriod)) {y} = 0 := by
    rw [← hp.map_eq,Measure.map_apply hp.measurable (measurableSet_singleton y),
      Measure.restrict_apply (hp.measurable (measurableSet_singleton y))]
    apply measure_mono_null (t := {(AddCircle.equivIoc PhasePeriod 0 y).val}) _ (measure_singleton _)
    rintro x ⟨hx,hi⟩
    have hh : (x : AddCircle PhasePeriod) = y := hx
    exact Set.mem_singleton_iff.mpr (congrArg Subtype.val
      ((AddCircle.equivIoc_coe_eq hi).symm.trans
        (congrArg (AddCircle.equivIoc PhasePeriod 0) hh)))
  rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply,smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by positivity)

theorem windingLaurent_one_ae_ne_zero (a b c : ℂ) (ha : a ≠ 0) :
    ∀ᵐ φ : AddCircle PhasePeriod ∂μ₀, windingLaurent a b c (fourier 1 φ) ≠ 0 := by
  have hP : windingQuadratic a b c ≠ 0 := by
    intro h
    apply ha
    simpa only [windingQuadratic_coeff_zero,Polynomial.coeff_zero] using
      congrArg (fun P : Polynomial ℂ => P.coeff 0) h
  have hf : Function.Injective (fun φ : AddCircle PhasePeriod => fourier 1 φ) := by
    intro x y hxy
    simp only [fourier_one] at hxy
    exact AddCircle.injective_toCircle phasePeriod_pos.out.ne' (Subtype.ext hxy)
  have hfinite : {φ : AddCircle PhasePeriod | windingLaurent a b c (fourier 1 φ) = 0}.Finite := by
    refine ((Polynomial.finite_setOfPred_isRoot hP).preimage hf.injOn).subset ?_
    intro φ hφ
    change (windingQuadratic a b c).eval (fourier 1 φ) = 0
    apply norm_eq_zero.mp
    have hn : ‖fourier 1 φ‖ = 1 := Circle.norm_coe _
    change windingLaurent a b c (fourier 1 φ) = 0 at hφ
    rw [windingQuadratic_norm a b c (fourier 1 φ) hn,hφ,norm_zero]
  let := phaseHaar_nullSingleton
  rw [ae_iff]
  simpa only [not_ne_iff] using hfinite.measure_zero μ₀

theorem windingLaurent_nat_ae_ne_zero (q : ℕ) (hq : 0 < q) (a b c : ℂ) (ha : a ≠ 0) :
    ∀ᵐ φ : AddCircle PhasePeriod ∂μ₀, windingLaurent a b c (fourier (q : ℤ) φ) ≠ 0 := by
  let f : AddCircle PhasePeriod → AddCircle PhasePeriod := fun φ => q • φ
  have hm : MeasurePreserving f μ₀ μ₀ := rational_nsmul_measurePreserving q hq
  have hn : ∀ᵐ φ : AddCircle PhasePeriod ∂μ₀, windingLaurent a b c (fourier 1 (f φ)) ≠ 0 :=
    hm.quasiMeasurePreserving.ae (p := fun φ : AddCircle PhasePeriod =>
      windingLaurent a b c (fourier 1 φ) ≠ 0) (windingLaurent_one_ae_ne_zero a b c ha)
  filter_upwards [hn] with φ hφ
  rw [fourier_nat_eq_one_nsmul]
  exact hφ

#print axioms fourier_nat_integral_circleAverage
#print axioms windingLaurent_nat_ae_ne_zero

end ExtendedHarper
