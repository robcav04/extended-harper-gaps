import ExtendedHarper.RationalThouless
import ExtendedHarper.PeriodRadiusContinuity
import ExtendedHarper.RationalPotentialUpper

/-! Lower the rational identity to real energy using the compact period
matrix family, with the logarithmic bond product as the lower dominator. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology Real
open scoped Matrix Matrix.Norms.L2Operator ENNReal

set_option maxHeartbeats 1500000

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem continuous_undividedCircleTransfer_energy_phase (C D x y s α : ℝ) :
    Continuous (fun v : ℂ × AddCircle PhasePeriod => undividedCircleTransfer C D x y s α v.1 v.2) := by
  have hsite : Continuous (fun φ : AddCircle PhasePeriod =>
      (eastwardSiteEnergy α (restoringHops C D x y s) φ 0 : ℂ)) := by
    unfold eastwardSiteEnergy eastwardWeight
    fun_prop
  have hbond := restoringCircleBond_continuous C D x s α
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · exact continuous_fst.sub (hsite.comp continuous_snd)
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp ((hbond.comp continuous_snd).norm.pow 2)
  · exact continuous_const

theorem continuous_physicalPeriod (C D x y s α : ℝ) (q : ℕ) :
    Continuous (fun v : ℂ × AddCircle PhasePeriod => jacobiCocycleProduct
      (undividedCircleTransfer C D x y s α v.1) (longitudinalRotation α 1) q v.2) := by
  induction q with
  | zero => exact continuous_const
  | succ q ih =>
    simp only [jacobiCocycleProduct]
    exact ((continuous_undividedCircleTransfer_energy_phase C D x y s α).comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))).mul ih

def physicalPeriodScale (C D x y s α : ℝ) (q : ℕ) (φ : AddCircle PhasePeriod) : ℝ :=
  ∏ j ∈ Finset.range q, restoringOrbitModulus C D x y s α φ (j : ℤ)

theorem continuous_physicalPeriodScale (C D x y s α : ℝ) (q : ℕ) :
    Continuous (physicalPeriodScale C D x y s α q) := by
  unfold physicalPeriodScale
  apply continuous_finsetProd
  intro j _
  simp_rw [restoringOrbitModulus, ← restoringOrbitBond_rotate]
  exact ((restoringCircleBond_continuous C D x s α).comp (continuous_id.add continuous_const)).norm

theorem physicalPeriodScale_pos_ae {C : ℝ} (hC : 0 < C) (D x y s α : ℝ) (q : ℕ) :
    ∀ᵐ φ ∂μ₀, 0 < physicalPeriodScale C D x y s α q φ := by
  filter_upwards [restoringOrbit_noncut_ae hC D x y s α] with φ hφ
  exact Finset.prod_pos fun j _ => hφ (j : ℤ)

theorem physicalPeriodScale_log_integrable {C : ℝ} (hC : 0 < C) (D x y s α : ℝ) (q : ℕ) :
    Integrable (fun φ => Real.log (physicalPeriodScale C D x y s α q φ)) μ₀ := by
  let f (j : ℕ) (φ : AddCircle PhasePeriod) :=
    Real.log (restoringOrbitModulus C D x y s α φ (j : ℤ))
  have hi (j : ℕ) : Integrable (f j) μ₀ := by
    unfold f restoringOrbitModulus
    simp_rw [← restoringOrbitBond_rotate]
    let g := fun φ : AddCircle PhasePeriod => Real.log ‖restoringCircleBond C D x s α φ‖
    let τ := fun φ : AddCircle PhasePeriod => φ + longitudinalRotation α (j : ℤ)
    change Integrable (g ∘ τ) μ₀
    have hg : Integrable g μ₀ := restoringCircleBond_log_integrable C D x s α
    have hτ : MeasurePreserving τ μ₀ μ₀ := measurePreserving_add_right μ₀ _
    exact hτ.integrable_comp_of_integrable hg
  apply (integrable_finsetSum (Finset.range q) (fun j _ => hi j)).congr
  filter_upwards [restoringOrbit_noncut_ae hC D x y s α] with φ hφ
  rw [physicalPeriodScale,Real.log_prod (f := fun j : ℕ => restoringOrbitModulus C D x y s α φ (j : ℤ))
    (fun j _ => (hφ _).ne')]

theorem periodRadiusFromTrace_ge_scale {a : ℝ} (ha : 0 ≤ a) (t : ℂ) :
    a ≤ periodRadiusFromTrace a t := by
  have h := norm_sub_le (t+2*(a : ℂ)) (t-2*(a : ℂ))
  rw [show t+2*(a : ℂ)-(t-2*(a : ℂ)) = (4 : ℂ)*(a : ℂ) by ring,
    norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at h
  unfold periodRadiusFromTrace
  linarith [Real.sqrt_nonneg (((‖t+2*(a : ℂ)‖ + ‖t-2*(a : ℂ)‖)/4)^2-a^2)]

def physicalPeriodRadius (C D x y s α : ℝ) (q : ℕ) (v : ℂ × AddCircle PhasePeriod) : ℝ :=
  periodRadiusFromTrace (physicalPeriodScale C D x y s α q v.2)
    (jacobiCocycleProduct (undividedCircleTransfer C D x y s α v.1)
      (longitudinalRotation α 1) q v.2).trace

theorem continuous_physicalPeriodRadius (C D x y s α : ℝ) (q : ℕ) :
    Continuous (physicalPeriodRadius C D x y s α q) := by
  let g := fun v : ℂ × AddCircle PhasePeriod => jacobiCocycleProduct
    (undividedCircleTransfer C D x y s α v.1) (longitudinalRotation α 1) q v.2
  have hg : Continuous g := continuous_physicalPeriod C D x y s α q
  have h (i j : Fin 2) : Continuous (fun v => g v i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hg)
  have ht : Continuous (fun v => (g v).trace) := by
    simp_rw [Matrix.trace_fin_two]
    exact (h 0 0).add (h 1 1)
  exact continuous_periodRadiusFromTrace.comp
    (((continuous_physicalPeriodScale C D x y s α q).comp continuous_snd).prodMk ht)

theorem physicalPeriodRadius_eq_ae {C : ℝ} (hC : 0 < C) (D x y s α : ℝ) (q : ℕ) :
    ∀ᵐ φ ∂μ₀, ∀ z : ℂ,
      physicalPeriodRadius C D x y s α q (z,φ) =
      (spectralRadius ℂ (jacobiCocycleProduct
        (undividedCircleTransfer C D x y s α z) (longitudinalRotation α 1) q φ)).toReal := by
  filter_upwards [restoringOrbit_noncut_ae hC D x y s α,physicalPeriodScale_pos_ae hC D x y s α q] with φ hn hφ
  intro z
  apply periodRadiusFromTrace_eq _ hφ
  rw [physicalUndivided_period_product _ _ _ _ _ _ _ _ (fun j => (hn j).ne') q,
    Matrix.det_smul, Fintype.card_fin,
    weightedJacobiPeriod_det _ _ _ (fun j => (hn j).ne'),mul_one, Complex.ofReal_pow]
  rfl

theorem rational_undividedLyapunov_tendsto_energy (p : ℤ) (q : ℕ) (hq : 0 < q)
    {C : ℝ} (hC : 0 < C) (D x y s : ℝ) {u : ℕ → ℂ} {z : ℂ}
    (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun n => undividedLyapunov hC D x y s (rationalFlux p q) (u n)) atTop
      (𝓝 (undividedLyapunov hC D x y s (rationalFlux p q) z)) := by
  let a := physicalPeriodScale C D x y s (rationalFlux p q) q
  let f := physicalPeriodRadius C D x y s (rationalFlux p q) q
  have hf : Continuous f := continuous_physicalPeriodRadius C D x y s (rationalFlux p q) q
  have hL (w : ℂ) : undividedLyapunov hC D x y s (rationalFlux p q) w =
      (q : ℝ)⁻¹ * ∫ φ, Real.log (f (w,φ)) ∂μ₀ := by
    rw [rational_undividedLyapunov_eq_spectralRadius_mean p q hq hC D x y s w]
    congr 1
    apply integral_congr_ae
    exact (physicalPeriodRadius_eq_ae hC D x y s (rationalFlux p q) q).mono
      (fun φ hφ => congrArg Real.log (hφ w).symm)
  simp_rw [hL]
  let K := (insert z (range u)) ×ˢ (univ : Set (AddCircle PhasePeriod))
  have hK : IsCompact K := hu.isCompact_insert_range.prod isCompact_univ
  obtain ⟨v,_,hv⟩ := hK.exists_isMaxOn ⟨(z,0),Set.mem_insert _ _,Set.mem_univ _⟩ hf.continuousOn
  let B := Real.log (max 1 (f v))
  have hB : 0 ≤ B := Real.log_nonneg (le_max_left _ _)
  have hDom : Integrable (fun φ => |Real.log (a φ)| + B) μ₀ :=
    (physicalPeriodScale_log_integrable hC D x y s (rationalFlux p q) q).abs.add (integrable_const B)
  have hfa : ∀ᵐ φ ∂μ₀, 0 < a φ := physicalPeriodScale_pos_ae hC D x y s (rationalFlux p q) q
  have hfa' (φ) (hφ : 0 < a φ) (w : ℂ) : a φ ≤ f (w,φ) :=
    periodRadiusFromTrace_ge_scale hφ.le _
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence (fun φ => |Real.log (a φ)| + B) ?_ hDom ?_ ?_
  · intro n
    exact (Real.measurable_log.comp (hf.comp ((continuous_const (y := u n)).prodMk continuous_id)).measurable).aestronglyMeasurable
  · intro n
    filter_upwards [hfa] with φ hφ
    have hlo := Real.log_le_log hφ (hfa' φ hφ (u n))
    have hhi : Real.log (f (u n,φ)) ≤ B := Real.log_le_log (hφ.trans_le (hfa' φ hφ (u n)))
      ((hv (show (u n,φ) ∈ K from ⟨Set.mem_insert_of_mem _ (Set.mem_range_self n),Set.mem_univ _⟩)).trans
        (le_max_right (1 : ℝ) _))
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [neg_abs_le (Real.log (a φ)),abs_nonneg (Real.log (a φ))]
  · filter_upwards [hfa] with φ hφ
    exact ((hf.continuousAt.tendsto.comp (hu.prodMk_nhds tendsto_const_nhds))).log
      (hφ.trans_le (hfa' φ hφ z)).ne'

theorem rationalPlane_Thouless_real (p : ℤ) (q : ℕ) (hq : 0 < q)
    {C : ℝ} (hC : 0 < C) (D x y s E : ℝ) :
    siteLogPotential (siteEnergyMeasure (hamiltonian (rationalFlux p q) (restoringHops C D x y s))
        (hamiltonian_selfAdjoint (rationalFlux p q) (restoringHops C D x y s))) E =
      (undividedLyapunov hC D x y s (rationalFlux p q) (E : ℂ) : EReal) := by
  let H := hamiltonian (rationalFlux p q) (restoringHops C D x y s)
  let hH := hamiltonian_selfAdjoint (rationalFlux p q) (restoringHops C D x y s)
  have hν : ∀ᵐ e ∂siteEnergyMeasure H hH,
      e ∈ Icc (-(‖H‖*‖(1 : PlaneOperator)‖)) (‖H‖*‖(1 : PlaneOperator)‖) := by
    rw [siteEnergyMeasure]
    apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).2
    exact Eventually.of_forall fun e => abs_le.mp (by
      simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_mul_of_mem e.property)
  have h₁ := siteLogPotential_vertical_tendsto (E := E) _ hν
  have h₂ := continuous_coe_real_ereal.continuousAt.tendsto.comp
    (rational_undividedLyapunov_tendsto_energy p q hq hC D x y s (verticalEnergy_tendsto E))
  apply tendsto_nhds_unique h₁
  convert h₂ using 1
  funext n
  exact congrArg (fun r : ℝ => (r : EReal))
    (rationalPlane_Thouless_offReal p q hq hC D x y s _ (verticalEnergy_im_ne_zero E n))

#print axioms physicalPeriodRadius_eq_ae
#print axioms rational_undividedLyapunov_tendsto_energy
#print axioms rationalPlane_Thouless_real
end ExtendedHarper
