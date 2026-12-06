import ExtendedHarper.JacobiSiteMeasure

/-! Weak continuity in flux for the actual site measure. Each power
moment is a finite calculation of continuous magnetic phases. The
plane operators themselves are not assumed norm continuous in flux. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Polynomial

theorem magneticHop_norm_le (α : ℝ) (v : Site) : ‖magneticHop α v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact (twistedShiftLinear_norm (translation v) (straightPhase α v) (norm_straightPhase α v) f).le

theorem pairedHop_norm_le (α r : ℝ) (v : Site) : ‖pairedHop α r v‖ ≤ 2*|r| := by
  rw [pairedHop,magneticHop_adjoint,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |r| *(‖magneticHop α v‖+‖magneticHop α (-v)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ ≤ |r| *(1+1) := mul_le_mul_of_nonneg_left (add_le_add (magneticHop_norm_le _ _) (magneticHop_norm_le _ _)) (abs_nonneg _)
    _ = _ := by ring

def fluxUniformNormBound (t : Hoppings) : ℝ :=
  2*|t.east|+2*|t.north|+2*|t.southeast|+2*|t.northeast|

theorem hamiltonian_norm_le_fluxUniform (α : ℝ) (t : Hoppings) :
    ‖hamiltonian α t‖ ≤ fluxUniformNormBound t := by
  unfold hamiltonian fluxUniformNormBound
  apply (norm_add_le _ _).trans
  apply add_le_add _ (pairedHop_norm_le _ _ _)
  apply (norm_add_le _ _).trans
  apply add_le_add _ (pairedHop_norm_le _ _ _)
  exact (norm_add_le _ _).trans (add_le_add (pairedHop_norm_le _ _ _) (pairedHop_norm_le _ _ _))

theorem continuous_flux_pow_apply (t : Hoppings) (n : ℕ) (p : Site) :
    Continuous (fun α : ℝ => ((hamiltonian α t)^n) origin p) := by
  induction n generalizing p with
  | zero => simpa using (continuous_const (y := origin p))
  | succ n ih =>
    have hφ (v : Site) : Continuous (fun α : ℝ => straightPhase α v p) := by
      unfold straightPhase
      fun_prop
    have he (α : ℝ) : ((hamiltonian α t)^(n+1)) origin p =
        hamiltonian α t (((hamiltonian α t)^n) origin) p := by
      rw [pow_succ']
      rfl
    simp_rw [he, hamiltonian_apply]
    exact (((continuous_const.mul (((hφ _).mul (ih _)).add ((hφ _).mul (ih _)))).add
      (continuous_const.mul (((hφ _).mul (ih _)).add ((hφ _).mul (ih _))))).add
      (continuous_const.mul (((hφ _).mul (ih _)).add ((hφ _).mul (ih _))))).add
      (continuous_const.mul (((hφ _).mul (ih _)).add ((hφ _).mul (ih _))))

theorem fluxSite_support (t : Hoppings) (α : ℝ) :
    ∀ᵐ e ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t),
      e ∈ Icc (-(fluxUniformNormBound t * ‖(1 : PlaneOperator)‖)) (fluxUniformNormBound t * ‖(1 : PlaneOperator)‖) := by
  rw [siteEnergyMeasure]
  apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).2
  exact Eventually.of_forall fun e => abs_le.mp
    ((by simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_mul_of_mem e.property :
      |e.val| ≤ ‖hamiltonian α t‖*‖(1 : PlaneOperator)‖).trans
        (mul_le_mul_of_nonneg_right (hamiltonian_norm_le_fluxUniform α t) (norm_nonneg _)))

theorem continuous_flux_integral_pow (t : Hoppings) (n : ℕ) :
    Continuous (fun α : ℝ => ∫ e : ℝ, e^n ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) := by
  have h (α : ℝ) :
      (∫ e : ℝ, e^n ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) =
        siteMeanReal ((hamiltonian α t)^n) := by
    rw [integral_siteEnergyMeasure_continuous _ _ (fun e : ℝ => e^n) (continuous_id.pow n),
      cfc_pow_id (R := ℝ) _ _ (hamiltonian_selfAdjoint _ _)]
  simp_rw [h]
  change Continuous (fun α : ℝ => (inner ℂ origin (((hamiltonian α t)^n) origin)).re)
  simp_rw [← originTrace_eq_inner]
  exact Complex.continuous_re.comp (continuous_flux_pow_apply t n (0,0))

private theorem integral_fluxPolynomial (t : Hoppings) (α : ℝ) (Q : ℝ[X]) :
    (∫ e, Q.eval e ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) =
      ∑ i ∈ Q.support, Q.coeff i * (∫ e : ℝ, e^i ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) := by
  have hp (e : ℝ) : Q.eval e = ∑ i ∈ Q.support, Q.coeff i * e^i := Q.eval_eq_sum
  simp_rw [hp]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro i _
    exact integrable_continuous_of_ae_compact isCompact_Icc (fluxSite_support t α)
      (continuous_const.mul (continuous_id.pow i))

theorem continuous_flux_siteIntegral (t : Hoppings) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun α : ℝ =>
      ∫ e, f e ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) := by
  let M := fluxUniformNormBound t * ‖(1 : PlaneOperator)‖
  let ν (α : ℝ) := siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)
  change Continuous (fun α : ℝ => ∫ e, f e ∂ν α)
  rw [continuous_iff_continuousAt]
  intro α
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Q,hQ⟩ := approximate_on_compact (Icc (-M) M) isCompact_Icc f hf.continuousOn (ε/3) (by positivity)
  have hc : Continuous (fun β : ℝ => ∫ e, Q.eval e ∂ν β) := by
    unfold ν
    simp_rw [integral_fluxPolynomial]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_flux_integral_pow t i))
  have hconv := Metric.tendsto_nhds.mp (hc.continuousAt (x := α)) (ε/3) (by positivity)
  filter_upwards [hconv] with β hβ
  have h1 := integral_dist_le_of_ae_compact isCompact_Icc (fluxSite_support t β) hf Q.continuous
    (ε/3) (fun x hx => by simpa only [norm_sub_rev] using (hQ x hx).le)
  have h3 := integral_dist_le_of_ae_compact isCompact_Icc (fluxSite_support t α) hf Q.continuous
    (ε/3) (fun x hx => by simpa only [norm_sub_rev] using (hQ x hx).le)
  have hh := dist_triangle4 (∫ e, f e ∂ν β) (∫ e, Q.eval e ∂ν β) (∫ e, Q.eval e ∂ν α) (∫ e, f e ∂ν α)
  rw [dist_comm] at h3
  change dist _ (∫ e, f e ∂ν α) < ε
  unfold ν at hh hβ ⊢
  linarith

/-- Every neighborhood of a spectral point at the limiting flux
meets the nearby spectra, via a positive continuous site test. -/
theorem eventually_plane_spectrum_near_flux {ι : Type*} {l : Filter ι}
    {γ : ι → ℝ} {α : ℝ} (hγ : Tendsto γ l (𝓝 α)) (t : Hoppings) {E a b : ℝ}
    (hE : E ∈ spectrum ℝ (hamiltonian α t)) (ha : a < E) (hb : E < b) :
    ∀ᶠ j in l, ∃ e ∈ spectrum ℝ (hamiltonian (γ j) t), e ∈ Ioo a b := by
  let f (e : ℝ) := max 0 (min (e-a) (b-e))
  let ν (β : ℝ) := siteEnergyMeasure (hamiltonian β t) (hamiltonian_selfAdjoint β t)
  have hf : Continuous f := continuous_const.max ((continuous_id.sub continuous_const).min
    (continuous_const.sub continuous_id))
  have hi (β : ℝ) : Integrable f (ν β) :=
    integrable_continuous_of_ae_compact isCompact_Icc (fluxSite_support t β) hf
  have hs : Function.support f = Ioo a b := by
    ext e
    change (max 0 (min (e-a) (b-e)) ≠ 0) ↔ (a < e ∧ e < b)
    have h : max 0 (min (e-a) (b-e)) ≠ 0 ↔ 0 < max 0 (min (e-a) (b-e)) :=
      ⟨fun hn => lt_of_le_of_ne (le_max_left _ _) (Ne.symm hn),ne_of_gt⟩
    rw [h]
    simp [lt_min_iff,sub_pos]
  have hp : 0 < ∫ e, f e ∂ν α := by
    have hf₀ : 0 ≤ f := fun _ => le_max_left _ _
    rw [integral_pos_iff_support_of_nonneg hf₀ (hi α),hs]
    exact siteEnergyMeasure_Ioo_pos α t E a b ha hb hE
  have hc := (continuous_flux_siteIntegral t f hf).continuousAt (x := α).tendsto.comp hγ
  filter_upwards [(tendsto_order.mp hc).1 0 hp] with j hj
  by_contra! hn
  have hz : (∫ e, f e ∂ν (γ j)) = 0 := by
    unfold ν siteEnergyMeasure
    rw [integral_map continuous_subtype_val.aemeasurable hf.aestronglyMeasurable]
    have hz' (e : spectrum ℝ (hamiltonian (γ j) t)) : f e.val = 0 := by
      have hh := hn e.val e.property
      rwa [← hs,Function.notMem_support] at hh
    simp [hz']
  exact (lt_irrefl (0 : ℝ)) (hz ▸ hj)

#print axioms continuous_flux_siteIntegral
#print axioms eventually_plane_spectrum_near_flux

end ExtendedHarper
