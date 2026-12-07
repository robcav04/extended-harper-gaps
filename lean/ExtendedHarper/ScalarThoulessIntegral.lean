import ExtendedHarper.FloorAssembly
import ExtendedHarper.RationalPotentialUpper

/-! The real-axis scalar Thouless identity is an ordinary integral.
The finite vertical lower bound rules out an atom at the real energy,
then controls the negative part by monotone convergence. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set

theorem realLogIntegral_of_verticalLower (ν : Measure ℝ) [IsFiniteMeasure ν]
    {M E L : ℝ} (hν : ∀ᵐ e ∂ν, e ∈ Icc (-M) M)
    (hlow : ∀ n, L ≤ siteLogPotentialOffReal ν (verticalEnergy E n)) :
    ν {E} = 0 ∧ Integrable (fun e => Real.log |E-e|) ν ∧
    siteLogPotential ν E = ((∫ e, Real.log |E-e| ∂ν : ℝ) : EReal) := by
  let f (n : ℕ) (e : ℝ) := offRealKernel (verticalEnergy E n) e
  let F (e : ℝ) := Real.log |E-e|
  have hfc (n : ℕ) : Continuous (f n) :=
    offRealKernel_continuous (verticalEnergy_im_ne_zero E n)
  have hf (n : ℕ) : Integrable (f n) ν :=
    integrable_continuous_of_ae_compact isCompact_Icc hν (hfc n)
  have hFd : Measurable F := Real.measurable_log.comp
    (continuous_const.sub continuous_id).abs.measurable
  have hdown (e : ℝ) : Antitone (fun n => f n e) := by
    intro i j hij
    apply Real.log_le_log
    · exact norm_pos_iff.mpr (sub_real_ne_zero_of_im (verticalEnergy_im_ne_zero E j) e)
    · exact verticalEnergy_dist_antitone E e hij
  let g (n : ℕ) (e : ℝ) := ENNReal.ofReal (f 0 e - f n e)
  let G (e : ℝ) := ⨆ n, g n e
  have hgm (n : ℕ) : Measurable (g n) := ((hfc 0).sub (hfc n)).measurable.ennreal_ofReal
  have hGm : Measurable G := Measurable.iSup hgm
  have hgm' : Monotone g := fun _ _ hij e =>
    ENNReal.ofReal_le_ofReal (sub_le_sub_left (hdown e hij) _)
  have hGfin : (∫⁻ e, G e ∂ν) < ⊤ := by
    change (∫⁻ e, ⨆ n, g n e ∂ν) < ⊤
    rw [lintegral_iSup hgm hgm']
    refine (iSup_le (fun n => ?_)).trans_lt
      (ENNReal.ofReal_lt_top (r := (∫ e, f 0 e ∂ν)-L))
    rw [show g n = fun e => ENNReal.ofReal ((f 0 - f n) e) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal ((hf 0).sub (hf n))
        (Eventually.of_forall fun e => sub_nonneg.mpr (hdown e (Nat.zero_le n)))]
    rw [show (∫ e, (f 0 - f n) e ∂ν) = (∫ e, f 0 e ∂ν) - ∫ e, f n e ∂ν
      from integral_sub (hf 0) (hf n)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hlow n) _)
  have hfE (n : ℕ) : f n E = Real.log (verticalHeight n) := by
    simp only [f, offRealKernel, verticalEnergy, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (verticalHeight_pos n)]
  have hlt (u : ℝ) : ∃ n : ℕ, u ≤ f 0 E - f n E := by
    have hpos : Tendsto verticalHeight atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨verticalHeight_tendsto,
        Eventually.of_forall fun n => verticalHeight_pos n⟩
    obtain ⟨n, hn⟩ :=
      ((tendsto_atBot.mp (Real.tendsto_log_nhdsGT_zero.comp hpos)) (f 0 E-u)).exists
    change Real.log (verticalHeight n) ≤ f 0 E-u at hn
    exact ⟨n, by rw [hfE n]; linarith⟩
  have hGE : G E = ⊤ := by
    by_contra hfin
    obtain ⟨n, hn⟩ := hlt ((G E).toReal + 1)
    have hincr : G E < ENNReal.ofReal ((G E).toReal + 1) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
    exact hincr.not_ge ((ENNReal.ofReal_le_ofReal hn).trans (le_iSup (fun k => g k E) n))
  have hne : ∀ᵐ e ∂ν, e ≠ E := by
    filter_upwards [ae_lt_top hGm hGfin.ne] with e he heq
    rw [heq, hGE] at he
    exact (lt_irrefl _ he)
  have hlim : ∀ᵐ e ∂ν, Tendsto (fun n => f n e) atTop (𝓝 (F e)) := by
    filter_upwards [hne] with e he
    have hh := ((verticalEnergy_tendsto E).sub_const (e : ℂ)).norm.log
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm he)))
    simpa only [f, F, offRealKernel, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hh
  have hGF : G =ᵐ[ν] fun e => ENNReal.ofReal (f 0 e - F e) := by
    filter_upwards [hlim] with e he
    apply tendsto_nhds_unique (tendsto_atTop_iSup (fun i j hij => hgm' hij e))
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub he)
  have hdiff : Integrable (fun e => f 0 e - F e) ν := by
    refine ⟨(hf 0).aestronglyMeasurable.sub hFd.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    apply lt_of_eq_of_lt _ hGfin
    apply lintegral_congr_ae
    filter_upwards [hGF, hlim] with e hge he
    have hle := le_of_tendsto' he (fun n => hdown e (Nat.zero_le n))
    rw [hge, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hFi : Integrable F ν := by
    convert (hf 0).sub hdiff using 1
    ext e
    simp only [Pi.sub_apply, sub_sub_cancel]
  have hM := integral_tendsto_of_tendsto_of_antitone hf hFi
    (Eventually.of_forall hdown) hlim
  have hM' := continuous_coe_real_ereal.continuousAt.tendsto.comp hM
  have hv := siteLogPotential_vertical_tendsto ν hν (E := E)
  exact ⟨by simpa only [ae_iff, not_not, Set.ofPred_eq_eq_singleton] using hne, hFi,
    tendsto_nhds_unique hv hM'⟩

/-- The exact printed scalar Thouless identity at real energies, with
integrability and absence of an atom at the evaluation energy. -/
theorem southeastThouless_real_integral (α C D x y s E : ℝ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) :
    let t := restoringHops C D x y s
    let ν := siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)
    ν {E} = 0 ∧ Integrable (fun e => Real.log |E-e|) ν ∧
      (∫ e, Real.log |E-e| ∂ν) =
        physicalDividedLyapunov α C D x y s (E : ℂ) + Real.log C := by
  intro t ν
  have hl := physicalPotential_logC_le α C D x y s E hC hD hx hs
  have hν := fluxSite_support t α
  have hlow (n : ℕ) : Real.log C ≤ siteLogPotentialOffReal ν (verticalEnergy E n) := by
    apply EReal.coe_le_coe_iff.mp
    exact hl.trans (iInf_le (fun k => (siteLogPotentialOffReal ν (verticalEnergy E k) : EReal)) n)
  obtain ⟨hatom, hi, hU⟩ := realLogIntegral_of_verticalLower ν hν hlow
  refine ⟨hatom, hi, EReal.coe_injective ?_⟩
  exact hU.symm.trans (southeastThouless_real α C D x y s E hC hD hx hs).2

end ExtendedHarper
