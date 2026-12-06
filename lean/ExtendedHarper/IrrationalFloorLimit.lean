import ExtendedHarper.FluxSiteContinuity
import ExtendedHarper.PeriodicOrbitThoulessReal
import ExtendedHarper.RationalPotentialLowerReal
import ExtendedHarper.RationalPotentialUpperReal
import ExtendedHarper.RationalFluxApproximation
import ExtendedHarper.Covariance

/-! The limit passage in §4.2. The continuity hypothesis below is
explicit: it is the specialization of the cited joint continuity
theorem, not a declared axiom or a proof of that theorem. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix
set_option maxHeartbeats 1500000

theorem spectralPoints_tendsto_of_flux (t : Hoppings) {γ : ℕ → ℝ} {α E : ℝ}
    (hγ : Tendsto γ atTop (𝓝 α)) (hE : E ∈ spectrum ℝ (hamiltonian α t)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 E) ∧ ∀ n, u n ∈ spectrum ℝ (hamiltonian (γ n) t) := by
  have hm (n : ℕ) : ∃ e ∈ spectrum ℝ (hamiltonian (γ n) t),
      ∀ b ∈ spectrum ℝ (hamiltonian (γ n) t), dist e E ≤ dist b E := by
    let : Nontrivial PlaneOperator := ⟨⟨0,1,by
      intro he
      have hu := congrArg (fun A : PlaneOperator => A (lp.single 2 (0 : Site) 1) 0) he
      simp only [zero_apply,one_apply_eq_self,lp.coeFn_zero,Pi.zero_apply,lp.single_apply_self] at hu
      exact zero_ne_one hu⟩⟩
    let H := hamiltonian (γ n) t
    have hne : (spectrum ℝ H).Nonempty :=
      ContinuousFunctionalCalculus.spectrum_nonempty H (hamiltonian_selfAdjoint _ _)
    exact (ContinuousFunctionalCalculus.isCompact_spectrum H).exists_isMinOn hne
      (continuous_id.dist continuous_const).continuousOn
  choose u hu hmin using hm
  refine ⟨u, Metric.tendsto_atTop.mpr ?_, hu⟩
  intro ε hε
  have hnear := eventually_plane_spectrum_near_flux hγ t hE
    (sub_lt_self E hε) (lt_add_of_pos_right E hε)
  apply eventually_atTop.mp
  filter_upwards [hnear] with n hn
  obtain ⟨e,he,ha,hb⟩ := hn
  have hd : dist e E < ε := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  exact (hmin n e he).trans_lt hd

theorem irrationalThouless_offReal_of_continuity (p : ℕ → ℤ) (q : ℕ → ℕ)
    (hq : ∀ n, 0 < q n) {α C : ℝ} (hC : 0 < C) (D x y s : ℝ)
    (hf : Tendsto (fun n => rationalFlux (p n) (q n)) atTop (𝓝 α))
    (z : ℂ) (hz : z.im ≠ 0)
    (hc : ContinuousAt (fun v : ℝ × ℂ => undividedLyapunov hC D x y s v.1 v.2) (α,z)) :
    siteLogPotentialOffReal (siteEnergyMeasure (hamiltonian α (restoringHops C D x y s))
      (hamiltonian_selfAdjoint α (restoringHops C D x y s))) z =
      undividedLyapunov hC D x y s α z := by
  have hU := (continuous_flux_siteIntegral (restoringHops C D x y s)
    (fun e => Real.log ‖z-(e : ℂ)‖) (continuous_log_complex_distance z hz)).continuousAt.tendsto.comp hf
  have hL := hc.tendsto.comp (hf.prodMk_nhds (tendsto_const_nhds (x := z)))
  apply tendsto_nhds_unique hU
  convert hL using 1
  funext n
  exact rationalPlane_Thouless_offReal (p n) (q n) (hq n) hC D x y s z hz

theorem irrationalThouless_real_of_continuity (p : ℕ → ℤ) (q : ℕ → ℕ)
    (hq : ∀ n, 0 < q n) {α C : ℝ} (hC : 0 < C) (D x y s : ℝ)
    (hf : Tendsto (fun n => rationalFlux (p n) (q n)) atTop (𝓝 α))
    (hc : ∀ z, ContinuousAt (fun v : ℝ × ℂ => undividedLyapunov hC D x y s v.1 v.2) (α,z))
    (E : ℝ) :
    siteLogPotential (siteEnergyMeasure (hamiltonian α (restoringHops C D x y s))
      (hamiltonian_selfAdjoint α (restoringHops C D x y s))) E =
      (undividedLyapunov hC D x y s α (E : ℂ) : EReal) := by
  have hU := siteLogPotential_vertical_tendsto (E := E) _ (fluxSite_support (restoringHops C D x y s) α)
  have hL := continuous_coe_real_ereal.continuousAt.tendsto.comp
    ((hc (E : ℂ)).tendsto.comp (tendsto_const_nhds.prodMk_nhds (verticalEnergy_tendsto E)))
  apply tendsto_nhds_unique hU
  convert hL using 1
  funext n
  exact congrArg (fun r : ℝ => (r : EReal))
    (irrationalThouless_offReal_of_continuity p q hq hC D x y s hf _
      (verticalEnergy_im_ne_zero E n) (hc _))

/-- The real site potentials in §4.2 converge along arbitrary
convergent real energies and reduced rational flux approximants. -/
theorem rationalPlane_logPotential_tendsto_real (p : ℕ → ℤ) (q : ℕ → ℕ)
    (hq : ∀ n, 0 < q n) {α C : ℝ} (hC : 0 < C) (D x y s : ℝ)
    (hf : Tendsto (fun n => rationalFlux (p n) (q n)) atTop (𝓝 α))
    (hc : ∀ z, ContinuousAt (fun v : ℝ × ℂ => undividedLyapunov hC D x y s v.1 v.2) (α,z))
    {u : ℕ → ℝ} {E : ℝ} (hu : Tendsto u atTop (𝓝 E)) :
    Tendsto (fun n => siteLogPotential (siteEnergyMeasure
      (hamiltonian (rationalFlux (p n) (q n)) (restoringHops C D x y s))
      (hamiltonian_selfAdjoint _ _)) (u n))
      atTop (𝓝 (siteLogPotential (siteEnergyMeasure
        (hamiltonian α (restoringHops C D x y s)) (hamiltonian_selfAdjoint _ _)) E)) := by
  have heu : Tendsto (fun n => (u n : ℂ)) atTop (𝓝 (E : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hu
  have hL := (hc (E : ℂ)).tendsto.comp (hf.prodMk_nhds heu)
  have hL' := continuous_coe_real_ereal.continuousAt.tendsto.comp hL
  simp_rw [irrationalThouless_real_of_continuity p q hq hC D x y s hf hc E]
  refine hL'.congr (fun n => ?_)
  exact (rationalPlane_Thouless_real_via_orbits (p n) (q n) (hq n) hC D x y s (u n)).symm

theorem irrationalPlane_floor_of_joint_continuity (p : ℕ → ℤ) (q : ℕ → ℕ)
    (hq : ∀ n, 0 < q n) (hpq : ∀ n, Int.gcd (q n : ℤ) (p n) = 1)
    (hlarge : Tendsto q atTop atTop) {α C D x y s : ℝ}
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Icc 0 1)
    (hf : Tendsto (fun n => rationalFlux (p n) (q n)) atTop (𝓝 α))
    (hc : ∀ z, ContinuousAt (fun v : ℝ × ℂ => undividedLyapunov hC D x y s v.1 v.2) (α,z))
    (E : ℝ) :
    let t := restoringHops C D x y s
    let H := hamiltonian α t
    let U := siteLogPotential (siteEnergyMeasure H (hamiltonian_selfAdjoint α t)) E
    (Real.log C : EReal) ≤ U ∧ ((E : ℂ) ∈ spectrum ℂ H → U = (Real.log C : EReal)) := by
  dsimp only
  have hl (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 E)) :=
    rationalPlane_logPotential_tendsto_real p q hq hC D x y s hf hc hu
  have hlo : (Real.log C : EReal) ≤ siteLogPotential (siteEnergyMeasure
      (hamiltonian α (restoringHops C D x y s)) (hamiltonian_selfAdjoint _ _)) E := by
    apply ge_of_tendsto' (hl (fun _ => E) tendsto_const_nhds)
    intro n
    exact rationalPlane_potential_lower_via_real_Haar (p n) (q n) (hq n) (hpq n)
      (C := C) (D := D) (x := x) (y := y) (s := s) hC E
  refine ⟨hlo,?_⟩
  intro hE
  let t := restoringHops C D x y s
  have hEr : E ∈ spectrum ℝ (hamiltonian α t) := by
    rw [← realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint α t)]
    exact hE
  obtain ⟨u,hu,hus⟩ := spectralPoints_tendsto_of_flux t hf hEr
  have hright : Tendsto (fun n => Real.log C + Real.log 24 / (q n : ℝ)) atTop (𝓝 (Real.log C)) := by
    have hqR : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hlarge
    simpa only [div_eq_mul_inv,mul_zero,add_zero,Function.comp_apply] using
      tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hqR).const_mul (Real.log 24))
  have hright' := continuous_coe_real_ereal.continuousAt.tendsto.comp hright
  have hup := le_of_tendsto_of_tendsto' (hl u hu) hright' (fun n => by
    have hb : (u n : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux (p n) (q n)) t) := by
      change u n ∈ realSpectrum _
      rw [realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint _ _)]
      exact hus n
    exact rationalPlane_potential_upper_via_real_Haar (p n) (q n) (hq n) (hpq n) hC hD hx hy hs (u n) hb)
  exact le_antisymm hup hlo

theorem irrationalPlane_floor_reduction {α C D x y s : ℝ} (hα : Irrational α)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Icc 0 1)
    (hc : ∀ z, ContinuousAt (fun v : ℝ × ℂ => undividedLyapunov hC D x y s v.1 v.2) (α,z))
    (E : ℝ) :
    let t := restoringHops C D x y s
    let H := hamiltonian α t
    let U := siteLogPotential (siteEnergyMeasure H (hamiltonian_selfAdjoint α t)) E
    (Real.log C : EReal) ≤ U ∧ ((E : ℂ) ∈ spectrum ℂ H → U = (Real.log C : EReal)) := by
  obtain ⟨p,q,hq,hpq,hlarge,hf⟩ := irrational_has_reduced_rationalFlux_sequence α hα
  exact irrationalPlane_floor_of_joint_continuity p q hq hpq hlarge hC hD hx hy hs hf hc E

#print axioms spectralPoints_tendsto_of_flux
#print axioms irrationalPlane_floor_reduction
#print axioms irrationalPlane_floor_of_joint_continuity
#print axioms irrationalThouless_real_of_continuity
end ExtendedHarper
