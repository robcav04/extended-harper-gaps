import ExtendedHarper.RationalVerticalLog
import ExtendedHarper.RationalPlaneSpectrum

/-! The upper half of the rational proposition: on the plane spectrum
the determinant is bounded by 24 C^q, and a compact torus makes this
upper estimate uniform while the imaginary part is lowered. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology
open scoped Matrix

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem verticalHeight_tendsto : Tendsto verticalHeight atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

theorem verticalEnergy_tendsto (E : ℝ) : Tendsto (verticalEnergy E) atTop (𝓝 (E : ℂ)) := by
  change Tendsto (fun n : ℕ => (E : ℂ)+(verticalHeight n : ℂ)*Complex.I) atTop (𝓝 (E : ℂ))
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp verticalHeight_tendsto
  simpa only [verticalEnergy,Function.comp_apply,Complex.ofReal_zero,zero_mul,add_zero] using
    tendsto_const_nhds.add (h.mul_const Complex.I)

theorem boundaryTorus_det_norm_le_on_plane (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (E : ℝ)
    (hE : (E : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) (restoringHops C D x y s)))
    (k : BlochTorus) :
    ‖((E : ℂ) • 1-boundaryTorusBlock p q hq (restoringHops C D x y s) k.1 k.2).det‖ ≤ 24*C^q := by
  rcases k with ⟨ψ,φ⟩
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective ψ
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective φ
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : (q : ℝ)*(u/q) = u := by rw [mul_comm,div_mul_cancel₀ _ hq']
  rw [boundaryTorusBlock_real,boundaryCircleBlock_real,← h,rationalBoundaryBlock_residual_det]
  exact rationalCharacteristic_norm_le_on_plane_spectrum p q hq hpq hC hD hx hy hs E (u/q) v hE

theorem boundaryTorus_log_continuous (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (z : ℂ)
    (hz : z.im ≠ 0) :
    Continuous (fun k : BlochTorus => Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖) := by
  have h (j : Fin q) := (continuous_log_complex_distance z hz).comp (continuous_blochEigenvalue p q hq t j)
  simp_rw [bloch_log_norm_det_eq_sum p q hq t _ z hz]
  exact continuous_finsetSum _ (fun j _ => h j)

theorem rationalPlane_potential_upper (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (E : ℝ)
    (hE : (E : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) (restoringHops C D x y s))) :
    siteLogPotential (siteEnergyMeasure (hamiltonian (rationalFlux p q) (restoringHops C D x y s))
      (hamiltonian_selfAdjoint (rationalFlux p q) (restoringHops C D x y s))) E ≤
      ((Real.log C + Real.log 24/(q : ℝ) : ℝ) : EReal) := by
  let t := restoringHops C D x y s
  let B : ℝ := 24*C^q
  have hB : 0 < B := by dsimp [B]; positivity
  let F (v : ℂ × BlochTorus) := ‖(v.1 • 1-boundaryTorusBlock p q hq t v.2.1 v.2.2).det‖
  have hS : Continuous (fun v : ℂ × BlochTorus => v.1 • (1 : Matrix (Fin q) (Fin q) ℂ)) :=
    continuous_fst.smul continuous_const
  have hF : Continuous F :=
    ((hS.sub ((continuous_boundaryTorusBlock p q hq t).comp continuous_snd)).matrix_det).norm
  rw [rationalPlane_logPotential_vertical]
  have hδ (δ : ℝ) (hδ : 0 < δ) :
      blochLogPotentialOnReal p q hq t E ≤ (((q : ℝ)⁻¹*Real.log (B+δ) : ℝ) : EReal) := by
    have he : ∀ᶠ z : ℂ in 𝓝 (E : ℂ), ∀ k : BlochTorus, F (z,k) < B+δ := by
      have hh := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (E : ℂ))
        (P := fun z k => F (z,k) < B+δ) fun k _ =>
          (hF.continuousAt.tendsto.eventually_lt_const
            ((boundaryTorus_det_norm_le_on_plane p q hq hpq hC hD hx hy hs E hE k).trans_lt
              (lt_add_of_pos_right B hδ)))
      simpa using hh
    obtain ⟨n,hn⟩ := ((verticalEnergy_tendsto E).eventually he).exists
    unfold blochLogPotentialOnReal
    refine (iInf_le _ n).trans (EReal.coe_le_coe_iff.mpr ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let z := verticalEnergy E n
    let G (k : BlochTorus) := Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖
    have hG := boundaryTorus_log_continuous p q hq t z (verticalEnergy_im_ne_zero E n)
    have hGi : Integrable G blochHaar :=
      hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ φ, ∫ ψ, G (ψ,φ) ∂μ₀ ∂μ₀) ≤ _
    rw [← integral_prod_symm G hGi]
    simpa only [integral_const,probReal_univ,one_smul] using integral_mono hGi
      (integrable_const (Real.log (B+δ))) (fun k => by
        have hr : 0 < ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖ := by
          rw [blochEigenvalue_det_product,norm_pos_iff]
          exact Finset.prod_ne_zero_iff.mpr (fun j _ => sub_real_ne_zero_of_im
            (verticalEnergy_im_ne_zero E n) _)
        exact Real.log_le_log hr (hn k).le)
  have hc : Tendsto (fun n => (((q : ℝ)⁻¹ * Real.log (B+verticalHeight n) : ℝ) : EReal))
      atTop (𝓝 ((((q : ℝ)⁻¹*Real.log B : ℝ) : EReal))) := by
    have h := (tendsto_const_nhds.add verticalHeight_tendsto).log (by simpa using hB.ne')
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp (by simpa using h.const_mul ((q : ℝ)⁻¹))
  have hh := ge_of_tendsto' hc (fun n => hδ (verticalHeight n) (verticalHeight_pos n))
  have he : (q : ℝ)⁻¹*Real.log B = Real.log C+Real.log 24/(q : ℝ) := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    unfold B
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hC.ne'),Real.log_pow]
    field_simp
    ring
  simpa only [he] using hh

#print axioms rationalPlane_potential_upper

end ExtendedHarper
