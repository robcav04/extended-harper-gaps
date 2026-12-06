import ExtendedHarper.GapMaximum
import ExtendedHarper.QuadrantHeightPrinted

/-! The vacancy and height proposition of §5, including the unique unit-force
normalization and the derivative evaluated on the same vacancy vector. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology

/-- At a fixed real gap energy, a vanishing site Green function is equivalent
to the existence of a uniquely normalized vacancy mode. -/
theorem planeVacancy_unique_unitForce {H : PlaneOperator} (hH : IsSelfAdjoint H)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ H) (hz : planeRealGreen H E = 0) :
    ∃! v : Plane, PlaneVacancyMode H (E : ℂ) v ∧ ((E : ℂ) • v-H v : Plane) = origin := by
  obtain ⟨u,hu⟩ := (planeVacancy_iff_realGreen_zero hH hE).mpr hz
  obtain ⟨a,ha,hua⟩ := planeVacancyMode_eq_smul_resolvent_origin hE hu
  let v := resolvent H (E : ℂ) origin
  have hvEq : ((E : ℂ) • v-H v : Plane) = origin := by
    dsimp only [v]
    rw [← planeGapEquiv_apply H (E : ℂ) hE, ← planeGapEquiv_symm_apply H (E : ℂ) hE]
    exact (planeGapEquiv H (E : ℂ) hE).apply_symm_apply origin
  have hv0 : v (0,0) = 0 := by
    have h := hu.2.1
    rw [hua, lp.coeFn_smul] at h
    exact (mul_eq_zero.mp h).resolve_left ha
  have hvm : PlaneVacancyMode H (E : ℂ) v :=
    ⟨planeResolvent_origin_ne_zero hE,hv0,fun p hp => by rw [hvEq,origin,lp.single_apply_ne 2 (0,0) 1 hp]⟩
  refine ⟨v,⟨hvm,hvEq⟩,fun w hw => ?_⟩
  apply (planeGapEquiv H (E : ℂ) hE).injective
  rw [planeGapEquiv_apply,planeGapEquiv_apply,hw.2,hvEq]

/-- At a bounded open gap on the restoring path, the height maximizer is
unique, all vacancy modes in the gap occur there and are multiples of its
unique unit-force mode, and the local branch obeys the printed height law.
The path parameter in the derivative is the logarithm of the strength. -/
theorem restoringVacancy_height_proposition {α C D x y τ : ℝ} (hα : Irrational α)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hτ : τ ≤ 0)
    {l r : ℝ} (hlr : l < r) :
    let H t := hamiltonian α (restoringHops C D x y (Real.exp t))
    let hH t := hamiltonian_selfAdjoint α (restoringHops C D x y (Real.exp t))
    let U := siteLogPotential (siteEnergyMeasure (H τ) (hH τ))
    (l : ℂ) ∈ spectrum ℂ (H τ) → (r : ℂ) ∈ spectrum ℂ (H τ) →
    (∀ e ∈ Ioo l r, (e : ℂ) ∉ spectrum ℂ (H τ)) →
    ∃ E ∈ Ioo l r, IsMaxOn U (Icc l r) E ∧
      (∀ e ∈ Ioo l r, IsMaxOn U (Icc l r) e → e = E) ∧
      (Real.log C : EReal) < U E ∧
      ∃ v : Plane, PlaneVacancyMode (H τ) (E : ℂ) v ∧
        ((E : ℂ) • v-H τ v : Plane) = origin ∧
        (∀ w : Plane, ((E : ℂ) • w-H τ w : Plane) = origin → w = v) ∧
        (∀ e ∈ Ioo l r, ∀ w, PlaneVacancyMode (H τ) (e : ℂ) w →
          e = E ∧ ∃ a : ℂ, a ≠ 0 ∧ w = a • v) ∧
        ∃ F : ℝ → ℝ, F τ = E ∧ ContDiffAt ℝ 1 F τ ∧
          (∀ᶠ t in 𝓝 τ, (F t : ℂ) ∉ spectrum ℂ (H t) ∧ planeRealGreen (H t) (F t) = 0) ∧
          HasDerivAt (fun t => gapLogPotential (H t) (hH t) (F t) - Real.log C)
            (2 * ((∑' p : Site, printedQuadrantWeight p * ‖v p‖^2) /
                 (∑' p : Site, ‖v p‖^2))) τ ∧
          ∀ (L R : ℝ → ℝ), ContinuousAt L τ → ContinuousAt R τ →
            L τ = l → R τ = r →
            (∀ᶠ t in 𝓝 τ, t ≤ 0 →
              (L t : ℂ) ∈ spectrum ℂ (H t) ∧ (R t : ℂ) ∈ spectrum ℂ (H t) ∧
              (∀ e ∈ Ioo (L t) (R t), (e : ℂ) ∉ spectrum ℂ (H t))) →
            ∀ᶠ t in 𝓝 τ, t ≤ 0 → F t ∈ Ioo (L t) (R t) ∧
              IsMaxOn (siteLogPotential (siteEnergyMeasure (H t) (hH t))) (Icc (L t) (R t)) (F t) := by
  dsimp only
  let H t := hamiltonian α (restoringHops C D x y (Real.exp t))
  let hH t := hamiltonian_selfAdjoint α (restoringHops C D x y (Real.exp t))
  change (l : ℂ) ∈ spectrum ℂ (H τ) → (r : ℂ) ∈ spectrum ℂ (H τ) → _
  intro hl hr hg
  have hs : Real.exp τ ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos τ).le, Real.exp_le_one_iff.mpr hτ⟩
  let U := siteLogPotential (siteEnergyMeasure (H τ) (hH τ))
  have hfloor (e : ℝ) : (Real.log C : EReal) ≤ U e ∧
      ((e : ℂ) ∈ spectrum ℂ (H τ) → U e = (Real.log C : EReal)) :=
    irrationalPlane_floor hα hC hD hx hy hs e
  obtain ⟨E,⟨hE,hmax,hpos,hz⟩,_⟩ := gapSitePotential_unique_interior_max (hH τ) hlr hg
    (fun e _ => (hfloor e).1) ((hfloor l).2 hl) ((hfloor r).2 hr)
  have henergy (e : ℝ) (he : e ∈ Ioo l r) (he0 : planeRealGreen (H τ) e = 0) : e = E :=
    (planeRealGreen_strictAntiOn_gap (hH τ) hg).injOn he hE (he0.trans hz.symm)
  have hmaxuniq (e : ℝ) (he : e ∈ Ioo l r) (hm : IsMaxOn U (Icc l r) e) : e = E := by
    apply henergy e he
    have heq (z : ℝ) (hz' : z ∈ Ioo l r) :
        (gapLogPotential (H τ) (hH τ) z : EReal) = U z :=
      gapLogPotential_eq_siteLogPotential _ _ z (real_not_mem_spectrum_of_complex (hg z hz'))
    have hloc : IsLocalMax (gapLogPotential (H τ) (hH τ)) e := by
      filter_upwards [Ioo_mem_nhds he.1 he.2] with z hz'
      apply EReal.coe_le_coe_iff.mp
      rw [heq z hz',heq e he]
      exact hm (Ioo_subset_Icc_self hz')
    exact hloc.hasDerivAt_eq_zero (gapLogPotential_hasDerivAt (hH τ) hg he)
  obtain ⟨v,⟨hvm,hv⟩,_⟩ := planeVacancy_unique_unitForce (hH τ) (hg E hE) hz
  have hvuni (w : Plane) (hw : ((E : ℂ) • w-H τ w : Plane) = origin) : w = v := by
    apply (planeGapEquiv (H τ) (E : ℂ) (hg E hE)).injective
    rw [planeGapEquiv_apply,planeGapEquiv_apply,hw,hv]
  have hresp : resolvent (H τ) (E : ℂ) origin = v := by
    apply hvuni
    rw [← planeGapEquiv_apply (H τ) (E : ℂ) (hg E hE),
      ← planeGapEquiv_symm_apply (H τ) (E : ℂ) (hg E hE)]
    exact (planeGapEquiv (H τ) (E : ℂ) (hg E hE)).apply_symm_apply origin
  refine ⟨E,hE,hmax,hmaxuniq,hpos,v,hvm,hv,hvuni,?_,?_⟩
  · intro e he w hw
    have he0 := (planeVacancy_iff_realGreen_zero (hH τ) (hg e he)).mp ⟨w,hw⟩
    have hEq := henergy e he he0
    subst e
    obtain ⟨a,ha,haw⟩ := planeVacancyMode_eq_smul_resolvent_origin (hg E hE) hw
    change w = a • resolvent (H τ) (E : ℂ) origin at haw
    exact ⟨rfl,a,ha,haw.trans (congrArg (a • ·) hresp)⟩
  · have hHc : ContDiff ℝ 1 H := restoringLogPath_contDiff α C D x y
    obtain ⟨F,hFE,hFc,hFz⟩ := planeGreen_critical_branch hH hHc.contDiffAt (hg E hE) hz
    have hFr : (F τ : ℂ) ∉ spectrum ℂ (H τ) := by rw [hFE]; exact hg E hE
    have hp : ContinuousAt (fun t => (t,F t)) τ :=
      continuousAt_id.prodMk hFc.continuousAt
    have hmem : (τ,F τ) ∈ {z : ℝ × ℝ | (z.2 : ℂ) ∉ spectrum ℂ (H z.1)} := hFr
    have hFres : ∀ᶠ t in 𝓝 τ, (F t : ℂ) ∉ spectrum ℂ (H t) :=
      hp.eventually ((jointPlaneResolvent_open H hHc.continuous).eventually_mem hmem)
    refine ⟨F,hFE,hFc,hFres.and hFz,?_,?_⟩
    · have hd := restoringGap_height_derivative_printed hα C D x y
        (hFc.differentiableAt (by simp)).hasDerivAt hFr (by rw [hFE]; exact hz)
      dsimp only at hd
      rw [hFE] at hd
      change HasDerivAt (fun t => gapLogPotential (H t) (hH t) (F t) - Real.log C)
        (2 * ((∑' p : Site, printedQuadrantWeight p * ‖resolvent (H τ) (E : ℂ) origin p‖^2) /
             (∑' p : Site, ‖resolvent (H τ) (E : ℂ) origin p‖^2))) τ at hd
      rw [hresp] at hd
      exact hd
    · intro L R hL hR hLl hRr hgap
      have hLF : L τ < F τ := by rw [hLl,hFE]; exact hE.1
      have hFR : F τ < R τ := by rw [hRr,hFE]; exact hE.2
      filter_upwards [hL.eventually_lt hFc.continuousAt hLF,
        hFc.continuousAt.eventually_lt hR hFR,hgap,hFz] with t hlt hrt ht hFtz ht0
      obtain ⟨hltsp,hrtsp,htg⟩ := ht ht0
      have hs' : Real.exp t ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos t).le, Real.exp_le_one_iff.mpr ht0⟩
      have hfloor' (e : ℝ) := irrationalPlane_floor hα hC hD hx hy hs' e
      obtain ⟨G,⟨hG,hGmax,_,hGz⟩,_⟩ :=
        gapSitePotential_unique_interior_max (hH t) (hlt.trans hrt) htg
          (fun e _ => (hfloor' e).1) ((hfloor' (L t)).2 hltsp) ((hfloor' (R t)).2 hrtsp)
      have hFG : F t = G :=
        (planeRealGreen_strictAntiOn_gap (hH t) htg).injOn ⟨hlt,hrt⟩ hG (hFtz.trans hGz.symm)
      exact ⟨⟨hlt,hrt⟩,hFG.symm ▸ hGmax⟩

#print axioms restoringVacancy_height_proposition
end ExtendedHarper
