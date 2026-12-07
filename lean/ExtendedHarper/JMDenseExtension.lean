import ExtendedHarper.JMPhysicalAcceleration
import ExtendedHarper.WeakEdgesLocal
import ExtendedHarper.RationalPotentialUpper

/-! The canonical extended Harper row of Jitomirskaya–Marx, the joint continuity of its
undivided exponent in the couplings and the energy (their Theorem 1.2), and the
extension of the real-phase formula from couplings with `λ₁λ₃ ≠ 0` to vanishing diagonal
couplings at a fixed irrational rotation; spectral energies are matched by operator
norm. -/

noncomputable section
namespace ExtendedHarper

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
local notation "T" => PhasePeriod

/-- Canonical unit-onsite extended Harper couplings, ordered as in JM. -/
def jmCanonicalHops (p : ℝ × ℝ × ℝ) : Hoppings :=
  ⟨p.2.1, 1, p.2.2, p.1⟩

def jmCanonicalRow (β : ℝ) (p : ℝ × ℝ × ℝ) : RowOperator :=
  eastwardJacobiOperator β (jmCanonicalHops p) 0

/-- The physical row used by the spectral matching has precisely the
canonical right bond in the JM numerator, in the midpoint convention. -/
theorem jmCanonical_bond_at_angle (β : ℝ) (p : ℝ × ℝ × ℝ) (φ : ℝ) (j : ℤ) :
    eastwardBond β (jmCanonicalHops p) (φ : AddCircle T) j =
      jmPairedBond p.1 p.2.1 p.2.2 β
        ((φ+2*(j : ℝ)*Real.pi*β : ℝ) : ℂ) := by
  have he : jmCanonicalHops p = restoringHops p.2.2 p.1 p.2.1 1 1 := by
    simp [jmCanonicalHops, restoringHops]
  rw [he, eastwardBond_eq_analyticBond, jmPairedBond_formula]
  unfold complexBond
  push_cast
  simp
  ring_nf

private def jmDenseBond (β : ℝ) (p : ℝ × ℝ × ℝ) (t : ℝ) : ℂ :=
  jmPairedBond p.1 p.2.1 p.2.2 β (t : ℂ)

private theorem jmDenseBond_continuous (β : ℝ) :
    Continuous (Function.uncurry (jmDenseBond β)) := by
  change Continuous (fun w : (ℝ × ℝ × ℝ) × ℝ =>
    jmPairedBond w.1.1 w.1.2.1 w.1.2.2 β (w.2 : ℂ))
  simp only [jmPairedBond_formula]
  fun_prop

private theorem jmDenseBond_periodic (β : ℝ) (p : ℝ × ℝ × ℝ) :
    Function.Periodic (jmDenseBond β p) T := by
  intro t
  rw [jmDenseBond, jmDenseBond, Complex.ofReal_add, jmPairedBond_periodic]

private theorem jmDenseBond_uniform_lower (β : ℝ) (p : ℝ × ℝ × ℝ)
    (h : ∀ t : ℝ, jmDenseBond β p t ≠ 0) :
    ∃ c > 0, ∀ᶠ q in 𝓝 p, ∀ t : ℝ, c ≤ ‖jmDenseBond β q t‖ := by
  have hC := jmDenseBond_continuous β
  have ht : Continuous (fun t => ‖jmDenseBond β p t‖) :=
    (hC.comp (continuous_const.prodMk continuous_id)).norm
  have hK : IsCompact (Icc (0 : ℝ) T) := isCompact_Icc
  have hKne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, phasePeriod_pos.out.le⟩
  obtain ⟨t,htmem,hmin⟩ := hK.exists_isMinOn hKne ht.continuousOn
  let c := ‖jmDenseBond β p t‖/2
  have hc : 0 < c := div_pos (norm_pos_iff.mpr (h t)) (by norm_num)
  refine ⟨c,hc,?_⟩
  have hthevent : ∀ x ∈ Icc (0 : ℝ) T,
      ∀ᶠ qx in 𝓝 (p,x), c ≤ ‖jmDenseBond β qx.1 qx.2‖ := by
    intro x hx
    have hct : ContinuousAt (fun qx : (ℝ × ℝ × ℝ) × ℝ =>
        ‖jmDenseBond β qx.1 qx.2‖) (p,x) := hC.norm.continuousAt
    exact (continuousAt_const.eventually_lt hct
      (show c < ‖jmDenseBond β p x‖ from (half_lt_self (norm_pos_iff.mpr (h t))).trans_le
        (hmin hx))).mono fun _ hz => hz.le
  have he := hK.eventually_forall_of_forall_eventually
    (P := fun q (x : ℝ) => c ≤ ‖jmDenseBond β q x‖) hthevent
  filter_upwards [he] with q hq x
  obtain ⟨y,hy,hxy⟩ := (jmDenseBond_periodic β q).exists_mem_Ioc phasePeriod_pos.out x 0
  rw [hxy]
  exact hq y ⟨hy.1.le, by simpa using hy.2⟩

private def jmDenseMean (β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  horizontalPhaseMean (fun z =>
    Real.log ‖jmPairedBond p.1 p.2.1 p.2.2 β z‖) 0

private theorem jmDenseMean_continuousAt (β : ℝ) (p : ℝ × ℝ × ℝ)
    (h : ∀ t : ℝ, jmDenseBond β p t ≠ 0) : ContinuousAt (jmDenseMean β) p := by
  obtain ⟨c,hc,he⟩ := jmDenseBond_uniform_lower β p h
  let f (q : ℝ × ℝ × ℝ) (t : ℝ) := Real.log (max c ‖jmDenseBond β q t‖)
  have hf : Continuous (Function.uncurry f) :=
    (continuous_const.max (jmDenseBond_continuous β).norm).log
      (fun w => ne_of_gt (hc.trans_le (le_max_left _ _)))
  have hI : Continuous (fun q => ∫ t in Icc (0 : ℝ) T, f q t) :=
    continuous_parametric_integral_of_continuous hf isCompact_Icc
  have heq : (fun q => T⁻¹ * ∫ t in Icc (0 : ℝ) T, f q t) =ᶠ[𝓝 p] jmDenseMean β := by
    filter_upwards [he] with q hq
    unfold jmDenseMean horizontalPhaseMean
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun t => congrArg Real.log (max_eq_right (hq t))
  exact (continuous_const.mul hI).continuousAt.congr heq

private def jmDenseNumerator (β : ℝ) (p : (ℝ × ℝ × ℝ) × ℂ) (z : ℂ) : TransferMatrix :=
  jmPairedNumerator p.1.1 p.1.2.1 p.1.2.2 β p.2 z

private theorem jmDenseNumerator_continuous (β : ℝ) :
    Continuous (Function.uncurry (jmDenseNumerator β)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [Function.uncurry, jmDenseNumerator, jmPairedNumerator_explicit,
      jmPairedBond_formula] <;> fun_prop

private theorem jmDenseNumerator_periodic (β : ℝ) (p : (ℝ × ℝ × ℝ) × ℂ) (z : ℂ) :
    jmDenseNumerator β p (z+(T : ℂ)) = jmDenseNumerator β p z := by
  have hz : conj (z+(T : ℂ))-((T*β : ℝ) : ℂ) =
      conj z-((T*β : ℝ) : ℂ)+(T : ℂ) := by simp only [map_add, Complex.conj_ofReal]; ring
  have hc : Complex.cos (z+(T : ℂ)) = Complex.cos z := by
    simpa [PhasePeriod, Complex.ofReal_mul] using Complex.cos_add_two_pi z
  simp only [jmDenseNumerator, jmPairedNumerator_explicit, hz, hc,
    jmPairedBond_periodic]

/-- JM's joint continuity (their Theorem 1.2, for singular analytic cocycles)
applied to the canonical extended Harper numerator: the undivided exponent is
continuous in the couplings and the energy wherever the determinant does not
vanish identically. -/
theorem jmShiftLyapunov_continuousAt (β : ℝ) (hβ : Irrational β)
    (p : (ℝ × ℝ × ℝ) × ℂ)
    (hn : ∃ z ∈ analyticDetStrip (-1) 1,
      (jmPairedNumerator p.1.1 p.1.2.1 p.1.2.2 β p.2 z).det ≠ 0) :
    ContinuousAt (fun q : (ℝ × ℝ × ℝ) × ℂ =>
      jmShiftLyapunov q.1.1 q.1.2.1 q.1.2.2 β q.2 0) p := by
  let hper (q : (ℝ × ℝ × ℝ) × ℂ) (z : ℂ) (_ : z ∈ analyticDetStrip (-1) 1) :=
    jmDenseNumerator_periodic β q z
  have hh := jm_theorem_2_19_fixedStrip (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : 0 < (1 : ℝ)) (jmDenseNumerator β) (fun _ => β)
    (jmDenseNumerator_continuous β).continuousOn continuous_const hβ
    (fun q => jmPairedNumerator_analytic q.1.1 q.1.2.1 q.1.2.2 β q.2 1)
    hper hn
  have heq (q : (ℝ × ℝ × ℝ) × ℂ) :
      analyticShiftLyapunov (jmDenseNumerator β q) (T*β) 0 (hper q) =
        jmShiftLyapunov q.1.1 q.1.2.1 q.1.2.2 β q.2 0 := by
    have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
    simp only [jmShiftLyapunov, analyticShiftLyapunov, dite_eq_left h0]
    apply congrArg (fun g : ℕ → ℝ => limUnder atTop g)
    funext n
    apply congrArg (fun A : JacobiCocycle =>
      jacobiCocycleLogMean A ((T*β : ℝ) : AddCircle T) n/(n : ℝ))
    funext φ
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [analyticShiftCircleTransfer_repr, analyticShiftCircleTransfer_repr]
    change jmTransfer q.1.1 q.1.2.1 q.1.2.2 β q.2
        (((t : ℂ)+(0 : ℝ)*Complex.I)/(T : ℂ)) =
      jmTransfer q.1.1 q.1.2.1 q.1.2.2 β q.2
        (((t : ℂ)+(0 : ℝ)*Complex.I)/(T : ℂ)+(0 : ℝ)*Complex.I)
    simp
  simpa only [heq] using hh

private theorem jmDenseL_continuousAt (β : ℝ) (hβ : Irrational β)
    (p : (ℝ × ℝ × ℝ) × ℂ) (hp : ∀ t : ℝ, jmDenseBond β p.1 t ≠ 0) :
    ContinuousAt (fun q : (ℝ × ℝ × ℝ) × ℂ =>
      jmShiftLyapunov q.1.1 q.1.2.1 q.1.2.2 β q.2 0) p := by
  have hz : (0 : ℂ) ∈ analyticDetStrip (-1) 1 := by norm_num [analyticDetStrip]
  refine jmShiftLyapunov_continuousAt β hβ p ⟨0, hz, ?_⟩
  rw [jmPairedNumerator_det]
  exact mul_ne_zero (by simpa [jmDenseBond] using hp 0)
    ((map_ne_zero (starRingEnd ℂ)).mpr (by
      simpa [jmDenseBond] using hp (-(T*β))))

private def jmDenseRadiusLog (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.log ‖((1+jmDiscriminantRoot p.1 p.2.2)/2 : ℂ)‖

private theorem jmDenseRadiusLog_continuousAt_zeroProduct (p : ℝ × ℝ × ℝ)
    (hp : p.1*p.2.2 = 0) : ContinuousAt jmDenseRadiusLog p := by
  let g (q : ℝ × ℝ × ℝ) := 1-4*(q.1*q.2.2)
  let F (q : ℝ × ℝ × ℝ) := ((1+(Real.sqrt (g q) : ℂ))/2 : ℂ)
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : g p = 1 := by simp [g,hp]
  have hF : Continuous F := by unfold F; fun_prop
  have hF0 : F p = 1 := by simp [F,hg0]
  have hc : ContinuousAt (fun q => Real.log ‖F q‖) p :=
    hF.norm.continuousAt.log (by simp [hF0])
  have heq : (fun q => Real.log ‖F q‖) =ᶠ[𝓝 p] jmDenseRadiusLog := by
    have he : ∀ᶠ q in 𝓝 p, 0 < g q :=
      continuousAt_const.eventually_lt hg.continuousAt (show 0 < g p by simp [hg0])
    filter_upwards [he] with q hq
    unfold jmDenseRadiusLog jmDiscriminantRoot F
    rw [show 1-4*q.1*q.2.2 = g q by unfold g; ring, ite_eq_left hq.le]
  exact hc.congr heq

private def jmDenseDetune (a : ℝ) (n : ℕ) : ℝ :=
  if a = 0 then verticalHeight n else a

private theorem jmDenseDetune_ne (a : ℝ) (n : ℕ) : jmDenseDetune a n ≠ 0 := by
  by_cases ha : a = 0
  · simp [jmDenseDetune, ha, (verticalHeight_pos n).ne']
  · simp [jmDenseDetune, ha]

private theorem jmDenseDetune_tendsto (a : ℝ) : Tendsto (jmDenseDetune a) atTop (𝓝 a) := by
  by_cases ha : a = 0
  · subst a
    exact verticalHeight_tendsto.congr (fun n => by simp [jmDenseDetune])
  · exact tendsto_const_nhds.congr (fun n => by simp [jmDenseDetune, ha])

/-- The as-yet separate nonsingular spectral formula, restricted to
nonzero products of the two diagonal coefficients. -/
def JMNonzeroProductFormula (β : ℝ) : Prop :=
  ∀ (l₁ l₂ l₃ : ℝ), l₁*l₃ ≠ 0 →
    (∀ t : ℝ, jmPairedBond l₁ l₂ l₃ β (t : ℂ) ≠ 0) →
    ∀ E : ℝ, (E : ℂ) ∈ spectrum ℂ (jmCanonicalRow β (l₁,l₂,l₃)) →
      jmShiftLyapunov l₁ l₂ l₃ β (E : ℂ) 0 =
        max (jmPairedRealBondMean l₁ l₂ l₃ β (E : ℂ))
          (Real.log ‖((1+jmDiscriminantRoot l₁ l₃)/2 : ℂ)‖)

private theorem jmDenseCanonicalPlane_continuous (β : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => hamiltonian β (jmCanonicalHops p)) :=
  hamiltonian_continuous_of_hoppings β jmCanonicalHops
    (by unfold jmCanonicalHops; fun_prop) (by unfold jmCanonicalHops; fun_prop)
    (by unfold jmCanonicalHops; fun_prop) (by unfold jmCanonicalHops; fun_prop)

set_option maxHeartbeats 450000 in
/-- The real-phase max formula extends from nonzero diagonal product to
all nonsingular canonical couplings, including zero product. -/
theorem jm_real_formula_of_nonzeroProduct (β : ℝ) (hβ : Irrational β)
    (hformula : JMNonzeroProductFormula β) (p : ℝ × ℝ × ℝ)
    (hb : ∀ t : ℝ, jmPairedBond p.1 p.2.1 p.2.2 β (t : ℂ) ≠ 0)
    (E : ℝ) (hE : (E : ℂ) ∈ spectrum ℂ (jmCanonicalRow β p)) :
      jmShiftLyapunov p.1 p.2.1 p.2.2 β (E : ℂ) 0 =
        max (jmPairedRealBondMean p.1 p.2.1 p.2.2 β (E : ℂ))
          (Real.log ‖((1+jmDiscriminantRoot p.1 p.2.2)/2 : ℂ)‖) := by
  by_cases hp : p.1*p.2.2 = 0
  · let q (n : ℕ) : ℝ × ℝ × ℝ := (jmDenseDetune p.1 n,p.2.1,jmDenseDetune p.2.2 n)
    have hqt : Tendsto q atTop (𝓝 p) :=
      (jmDenseDetune_tendsto p.1).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (jmDenseDetune_tendsto p.2.2))
    obtain ⟨c,hc,hnb⟩ := jmDenseBond_uniform_lower β p hb
    have hqnb : ∀ᶠ n in atTop, ∀ t : ℝ,
        jmPairedBond (q n).1 (q n).2.1 (q n).2.2 β (t : ℂ) ≠ 0 := by
      filter_upwards [hqt.eventually hnb] with n hn t
      exact norm_pos_iff.mp (hc.trans_le (hn t))
    let H := fun a => hamiltonian β (jmCanonicalHops a)
    have hsa (a : ℝ × ℝ × ℝ) : IsSelfAdjoint (H a) :=
      hamiltonian_selfAdjoint β (jmCanonicalHops a)
    have hspec (a : ℝ × ℝ × ℝ) : spectrum ℂ (jmCanonicalRow β a) = spectrum ℂ (H a) :=
      eastwardJacobi_spectrum_eq_plane β hβ (jmCanonicalHops a) 0
    have hEr : E ∈ spectrum ℝ (H p) :=
      (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := PlaneOperator) (a := H p) (r := E)).mp
        (hspec p ▸ hE)
    let : Nontrivial PlaneOperator := ⟨⟨0,1,by
      intro h
      have hu := congrArg (fun A : PlaneOperator => A (lp.single 2 (0 : Site) 1) 0) h
      simp only [zero_apply, one_apply_eq_self, lp.coeFn_zero, Pi.zero_apply, lp.single_apply_self] at hu
      exact zero_ne_one hu⟩⟩
    have hnear (n : ℕ) : ∃ e ∈ spectrum ℝ (H (q n)), |E-e| ≤ ‖H p-H (q n)‖ :=
      spectral_proximity_of_norm_sub _ _ (hsa p) (hsa (q n)) E hEr
    choose u hu hdist using hnear
    have hclose : Tendsto (fun n => ‖H p-H (q n)‖) atTop (𝓝 0) := by
      have hH : Continuous H := jmDenseCanonicalPlane_continuous β
      have hh := (tendsto_const_nhds (x := H p)).sub (hH.continuousAt.tendsto.comp hqt)
      simpa only [Function.comp_apply, sub_self, norm_zero] using hh.norm
    have hut : Tendsto u atTop (𝓝 E) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hclose
      simpa [Real.dist_eq, abs_sub_comm] using hdist n
    let f (n : ℕ) : (ℝ × ℝ × ℝ) × ℂ := (q n,(u n : ℂ))
    have hft : Tendsto f atTop (𝓝 (p,(E : ℂ))) :=
      hqt.prodMk_nhds (Complex.continuous_ofReal.continuousAt.tendsto.comp hut)
    let L (a : (ℝ × ℝ × ℝ) × ℂ) :=
      jmShiftLyapunov a.1.1 a.1.2.1 a.1.2.2 β a.2 0
    let M (a : ℝ × ℝ × ℝ) := max (jmDenseMean β a) (jmDenseRadiusLog a)
    have hLc : ContinuousAt L (p,(E : ℂ)) := jmDenseL_continuousAt β hβ _ hb
    have hMc : ContinuousAt M p :=
      (jmDenseMean_continuousAt β p hb).max (jmDenseRadiusLog_continuousAt_zeroProduct p hp)
    have hlim : Tendsto (L ∘ f) atTop (𝓝 (L (p,(E : ℂ)))) := Tendsto.comp hLc hft
    have hlim' : Tendsto (M ∘ q) atTop (𝓝 (M p)) := Tendsto.comp hMc hqt
    have heq : L ∘ f =ᶠ[atTop] M ∘ q := by
      filter_upwards [hqnb] with n hnb'
      have hm : (u n : ℂ) ∈ spectrum ℂ (H (q n)) :=
        (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := PlaneOperator)
          (a := H (q n)) (r := u n)).mpr (hu n)
      have hmr : (u n : ℂ) ∈ spectrum ℂ (jmCanonicalRow β (q n)) :=
        (hspec (q n)).symm ▸ hm
      have hprod : (q n).1*(q n).2.2 ≠ 0 := mul_ne_zero (jmDenseDetune_ne _ _) (jmDenseDetune_ne _ _)
      have h := hformula (q n).1 (q n).2.1 (q n).2.2 hprod hnb' (u n) hmr
      rw [jmPairedRealBondMean_eq_bond _ _ _ _ _ hnb'] at h
      exact h
    have hout := tendsto_nhds_unique hlim (hlim'.congr' heq.symm)
    rw [jmPairedRealBondMean_eq_bond _ _ _ _ _ hb]
    exact hout
  · exact hformula p.1 p.2.1 p.2.2 hp hb E hE

end ExtendedHarper
