import ExtendedHarper.JMSpectralPullback
import ExtendedHarper.JMDichotomyGauge

/-! The real-phase formula of Jitomirskaya–Marx (their Theorem 5.1 at `ε = 0`) for
canonical couplings with `λ₁λ₃ ≠ 0` and a bond without real zeros. It follows from
Avila's criterion `JMPositiveRegularDichotomy` (positive regular growth gives an
exponential dichotomy, proved in `JMAvilaAssembly`): a spectral energy whose exponent
exceeds the bond mean cannot be regular. Used in Theorem 4.1, Step 2. -/
noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
local notation "T" => PhasePeriod
local notation "𝕋" => AddCircle PhasePeriod

/-- Avila's positive-regular criterion in the form needed for a Jacobi
resolvent: at every real phase, determinant-one analytic positive regular
growth has a two-sided exponential dichotomy along the integer orbit. -/
def JMPositiveRegularDichotomy : Prop :=
  ∀ (r β : ℝ) (_hr : 0 < r), Irrational β →
    ∀ (A : ℂ → TransferMatrix)
      (hper : ∀ z ∈ analyticDetStrip (-r) r, A (z+(T : ℂ)) = A z),
      AnalyticOnNhd ℂ A (analyticDetStrip (-r) r) →
      (∀ z ∈ analyticDetStrip (-r) r, (A z).det = 1) →
      0 < analyticShiftLyapunov A (T*β) 0 hper →
      JMRegularAtZero (fun y => analyticShiftLyapunov A (T*β) y hper) →
      ∀ φ : ℝ, Nonempty (JMStepDichotomy (fun (n : ℤ) (v : ℂ × ℂ) =>
        let w := A ((φ+(n : ℝ)*(T*β) : ℝ) : ℂ) *ᵥ ![v.1,v.2]
        (w 0,w 1)))

private theorem jmFloor_pairedNumerator_periodic (l₁ l₂ l₃ β : ℝ) (E z : ℂ) :
    jmPairedNumerator l₁ l₂ l₃ β E (z+(T : ℂ)) =
      jmPairedNumerator l₁ l₂ l₃ β E z := by
  have hT : (T : ℂ) = 2*(Real.pi : ℂ) := by simp [PhasePeriod]
  rw [jmPairedNumerator_explicit, jmPairedNumerator_explicit]
  rw [hT, Complex.cos_add_two_pi, ← hT, jmPairedBond_periodic]
  rw [map_add, Complex.conj_ofReal, add_sub_right_comm, jmPairedBond_periodic]

private theorem jmFloor_pairedShift_raw_eq (l₁ l₂ l₃ β : ℝ) (E : ℂ)
    {r : ℝ} (y : ℝ) (hy : T*y ∈ Ioo (-r) r) :
    analyticShiftLyapunov (l := -r) (r := r) (jmPairedNumerator l₁ l₂ l₃ β E)
        (T*β) (T*y) (fun z _ => jmFloor_pairedNumerator_periodic l₁ l₂ l₃ β E z) =
      jmShiftLyapunov l₁ l₂ l₃ β E y := by
  have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  simp only [jmShiftLyapunov, analyticShiftLyapunov, dite_eq_left hy, dite_eq_left hzero]
  apply congrArg (fun g : ℕ → ℝ => limUnder atTop g)
  funext n
  apply congrArg (fun A : JacobiCocycle =>
    jacobiCocycleLogMean A ((T*β : ℝ) : 𝕋) n/(n : ℝ))
  funext φ
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [analyticShiftCircleTransfer_repr, analyticShiftCircleTransfer_repr]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  change jmTransfer l₁ l₂ l₃ β E (((t : ℂ)+(T*y : ℝ)*Complex.I)/(T : ℂ)) =
    jmTransfer l₁ l₂ l₃ β E ((t : ℂ)/(T : ℂ)+(y : ℂ)*Complex.I)
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr phasePeriod_pos.out.ne']

private theorem jmFloor_norm_exponent {r : ℝ} (hr : 0 < r) (l₁ l₂ l₃ β : ℝ) (E : ℂ)
    (g : ℂ → ℂ) (hg : AnalyticOnNhd ℂ g (analyticDetStrip (-r) r))
    (hgp : ∀ z ∈ analyticDetStrip (-r) r, g (z+(T : ℂ)) = g z)
    (hgn : ∀ z ∈ analyticDetStrip (-r) r, g z ≠ 0)
    (hgsq : ∀ z ∈ analyticDetStrip (-r) r, g z ^ 2 = (jmPairedNumerator l₁ l₂ l₃ β E z).det)
    {ε : ℝ} (he : ε ∈ Ioo (-(r/2)) (r/2)) :
    jmPairedNormalizedLyapunov l₁ l₂ l₃ β E r g hgp ε =
      jmShiftLyapunov l₁ l₂ l₃ β E (ε/T) - jmPairedRealBondMean l₁ l₂ l₃ β E := by
  let A := jmPairedNumerator l₁ l₂ l₃ β E
  have he' : ε ∈ Ioo (-r) r := ⟨by linarith [he.1],by linarith [he.2]⟩
  have hdiv : T*(ε/T) = ε := by field_simp [phasePeriod_pos.out.ne']
  have hraw := jmFloor_pairedShift_raw_eq l₁ l₂ l₃ β E (ε/T)
    (by rwa [hdiv] : T*(ε/T) ∈ Ioo (-r) r)
  rw [hdiv] at hraw
  have hn (z : ℂ) (hz : z ∈ analyticDetStrip (-r) r) : jmPairedBond l₁ l₂ l₃ β z ≠ 0 := by
    intro h
    have hh := hgsq z hz
    rw [jmPairedNumerator_det,h,zero_mul] at hh
    exact pow_ne_zero _ (hgn z hz) hh
  have hc := jmPaired_detLogMean_const l₁ l₂ l₃ β E hr hn ⟨he.1.le,he.2.le⟩
  have hh := jmSqrtNormalized_exponent hr A g
    (jmPairedNumerator_analytic l₁ l₂ l₃ β E r) hg
    (fun z _ => jmFloor_pairedNumerator_periodic l₁ l₂ l₃ β E z)
    hgp hgn hgsq (T*β) he'
  change jmPairedNormalizedLyapunov l₁ l₂ l₃ β E r g hgp ε = _ at hh
  rw [hraw] at hh
  unfold jmPairedRealBondMean
  change horizontalPhaseMean (fun z => Real.log ‖(A z).det‖) ε =
    horizontalPhaseMean (fun z => Real.log ‖(A z).det‖) 0 at hc
  rwa [hc] at hh

/-- A spectral energy cannot be both positive after the bond correction and
regular. This uses the real unweighted physical row, not a formal
identification of the normalized cocycle with a Jacobi transfer. -/
theorem jmCanonical_positive_not_regular
    (hcriterion : JMPositiveRegularDichotomy) {β l₁ l₂ l₃ E : ℝ}
    (hβ : Irrational β)
    (hre : ∀ x : ℝ, jmPairedBond l₁ l₂ l₃ β (x : ℂ) ≠ 0)
    (hE : (E : ℂ) ∈ spectrum ℂ (jmCanonicalRow β (l₁,l₂,l₃)))
    (hL : 0 < jmShiftLyapunov l₁ l₂ l₃ β (E : ℂ) 0 -
      jmPairedRealBondMean l₁ l₂ l₃ β (E : ℂ)) :
    ¬ JMRegularAtZero (jmShiftLyapunov l₁ l₂ l₃ β (E : ℂ)) := by
  intro hreg
  obtain ⟨r,hr,g,hg,hgsq,hgn,hgp,hdet,-⟩ := jmPaired_normalization l₁ l₂ l₃ β (E : ℂ) hre
  let A₀ := jmPairedNumerator l₁ l₂ l₃ β (E : ℂ)
  let A := jmSqrtNormalized A₀ g
  let hper := jmSqrtNormalized_per
    (fun z _ => jmFloor_pairedNumerator_periodic l₁ l₂ l₃ β (E : ℂ) z) hgp
  have hana : AnalyticOnNhd ℂ A (analyticDetStrip (-r) r) :=
    fun z hz => ((hg z hz).inv (hgn z hz)).smul (jmPairedNumerator_analytic _ _ _ _ _ _ z hz)
  have hloc {ε : ℝ} (he : ε ∈ Ioo (-(r/2)) (r/2)) :
      analyticShiftLyapunov A (T*β) ε hper =
        jmShiftLyapunov l₁ l₂ l₃ β (E : ℂ) (ε/T) -
        jmPairedRealBondMean l₁ l₂ l₃ β (E : ℂ) :=
    jmFloor_norm_exponent hr _ _ _ _ _ g hg hgp hgn hgsq he
  have hnpos : 0 < analyticShiftLyapunov A (T*β) 0 hper := by
    rw [hloc (show (0 : ℝ) ∈ Ioo (-(r/2)) (r/2) from ⟨by linarith,by linarith⟩),zero_div]
    exact hL
  have hnreg : JMRegularAtZero (fun y => analyticShiftLyapunov A (T*β) y hper) := by
    obtain ⟨m,k,hk⟩ := hreg
    refine ⟨m/T,k-jmPairedRealBondMean l₁ l₂ l₃ β (E : ℂ),?_⟩
    have ht : Tendsto (fun y : ℝ => y/T) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.div_const T).continuousAt.tendsto (x := (0 : ℝ))
    filter_upwards [ht.eventually hk, Ioo_mem_nhds (show -(r/2) < 0 by linarith)
      (show 0 < r/2 by linarith)] with y hy hs
    rw [hloc hs,hy]
    ring
  obtain ⟨D⟩ := hcriterion r β hr hβ A hper hana hdet hnpos hnreg 0
  let p : ℝ × ℝ × ℝ := (l₁,l₂,l₃)
  let t := jmCanonicalHops p
  let B (φ : 𝕋) := eastwardBond β t φ 0
  let R (n : ℤ) : ℝ := (n : ℝ)*(T*β)
  let b (n : ℤ) := eastwardBond β t 0 n
  let V (n : ℤ) := (eastwardSiteEnergy β t 0 n : ℂ)
  let d (n : ℤ) := g (R n : ℂ)
  let c := jmPairedBond l₁ l₂ l₃ β
  have hBθ (θ : ℝ) : B (θ : 𝕋) = c (θ : ℂ) := by
    simpa [B,c,t,p] using jmCanonical_bond_at_angle β p θ 0
  have hbθ (n : ℤ) : b n = c (R n : ℂ) := by
    have hh := jmCanonical_bond_at_angle β p 0 n
    change b n = _
    convert hh using 2
    simp only [R, PhasePeriod, zero_add]
    push_cast
    ring
  have hprec (n : ℤ) : ((R n : ℝ) : ℂ)-((T*β : ℝ) : ℂ) = (R (n-1) : ℂ) := by
    dsimp [R]
    push_cast
    ring
  have hV (n : ℤ) : V n = 2*Complex.cos (R n : ℂ) := by
    have h := eastwardSiteEnergy_at_angle β 0 t n
    rw [show ((0 : ℝ) : 𝕋) = 0 by simp] at h
    change ((eastwardSiteEnergy β t 0 n : ℝ) : ℂ) = _
    rw [h]
    simp [t,p,jmCanonicalHops,R,PhasePeriod]
    ring_nf
  have hdsq (n : ℤ) : d n ^ 2 = b n * conj (b (n-1)) := by
    change g (R n : ℂ)^2 = _
    rw [hgsq _ (by simp [analyticDetStrip,hr]), jmPairedNumerator_det,
      Complex.conj_ofReal, hprec, hbθ, hbθ]
  have hBne (φ : 𝕋) : B φ ≠ 0 := by
    obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [hBθ]
    exact hre θ
  have hBc : Continuous B := eastwardBond_continuous_phase β t 0
  obtain ⟨φmin,_,hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set 𝕋).Nonempty) hBc.norm.continuousOn
  obtain ⟨U,hU⟩ := (isCompact_range hBc.norm).bddAbove
  let L := ‖B φmin‖
  have hLp : 0 < L := norm_pos_iff.mpr (hBne φmin)
  have hLower (n : ℤ) : L ≤ ‖b n‖ := by
    rw [hbθ, ← hBθ]
    exact hmin (Set.mem_univ _)
  have hUpper (n : ℤ) : ‖b n‖ ≤ U := by
    rw [hbθ, ← hBθ]
    exact hU ⟨_,rfl⟩
  have hbn (n : ℤ) : b n ≠ 0 := norm_pos_iff.mp (hLp.trans_le (hLower n))
  have hstep : (fun (n : ℤ) (v : ℂ × ℂ) =>
        let w := A ((0+(n : ℝ)*(T*β) : ℝ) : ℂ) *ᵥ ![v.1,v.2]
        (w 0,w 1)) = jmNormalizedStep b V d E := by
    funext n v
    rw [jmNormalizedStep_eq_mulVec b V d E n (hbn n)]
    have hA : A ((0+(n : ℝ)*(T*β) : ℝ) : ℂ) = jmDetNormalizedMatrix b V d E n := by
      change (g _ )⁻¹ • jmPairedNumerator l₁ l₂ l₃ β (E : ℂ) _ = _
      rw [zero_add, jmPairedNumerator_explicit, jmDetNormalizedMatrix,
        hbθ, hbθ, hV, Complex.conj_ofReal]
      rw [hprec]
    rw [hA]
  rw [hstep] at D
  apply (jm_not_mem_spectrum_of_dichotomy (jmCanonicalRow β p)
    (eastwardJacobiOperator_selfAdjoint β t 0) b V E
    (fun f n => eastwardJacobiOperator_apply β t 0 f n) hbn L⁻¹ (inv_nonneg.mpr hLp.le)
    (fun n => by rw [norm_inv]; exact inv_anti₀ hLp (hLower n))
    (jmDichotomy_of_detNormalized b V d E L U hLp hLower hUpper hdsq D))
  exact hE

theorem jmNonzeroProductFormula_of_positiveRegularDichotomy
    (hcriterion : JMPositiveRegularDichotomy) (β : ℝ) (hβ : Irrational β) :
    JMNonzeroProductFormula β := by
  intro l₁ l₂ l₃ hprod hre E hE
  exact jmPhysical_real_reduction l₁ l₂ l₃ β (E : ℂ) hβ hprod hre
    (jmCanonical_positive_not_regular hcriterion hβ hre hE)

end ExtendedHarper
