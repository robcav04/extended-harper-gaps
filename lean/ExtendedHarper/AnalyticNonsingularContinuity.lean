import ExtendedHarper.CocycleNormalizedExponent
import ExtendedHarper.AnalyticStripDetCover
import ExtendedHarper.AnalyticNonsingularLDT
import ExtendedHarper.AnalyticFiniteProductProxy
import ExtendedHarper.AnalyticPositiveLyapunovContinuity

/-! Analytic joint continuity for arbitrary nonsingular 2 × 2 cocycles
on a common strip. The parameter space can be infinite-dimensional, and
all nearby rational as well as irrational frequencies are allowed. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
set_option maxHeartbeats 600000

theorem continuous_cocycleDetLogMean_compact {P : Type*} [TopologicalSpace P]
    (A : P → JacobiCocycle) (hA : Continuous (Function.uncurry A))
    (hD : ∀ q θ, (A q θ).det ≠ 0) :
    Continuous (fun q => cocycleDetLogMean (A q)) := by
  have h (i j : Fin 2) : Continuous (fun w : P × 𝕋 => A w.1 w.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hd : Continuous (fun w : P × 𝕋 => (A w.1 w.2).det) := by
    simp only [Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  exact continuous_phaseIntegral_compact _ (hd.norm.log (fun w => norm_ne_zero_iff.mpr (hD w.1 w.2)))

theorem normalized_cocycleLyapunov_nonneg (A : JacobiCocycle) (ω : 𝕋)
    (hA : Continuous A) (hD : ∀ θ, ‖(A θ).det‖ = 1) :
    0 ≤ cocycleLyapunov A ω := by
  have hL := finiteGrowth_detOne_tendsto A ω hA hD
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hL
  filter_upwards with n
  unfold finiteGrowth jacobiCocycleLogMean
  apply div_nonneg _ (Nat.cast_nonneg n)
  apply integral_nonneg
  intro θ
  exact Real.log_nonneg (matrix_two_detOne_gramTrace _ (norm_det_cocycleProduct_one A ω hD n θ)).1

private theorem normalized_cocycleLyapunov_continuousAt_zero {P : Type*} [TopologicalSpace P]
    (B : P → JacobiCocycle) (ω : P → 𝕋)
    (hB : Continuous (Function.uncurry B)) (hω : Continuous ω)
    (hdet : ∀ z θ, ‖(B z θ).det‖ = 1) {p : P}
    (hp : cocycleLyapunov (B p) (ω p) = 0) :
    ContinuousAt (fun z => cocycleLyapunov (B z) (ω z)) p := by
  have hsection (z : P) : Continuous (fun θ : 𝕋 => (z,θ)) := continuous_const.prodMk continuous_id
  have hBc (z : P) : Continuous (B z) := hB.comp (hsection z)
  rw [ContinuousAt,tendsto_order]
  constructor
  · intro a ha
    rw [hp] at ha
    exact Eventually.of_forall (fun z => ha.trans_le (normalized_cocycleLyapunov_nonneg _ _ (hBc z) (hdet z)))
  · intro a ha
    obtain ⟨n,hn,hna⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((finiteGrowth_detOne_tendsto (B p) (ω p) (hBc p) (hdet p)).eventually
        (gt_mem_nhds ha))).exists
    have hf := continuous_finiteGrowth_family_compact B ω hB hω
      (fun z θ => norm_ne_zero_iff.mp (by rw [hdet]; norm_num)) n
    filter_upwards [hf.continuousAt.tendsto.eventually (gt_mem_nhds hna)] with z hz
    exact (cocycleLyapunov_le_finiteGrowth_detOne _ _ (hBc z) (hdet z) hn).trans_lt hz

private theorem analyticMatrix_entry_differentiableOn {F : ℂ → TransferMatrix}
    {S : Set ℂ} (hF : AnalyticOnNhd ℂ F S) (i j : Fin 2) :
    DifferentiableOn ℂ (fun z => F z i j) S := by
  let l : TransferMatrix →ₗ[ℂ] ℂ :=
    ⟨⟨fun M => M i j,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let L : TransferMatrix →L[ℂ] ℂ := ⟨l,l.continuous_of_finiteDimensional⟩
  exact L.differentiable.comp_differentiableOn hF.differentiableOn

/-- Fixed-strip nonsingular joint continuity. Giving a jointly continuous
family of real phase restrictions and locally uniform analytic strip
bounds suffices, independent of its parametrization. -/
theorem analytic_nonsingular_continuousAt {P : Type*} [TopologicalSpace P]
    (F : P → ℂ → TransferMatrix) (A : P → JacobiCocycle) (freq : P → ℝ)
    {Q : Set P} {p : P} (hQ : Q ∈ 𝓝 p) (hirr : Irrational (freq p))
    {d U : ℝ} (hd : 0 < d) (hU : 1 ≤ U)
    (hA : Continuous (Function.uncurry A)) (hf : Continuous freq)
    (hD : ∀ q θ, (A q θ).det ≠ 0)
    (hF : ∀ q ∈ Q, AnalyticOnNhd ℂ (F q) {t : ℂ | t.im ∈ Ioo (-3*d) (3*d)})
    (hper : ∀ q ∈ Q, Function.Periodic (F q) (PhasePeriod : ℂ))
    (hb : ∀ q ∈ Q, ∀ t : ℂ, t.im ∈ Ioo (-3*d) (3*d) →
      ‖F q t‖ ≤ U ∧ U⁻¹ ≤ ‖(F q t).det‖)
    (hreal : ∀ q ∈ Q, ∀ t : ℝ, A q (t : 𝕋) = F q t) :
    ContinuousAt (fun q => cocycleLyapunov (A q) (longitudinalRotation (freq q) 1)) p := by
  let B (q : P) : JacobiCocycle := avalancheNormalize ∘ A q
  let ω (q : P) := longitudinalRotation (freq q) 1
  have hDU (w : P × 𝕋) : (Function.uncurry A w).det ≠ 0 := by
    change (A w.1 w.2).det ≠ 0
    exact hD w.1 w.2
  have hB : Continuous (Function.uncurry B) := by
    change Continuous (avalancheNormalize ∘ Function.uncurry A)
    exact continuous_avalancheNormalize_family (A := Function.uncurry A) hA hDU
  have hsection (q : P) : Continuous (fun θ : 𝕋 => (q,θ)) := continuous_const.prodMk continuous_id
  have hAc (q : P) : Continuous (A q) := by
    change Continuous (Function.uncurry A ∘ fun θ : 𝕋 => (q,θ))
    exact hA.comp (hsection q)
  have hBc (q : P) : Continuous (B q) := by
    change Continuous (avalancheNormalize ∘ A q)
    exact continuous_avalancheNormalize_comp (hAc q) (hD q)
  have hdet (q : P) (θ : 𝕋) : ‖(B q θ).det‖ = 1 := avalancheNormalize_det_norm _ (hD q θ)
  have hω : Continuous ω := by
    have hw : Continuous (fun q : P => (2*Real.pi)*freq q*((1 : ℤ) : ℝ)) :=
      (continuous_const.mul hf).mul continuous_const
    exact (AddCircle.continuous_mk' PhasePeriod).comp hw
  obtain ⟨K,hK,H,hH,c,hc,hdata⟩ := analytic_nonsingular_large_deviation_uniform hd hU
  have hdata' (q : P) (hq : q ∈ Q) := hdata (F q) (hF q hq) (hper q hq)
    (hb q hq) (A q) (hAc q) (hreal q hq) (freq q)
  have hproxy (κ : ℝ) (hκ : 0 < κ) :
      ∃ D : ℕ, ∀ q ∈ Q, ∀ n > 0, ∃ Pn : JacobiCocycle, Continuous Pn ∧
        (∀ i j, PhasePolynomial (D*n) (fun θ => Pn θ i j)) ∧
        (∀ θ, (Pn θ).det ≠ 0) ∧ ∀ θ,
          |pointGrowth (B q) (ω q) n θ - determinantNormalizedLog (Pn θ) n| ≤ κ/4 := by
    have hUpos : 0 < U := zero_lt_one.trans_le hU
    obtain ⟨D,hpr⟩ :=
      analytic_finiteProduct_normalizedLog_proxy_all (U := 2*U) hd
        (by positivity) (inv_pos.mpr hUpos) (inv_le_one_of_one_le₀ hU) hκ
    refine ⟨D,?_⟩
    intro q hq n hn
    have hsub : {t : ℂ | |t.im| ≤ d} ⊆ {t : ℂ | t.im ∈ Ioo (-3*d) (3*d)} := by
      intro t ht
      change |t.im| ≤ d at ht
      have h := abs_le.mp ht
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    have hentry (i j : Fin 2) :
        DifferentiableOn ℂ (fun t => F q t i j) {t : ℂ | |t.im| ≤ d} :=
      (analyticMatrix_entry_differentiableOn (hF q hq) i j).mono hsub
    have hentryBound (t : ℂ) (ht : |t.im| ≤ d) (i j : Fin 2) : ‖F q t i j‖ ≤ 2*U := by
      exact ((matrix_l2_entry_le _ i j).trans (hb q hq t (hsub ht)).1).trans
        (by linarith only [hU])
    have hdetLow (θ : 𝕋) : U⁻¹ ≤ ‖(A q θ).det‖ := by
      obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [hreal q hq]
      exact (hb q hq _ (by simp only [Complex.ofReal_im,mem_Ioo]; constructor <;> linarith)).2
    obtain ⟨Pn,hPc,hPp,hPd,hPg⟩ := hpr hentry (hper q hq) hentryBound
      (hreal q hq) hdetLow (2*Real.pi*freq q*((1 : ℤ) : ℝ)) n hn
    refine ⟨Pn,hPc,hPp,hPd,fun θ => ?_⟩
    have h₁ : (jacobiCocycleProduct (A q) (ω q) n θ).det ≠ 0 :=
      jacobiCocycleProduct_det_ne_zero _ _ (hD q) n θ
    have hg := hPg θ
    change |determinantNormalizedLog (jacobiCocycleProduct (A q) (ω q) n θ) n -
      determinantNormalizedLog (Pn θ) n| ≤ κ/4 at hg
    change |Real.log ‖jacobiCocycleProduct (avalancheNormalize ∘ A q) (ω q) n θ‖ / n -
      determinantNormalizedLog (Pn θ) n| ≤ κ/4
    rw [← avalancheNormalize_product, avalancheNormalize_logNorm _ h₁]
    exact hg
  have h0 := normalized_cocycleLyapunov_nonneg (B p) (ω p) (hBc p) (hdet p)
  have hLc : ContinuousAt (fun q => cocycleLyapunov (B q) (ω q)) p := by
    rcases eq_or_lt_of_le h0 with he | hp
    · exact normalized_cocycleLyapunov_continuousAt_zero B ω hB hω hdet he.symm
    · exact positive_normalized_continuousAt_of_matrix_proxy B freq hQ hirr hK hc hB hf hdet
        (fun q hq => (hdata' q hq).2.2.1) hproxy
        (fun q hq => (hdata' q hq).2.2.2) hp
  classical
  -- JM (2.12), with the holomorphic determinant root on the doubled
  -- phase circle. The norm-based estimates above apply to the same exponent.
  let T₂ := AddCircle (PhasePeriod+PhasePeriod)
  let ξ (q : P) : ℝ := (2*Real.pi)*freq q*((1 : ℤ) : ℝ)
  have hC (q : P) (hq : q ∈ Q) :
      ∃ C : T₂ → TransferMatrix, analyticDetCoverLyapunov C (ξ q : T₂) =
        cocycleLyapunov (B q) (ω q) := by
    have hγ : (0 : ℝ) ∈ Ioo (-3*d) (3*d) := ⟨by linarith,by linarith⟩
    have he (i j : Fin 2) :
        DifferentiableOn ℂ (fun z => F q z i j) (analyticDetStrip (-3*d) (3*d)) :=
      analyticMatrix_entry_differentiableOn (hF q hq) i j
    have hn (z : ℂ) (hz : z ∈ analyticDetStrip (-3*d) (3*d)) : (F q z).det ≠ 0 :=
      norm_ne_zero_iff.mp ((inv_pos.mpr (zero_lt_one.trans_le hU)).trans_le (hb q hq z hz).2).ne'
    obtain ⟨G,_,_,_,C,_,_,_,hLE⟩ := analyticStripDetCover_normalize hγ (F q) (A q) he hn
      (fun z _ => hper q hq z) (hAc q) (fun t => by simpa using hreal q hq t)
    exact ⟨C,hLE (ξ q)⟩
  let L (q : P) : ℝ := if hq : q ∈ Q then analyticDetCoverLyapunov (hC q hq).choose (ξ q : T₂)
    else cocycleLyapunov (B q) (ω q)
  have hLe (q : P) : L q = cocycleLyapunov (B q) (ω q) := by
    by_cases hq : q ∈ Q
    · simpa only [L,dite_eq_left hq] using (hC q hq).choose_spec
    · simp [L,hq]
  have hLce : ContinuousAt L p := by
    have he : L = fun q => cocycleLyapunov (B q) (ω q) := funext hLe
    exact he.symm ▸ hLc
  have he (q : P) : cocycleLyapunov (A q) (ω q) =
      L q + cocycleDetLogMean (A q)/2 := by
    rw [hLe,cocycleLyapunov_avalancheNormalize (A q) (ω q) (hAc q) (hD q),sub_add_cancel]
  have hc' := (continuous_cocycleDetLogMean_compact A hA hD).continuousAt (x := p)
  change ContinuousAt (fun q => cocycleLyapunov (A q) (ω q)) p
  rw [show (fun q => cocycleLyapunov (A q) (ω q)) = (fun q => L q + cocycleDetLogMean (A q)/2) from funext he]
  exact hLce.add (hc'.div_const 2)

#print axioms analytic_nonsingular_continuousAt
end ExtendedHarper
