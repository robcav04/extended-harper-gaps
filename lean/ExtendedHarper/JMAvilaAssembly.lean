import ExtendedHarper.JMRealFormula
import ExtendedHarper.JMRegularActualTests
import ExtendedHarper.JMRegularProjectorDamped
import ExtendedHarper.JMProjectorLimit
import ExtendedHarper.JMSplittingPositiveGrowth
import ExtendedHarper.JMRegularTrace
import ExtendedHarper.RationalFluxApproximation

/-! Avila's criterion assembled for the real-phase formula of Jitomirskaya–Marx: from
uniform harmonic bounds on the damped Fourier tests along rational approximants,
positive regular growth gives an exponential dichotomy
(`jmPositiveRegularDichotomy_actual`); the limit projections and the dichotomy are
constructed below. Used in Theorem 4.1, Step 2. -/
noncomputable section
namespace ExtendedHarper
open Set Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
local notation "T" => PhasePeriod
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- Uniform parameter disks for rational approximants. The time
parameter disk and bound are fixed across approximants and Fourier modes. -/
def JMEventuallyDampedHarmonicTests : Prop :=
  ∀ (r β : ℝ) (_hr : 0 < r), Irrational β →
    ∀ (A : ℂ → TransferMatrix) (hper : Function.Periodic A (T : ℂ)),
      AnalyticOnNhd ℂ A (analyticDetStrip (-r) r) →
      (∀ z ∈ analyticDetStrip (-r) r, (A z).det = 1) →
      ∀ (a b α : ℝ) (j : ℤ), 0 < b → b < a → a < r → |(j : ℝ)| *a < α →
      (∀ y ∈ Icc (-a) a, analyticShiftLyapunov (l := -r) (r := r) A (T*β) y
        (fun z _ => hper z) = α+(j : ℝ)*y) →
      ∀ (p : ℕ → ℤ) (q : ℕ → ℕ), (∀ n, 0 < q n) →
        (∀ n, Int.gcd (q n : ℤ) (p n) = 1) → Tendsto q atTop atTop →
        Tendsto (fun n => rationalFlux (p n) (q n)) atTop (𝓝 β) →
        ∃ w ∈ Ioo 0 b, ∃ R > (0 : ℝ), ∃ M : ℝ,
        ∀ᶠ n in atTop, ∀ y ∈ ({-b,b} : Finset ℝ), ∀ i k (u : ℂ), ‖u‖ = 1 →
          let ξ := T*rationalFlux (p n) (q n)
          let U := jmPeriodicDampedFourierTestGrowth (l := -r) (r := r) A (fun z _ => hper z)
            ξ y w i k u
          InnerProductSpace.HarmonicOnNhd U (Metric.ball 0 (2*R)) ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) R, |U z| ≤ M) ∧
          HasDerivAt (fun t : ℝ => U (t : ℂ))
            (∫ φ, ((jmAnalyticPeriodProjectorSlice (l := -r) (r := r) A
              (fun z _ => hper z) ξ (q n) y φ * jmProjectorDampedFourierTest w i k u φ).trace).re ∂μ₀) 0

private theorem jmAvila_matrix_state_mul (M N : TransferMatrix) (v : ℂ × ℂ) :
    jmMatrixStateOperator (M*N) v =
      jmMatrixStateOperator M (jmMatrixStateOperator N v) := by
  have hv (w : Fin 2 → ℂ) : ![w 0,w 1] = w := by funext i; fin_cases i <;> rfl
  rw [jmMatrixStateOperator_apply, jmMatrixStateOperator_apply N,
    jmMatrixStateOperator_apply M, hv, Matrix.mulVec_mulVec]

private theorem jmAvila_matrix_state_complement (M : TransferMatrix) (v : ℂ × ℂ) :
    jmMatrixStateOperator M v + jmMatrixStateOperator (1-M) v = v := by
  simp only [jmMatrixStateOperator_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

private theorem jmAvila_matrix_rankOne (P : TransferMatrix) (hrank : P.rank = 1) (hid : P*P=P) :
    jmRankOneProjection (jmMatrixStateOperator P) := by
  let F := LinearMap.range P.mulVecLin
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one (R := ℂ) (M := F) hrank
  let v := ((e 1).1 0,(e 1).1 1)
  have hv : ![v.1,v.2] = (e 1).1 := by funext i; fin_cases i <;> rfl
  have hne : v ≠ 0 := by
    intro he
    have hz : e 1 = 0 := by
      apply Subtype.ext
      rw [← hv,he]
      funext i
      fin_cases i <;> rfl
    exact one_ne_zero (e.injective (hz.trans e.map_zero.symm))
  obtain ⟨a,ha⟩ := (e 1).2
  have hfix : jmMatrixStateOperator P v = v := by
    rw [jmMatrixStateOperator_apply, hv, ← ha]
    change ((P *ᵥ (P *ᵥ a)) 0,(P *ᵥ (P *ᵥ a)) 1) = _
    rw [Matrix.mulVec_mulVec,hid]
    change ((P.mulVecLin a) 0,(P.mulVecLin a) 1) = v
    rw [ha]
  let s : ℂ := ((‖v‖ : ℝ) : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  let w := s⁻¹ • v
  refine ⟨w,?_,?_,?_⟩
  · rw [show w = s⁻¹ • v from rfl,norm_smul,norm_inv]
    simp only [s, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  · simp [w,hfix]
  · intro z
    let z' : F := ⟨P *ᵥ ![z.1,z.2],⟨![z.1,z.2],rfl⟩⟩
    obtain ⟨c,hc⟩ := e.surjective z'
    have hh : e c = c • e 1 := by rw [← e.map_smul]; simp
    have hx := congrArg Subtype.val (hc.symm.trans hh)
    refine ⟨c*s,?_⟩
    rw [jmMatrixStateOperator_apply]
    change (z'.1 0,z'.1 1) = _
    rw [hx]
    change c • v = (c*s) • (s⁻¹ • v)
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hs,mul_one]

private theorem jmAvila_trace_eq_shift (A : ℂ → TransferMatrix) (p : ℤ) (q : ℕ) (z : ℂ) :
    jmAnalyticPeriodTrace A p q z = (analyticShiftProduct A (T*rationalFlux p q) q z).trace := by
  unfold jmAnalyticPeriodTrace
  congr 1
  generalize T*rationalFlux p q = ω
  induction q with
  | zero => rfl
  | succ q ih => rw [analyticDetOrbitProduct, analyticShiftProduct, ih]

private theorem jmAvila_dichotomy_of_eventual_tests
    {r β b w R M : ℝ} (hr : 0 < r) (hβ : Irrational β)
    (hw : w ∈ Ioo 0 b) (hbr : b < r) (hR : 0 < R)
    (A : ℂ → TransferMatrix) (hper : Function.Periodic A (T : ℂ))
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip (-r) r))
    (hdet : ∀ z ∈ analyticDetStrip (-r) r, (A z).det = 1)
    (hL : 0 < analyticShiftLyapunov (l := -r) (r := r) A (T*β) 0 (fun z _ => hper z))
    (p : ℕ → ℤ) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (hflux : Tendsto (fun n => rationalFlux (p n) (q n)) atTop (𝓝 β))
    (hsep : ∀ᶠ n in atTop, ∀ z : ℂ, |z.im| ≤ b →
      2 < ‖(analyticShiftProduct A (T*rationalFlux (p n) (q n)) (q n) z).trace‖)
    (htests : ∀ᶠ n in atTop, ∀ y ∈ ({-b,b} : Finset ℝ), ∀ i k (u : ℂ), ‖u‖ = 1 →
        let ξ := T*rationalFlux (p n) (q n)
        let U := jmPeriodicDampedFourierTestGrowth (l := -r) (r := r) A (fun z _ => hper z)
          ξ y w i k u
        InnerProductSpace.HarmonicOnNhd U (Metric.ball 0 (2*R)) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) R, |U z| ≤ M) ∧
        HasDerivAt (fun t : ℝ => U (t : ℂ))
          (∫ φ, ((jmAnalyticPeriodProjectorSlice (l := -r) (r := r) A
            (fun z _ => hper z) ξ (q n) y φ * jmProjectorDampedFourierTest w i k u φ).trace).re ∂μ₀) 0)
    (φ : ℝ) :
    Nonempty (JMStepDichotomy (fun (n : ℤ) (v : ℂ × ℂ) =>
      let t := A ((φ+(n : ℝ)*(T*β) : ℝ) : ℂ) *ᵥ ![v.1,v.2]
      (t 0,t 1))) := by
  have hb : 0 < b := hw.1.trans hw.2
  let d := (b-w)/2
  have hd : 0 < d := by dsimp [d]; linarith [hw.2]
  have hdb : d < b-w := by dsimp [d]; linarith [hw.2]
  have hdb' : d < b := by linarith [hw.1]
  let cp := Real.exp (2*M)/R
  let s := Real.exp (-((b-w)-d))
  let K := (1+(cp+2*cp*s/(1-s))) *
    ∑ i : Fin 2, ∑ j : Fin 2, ‖Matrix.single i j (1 : ℂ)‖
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hsep.and htests)
  let n' (n : ℕ) := n+N
  let Q (n : ℕ) := q (n' n)
  let ξ (n : ℕ) := T*rationalFlux (p (n' n)) (Q n)
  let ω (n : ℕ) : 𝕋 := (ξ n : 𝕋)
  let P (n : ℕ) := jmAnalyticPeriodProjector A (ξ n) (Q n)
  have hse (n : ℕ) := (hN (n' n) (by dsimp [n']; omega)).1
  have ht (n : ℕ) := (hN (n' n) (by dsimp [n']; omega)).2
  let hp (z : ℂ) (_ : z ∈ analyticDetStrip (-r) r) := hper z
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith,hr⟩
  let Ac := analyticShiftCircleTransfer A 0 hzero hp
  have hAc : Continuous Ac := analyticShiftCircleTransfer_continuous hA hzero hp
  have hdc (x : 𝕋) : (Ac x).det = 1 := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [show Ac (t : 𝕋) = A (t : ℂ) by simp [Ac,analyticShiftCircleTransfer_repr]]
    exact hdet _ (by simp [analyticDetStrip,hr])
  have hwper (n : ℕ) : Q n • ω n = 0 := by
    have he : ω n = longitudinalRotation (rationalFlux (p (n' n)) (Q n)) 1 := by
      simp [ω,ξ,longitudinalRotation,PhasePeriod]
    rw [he]
    exact rationalRotation_period _ _ (hq (n' n))
  have htr (n : ℕ) (x : 𝕋) : 2 < ‖(jacobiCocycleProduct Ac (ω n) (Q n) x).trace‖ := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [show jacobiCocycleProduct Ac (ω n) (Q n) (t : 𝕋) = analyticShiftProduct A (ξ n) (Q n) (t : ℂ) by
      simpa [Ac,ω] using analyticShiftProduct_repr hp (ξ n) hzero (Q n) t]
    exact hse n _ (by simpa using hb.le)
  have hhol (n : ℕ) : DifferentiableOn ℂ (P n) (analyticDetStrip (-d) d) := by
    intro z hz
    have hz' : |z.im| ≤ b := by
      obtain ⟨hl,hu⟩ := hz
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hzr : z ∈ analyticDetStrip (-r) r :=
      ⟨by linarith [(abs_le.mp hz').1],by linarith [(abs_le.mp hz').2]⟩
    exact (jm_expanding_projector_differentiableAt
      ((analyticShiftProduct_analytic hA (ξ n) (Q n)) z hzr).differentiableAt
      (hse n z hz')).differentiableWithinAt
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ analyticDetStrip (-d) d) : ‖P n z‖ ≤ K := by
    have hz' : |z.im| ≤ d := abs_le.mpr ⟨hz.1.le,hz.2.le⟩
    exact jm_analytic_period_projector_uniform_from_damped_harmonic_tests hd.le hw.1.le hdb
      (by linarith) hbr hR A hA hper hdet (ξ n) (Q n) (hse n) (ht n) z hz'
  have hK : 0 ≤ K := (norm_nonneg _).trans (hbound 0 0 (by simp [analyticDetStrip,hd]))
  have hreal (n : ℕ) (t : ℝ) :
      P n (t : ℂ) = jmPeriodExpandingProjector Ac (ω n) (Q n) (t : 𝕋) := by
    unfold P jmAnalyticPeriodProjector jmPeriodExpandingProjector
    rw [show jacobiCocycleProduct Ac (ω n) (Q n) (t : 𝕋) = analyticShiftProduct A (ξ n) (Q n) (t : ℂ) by
      simpa [Ac,ω] using analyticShiftProduct_repr hp (ξ n) hzero (Q n) t]
  have hn' : Tendsto n' atTop atTop :=
    tendsto_atTop.mpr fun m => eventually_atTop.mpr ⟨m,fun n hn => by dsimp [n']; omega⟩
  have hω : Tendsto ω atTop (𝓝 ((T*β : ℝ) : 𝕋)) :=
    ((AddCircle.continuous_mk' T : Continuous (fun x : ℝ => (x : 𝕋))).continuousAt.tendsto).comp ((hflux.comp hn').const_mul T)
  obtain ⟨G,σ,hσ,hlim,hG⟩ := jm_periodProjector_limit (fun _ => Ac) Ac ω
    ((T*β : ℝ) : 𝕋) Q hwper (fun _ => hdc) htr P d K hd hK hhol hbound hreal
    (fun _ => tendsto_const_nhds) hω
  let G₁ : 𝕋 → JMStateOperator := fun x => jmMatrixStateOperator (G x)
  let G₂ : 𝕋 → JMStateOperator := fun x => jmMatrixStateOperator (1-G x)
  have hc₁ : Continuous G₁ := jmMatrixStateOperator_continuous.comp G.continuous
  have hc₂ : Continuous G₂ := jmMatrixStateOperator_continuous.comp (continuous_const.sub G.continuous)
  have hg₁ (x : 𝕋) : jmRankOneProjection (G₁ x) := jmAvila_matrix_rankOne _ (hG x).2.2.2.1 (hG x).2.1
  have hg₂ (x : 𝕋) : jmRankOneProjection (G₂ x) := jmAvila_matrix_rankOne _ (hG x).2.2.2.2.1 (hG x).2.2.1
  have hi₁ (x : 𝕋) (v : ℂ × ℂ) :
      G₁ (x+((T*β : ℝ) : 𝕋)) (jmMatrixStateOperator (Ac x) v) =
        jmMatrixStateOperator (Ac x) (G₁ x v) := by
    change jmMatrixStateOperator _ (jmMatrixStateOperator _ v) =
      jmMatrixStateOperator _ (jmMatrixStateOperator _ v)
    rw [← jmAvila_matrix_state_mul, ← jmAvila_matrix_state_mul, (hG x).2.2.2.2.2.1]
  have hi₂ (x : 𝕋) (v : ℂ × ℂ) :
      G₂ (x+((T*β : ℝ) : 𝕋)) (jmMatrixStateOperator (Ac x) v) =
        jmMatrixStateOperator (Ac x) (G₂ x v) := by
    change jmMatrixStateOperator _ (jmMatrixStateOperator _ v) =
      jmMatrixStateOperator _ (jmMatrixStateOperator _ v)
    rw [← jmAvila_matrix_state_mul, ← jmAvila_matrix_state_mul, (hG x).2.2.2.2.2.2]
  have hpos : 0 < cocycleLyapunov Ac ((T*β : ℝ) : 𝕋) := by
    simpa only [cocycleLyapunov,analyticShiftLyapunov,dite_eq_left hzero,Ac] using hL
  have hb' : Irrational ((T*β)/T) := by
    rwa [show T*β/T = β by field_simp [phasePeriod_pos.out.ne']]
  have D := jmStepDichotomy_of_positive_cocycleLyapunov (T*β) hb' (φ : 𝕋) Ac hAc hdc
    G₁ G₂ hc₁ hc₂ hg₁ hg₂ hi₁ hi₂ (fun x v => jmAvila_matrix_state_complement (G x) v) hpos
  have horbit (n : ℤ) : (φ : 𝕋)+n • ((T*β : ℝ) : 𝕋) = ((φ+(n : ℝ)*(T*β) : ℝ) : 𝕋) := by
    rw [AddCircle.coe_add, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  have hstep : (fun n : ℤ => (jmMatrixStateOperator (Ac ((φ : 𝕋)+n • ((T*β : ℝ) : 𝕋))) :
      (ℂ × ℂ) → ℂ × ℂ)) =
      (fun (n : ℤ) (v : ℂ × ℂ) => let t := A ((φ+(n : ℝ)*(T*β) : ℝ) : ℂ) *ᵥ ![v.1,v.2]; (t 0,t 1)) := by
    funext n v
    have hOrb : Ac ((φ : 𝕋)+n • ((T*β : ℝ) : 𝕋)) = A ((φ+(n : ℝ)*(T*β) : ℝ) : ℂ) := by
      rw [horbit]
      simp only [Ac,analyticShiftCircleTransfer_repr,Complex.ofReal_zero,zero_mul,add_zero]
    rw [jmMatrixStateOperator_apply, hOrb]
  exact ⟨hstep ▸ D⟩

private theorem jmAvila_analytic_periodic_entry_bound {l r a : ℝ} (ha : 0 ≤ a)
    (hla : l < -a) (har : a < r) {A : ℂ → TransferMatrix}
    (hA : ContinuousOn A (analyticDetStrip l r))
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z) :
    ∃ B : ℝ, ∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ B := by
  let K := Icc (0 : ℝ) PhasePeriod ×ℂ Icc (-a) a
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKsub : K ⊆ analyticDetStrip l r := by
    intro z hz
    obtain ⟨_, h₁, h₂⟩ := Complex.mem_reProdIm.mp hz
    exact ⟨hla.trans_le h₁,h₂.trans_lt har⟩
  have hKne : K.Nonempty := ⟨0, by simp [K, Complex.mem_reProdIm, phasePeriod_pos.out.le, ha]⟩
  obtain ⟨M,hM,hMmax⟩ := hK.exists_isMaxOn hKne (hA.mono hKsub).norm
  refine ⟨‖A M‖, ?_⟩
  intro z hz i j
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  let t : Ioc (0 : ℝ) (0+PhasePeriod) := AddCircle.equivIoc PhasePeriod 0 (z.re : PhaseCircle)
  let w : ℂ := ((t : ℝ) : ℂ)+(z.im : ℂ)*Complex.I
  have ht : (t : ℝ) ∈ Ioc (0 : ℝ) PhasePeriod := by simpa only [zero_add] using t.property
  have hw : w ∈ K := by
    rw [Complex.mem_reProdIm]
    exact ⟨by simpa [w, Complex.mul_re] using ⟨ht.1.le, ht.2⟩,
      by simpa [w, Complex.mul_im] using abs_le.mp hz⟩
  have hzi : z.im ∈ Ioo l r :=
    ⟨hla.trans_le (abs_le.mp hz).1, (abs_le.mp hz).2.trans_lt har⟩
  let B := analyticShiftCircleTransfer A z.im hzi hper
  have he := congrArg B (AddCircle.coe_equivIoc (p := PhasePeriod) (a := 0)
    (y := (z.re : PhaseCircle)))
  have hz' : (z.re : ℂ)+(z.im : ℂ)*Complex.I = z := by apply Complex.ext <;> simp
  have hAz : A w = A z := by
    simpa only [B, analyticShiftCircleTransfer_repr, w, t, hz'] using he
  exact (matrix_l2_entry_le _ _ _).trans (hAz ▸ (show ‖A w‖ ≤ ‖A M‖ from hMmax hw))

private theorem jmAvila_make_periodic {r : ℝ} (A : ℂ → TransferMatrix)
    (hper : ∀ z ∈ analyticDetStrip (-r) r, A (z+(T : ℂ)) = A z)
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip (-r) r)) :
    ∃ B : ℂ → TransferMatrix, Function.Periodic B (T : ℂ) ∧
      AnalyticOnNhd ℂ B (analyticDetStrip (-r) r) ∧
      ∀ z ∈ analyticDetStrip (-r) r, A z = B z := by
  classical
  let S := analyticDetStrip (-r) r
  let B (z : ℂ) := if z ∈ S then A z else 0
  have hS : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have he (z : ℂ) (hz : z ∈ S) : A z = B z := by simp [B,hz]
  refine ⟨B,?_,hA.congr hS he,he⟩
  intro z
  have hz' : z+(T : ℂ) ∈ S ↔ z ∈ S := by simp [S,analyticDetStrip]
  by_cases hz : z ∈ S
  · rw [← he z hz, ← he _ (hz'.2 hz)]
    exact hper z hz
  · change (if z+(T : ℂ) ∈ S then _ else _) = (if z ∈ S then _ else _)
    rw [ite_eq_right hz, ite_eq_right (mt hz'.1 hz)]

private theorem jmAvila_shift_eq_on_strip {r ξ y : ℝ} {A B : ℂ → TransferMatrix}
    (hp : ∀ z ∈ analyticDetStrip (-r) r, A (z+(T : ℂ)) = A z)
    (hP : ∀ z ∈ analyticDetStrip (-r) r, B (z+(T : ℂ)) = B z)
    (he : ∀ z ∈ analyticDetStrip (-r) r, A z = B z) (hy : y ∈ Ioo (-r) r) :
    analyticShiftLyapunov A ξ y hp = analyticShiftLyapunov B ξ y hP := by
  have hC : analyticShiftCircleTransfer A y hy hp = analyticShiftCircleTransfer B y hy hP := by
    funext φ
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [analyticShiftCircleTransfer_repr, analyticShiftCircleTransfer_repr]
    exact he _ (by simpa [analyticDetStrip,Complex.mul_im] using hy)
  simp only [analyticShiftLyapunov,dite_eq_left hy,hC]

set_option maxHeartbeats 800000 in
/-- The rational approximation, finite trace separation, damped
uniform Fourier bounds and positive-growth projector limit give the
positive regular analytic SL(2) criterion. -/
theorem jmPositiveRegularDichotomy_of_eventualHarmonicTests
    (htest : JMEventuallyDampedHarmonicTests) : JMPositiveRegularDichotomy := by
  intro r β hr hβ A hp hA hdet hL hreg φ
  obtain ⟨B,hper,hB,hAB⟩ := jmAvila_make_periodic A hp hA
  let hbp (z : ℂ) (_ : z ∈ analyticDetStrip (-r) r) := hper z
  let f := fun y => analyticShiftLyapunov B (T*β) y hbp
  have hr₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith,hr⟩
  have hdet' (z : ℂ) (hz : z ∈ analyticDetStrip (-r) r) : (B z).det = 1 := by
    rw [← hAB z hz]
    exact hdet z hz
  have hL' : 0 < f 0 := hL.trans_eq (jmAvila_shift_eq_on_strip hp hbp hAB hr₀)
  obtain ⟨v,c,hav⟩ := hreg
  have hf : f =ᶠ[𝓝 0] fun y => v*y+c := by
    filter_upwards [hav,Ioo_mem_nhds hr₀.1 hr₀.2] with y hy hys
    exact (jmAvila_shift_eq_on_strip hp hbp hAB hys).symm.trans hy
  obtain ⟨j,hj⟩ := jm_analytic_sl2_integer_acceleration_at B hB hbp hdet' hβ hr₀
  have hdv : HasDerivAt (fun y : ℝ => v*y+c) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).add_const c
  have hdf := hdv.congr_of_eventuallyEq hf
  have hdJ : derivWithin f (Ioi (0 : ℝ)) 0 = v :=
    hdf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hv : v = (j : ℝ) := hdJ.symm.trans hj
  have hc : f 0 = c := by simpa using hf.eq_of_nhds
  obtain ⟨δ,hδ,hfδ⟩ := Metric.eventually_nhds_iff.mp hf
  let a : ℝ := min (r/2) (min (δ/2) (f 0/(2*(|(j : ℝ)|+1))))
  have ha : 0 < a := lt_min (half_pos hr) (lt_min (half_pos hδ) (div_pos hL' (by positivity)))
  have har : a < r := (min_le_left _ _).trans_lt (by linarith)
  have had : a < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have haL : |(j : ℝ)| *a < f 0 := by
    have hh : a ≤ f 0/(2*(|(j : ℝ)|+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (show 0 < 2*(|(j : ℝ)|+1) by positivity)).mp hh
    nlinarith
  let b := a/2
  let b' := (b+a)/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b < b' := by dsimp [b',b]; linarith
  have hb'a : b' < a := by dsimp [b',b]; linarith
  have haff (y : ℝ) (hy : y ∈ Icc (-a) a) : f y = f 0+(j : ℝ)*y := by
    have hy' : dist y 0 < δ := by rw [Real.dist_eq,sub_zero]; exact (abs_le.mpr hy).trans_lt had
    rw [hfδ hy',hv,hc]
    ring
  obtain ⟨p,q,hq,hred,hqtop,hflux⟩ := irrational_has_reduced_rationalFlux_sequence β hβ
  obtain ⟨w,hw,R,hR,M,hT⟩ := htest r β hr hβ B hper hB hdet' a b (f 0) j hb
    (hb'.trans hb'a) har haL haff p q hq hred hqtop hflux
  obtain ⟨K,hK⟩ := jmAvila_analytic_periodic_entry_bound ha.le
    (by linarith) har hB.continuousOn hbp
  have hsep0 := jm_regular_sl2_rationalPeriodTrace_separation
    (l := -r) (r := r) (a := a) (b := b') (d := b)
    (by linarith) har hb'a hb.le hb' B hB hper hdet' hK hβ (f 0) j
    ((mul_le_mul_of_nonneg_left (hb'.trans hb'a).le (abs_nonneg _)).trans_lt haL)
    (fun y hy => haff y (by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with h|h|h <;> subst y <;> constructor <;> linarith))
    p q hq hred hqtop hflux
  have hsep : ∀ᶠ n in atTop, ∀ z : ℂ, |z.im| ≤ b →
      2 < ‖(analyticShiftProduct B (T*rationalFlux (p n) (q n)) (q n) z).trace‖ := by
    filter_upwards [hsep0] with n hn z hz
    have hz' : (z.re : ℂ)+(z.im : ℂ)*Complex.I = z := by apply Complex.ext <;> simp
    simpa only [hz',jmAvila_trace_eq_shift] using (hn z.re z.im hz).1
  obtain ⟨D⟩ := jmAvila_dichotomy_of_eventual_tests hr hβ hw
    ((hb'.trans hb'a).trans har) hR B hper hB hdet' hL' p q hq hflux hsep hT φ
  have hstep : (fun (n : ℤ) (v : ℂ × ℂ) =>
      let t := B ((φ+(n : ℝ)*(T*β) : ℝ) : ℂ) *ᵥ ![v.1,v.2]; (t 0,t 1)) =
      (fun (n : ℤ) (v : ℂ × ℂ) =>
      let t := A ((φ+(n : ℝ)*(T*β) : ℝ) : ℂ) *ᵥ ![v.1,v.2]; (t 0,t 1)) := by
    funext n v
    rw [← hAB _ (by simp [analyticDetStrip,hr])]
  exact ⟨hstep ▸ D⟩

theorem jmPositiveRegularDichotomy_actual : JMPositiveRegularDichotomy :=
  jmPositiveRegularDichotomy_of_eventualHarmonicTests
    jmEventuallyDampedHarmonicTests_actual

end ExtendedHarper
