import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import ExtendedHarper.AmplitudeCofactor
import ExtendedHarper.GuardLeakage
import ExtendedHarper.EffectivePair
import ExtendedHarper.FinitePath
import ExtendedHarper.FiniteMinMax
import ExtendedHarper.WeakEdgesLocal

/-! Alternating-sign conjugation in the physical harmonic guard. -/

noncomputable section
namespace ExtendedHarper
open Filter Finset Asymptotics
open scoped ContDiff Matrix BigOperators Topology ComplexConjugate

private def alternatingUnit (j : ℤ) : ℂ := (-1 : ℂ)^j

private theorem alternating_sq (j : ℤ) :
    alternatingUnit j * alternatingUnit j = 1 := by
  unfold alternatingUnit
  rw [neg_one_zpow_eq_ite]
  split_ifs <;> norm_num

private theorem alternating_sandwich (j : ℤ) (z : ℂ) :
    alternatingUnit j * z * alternatingUnit j = z := by
  rw [mul_comm (alternatingUnit j), mul_assoc, alternating_sq, mul_one]

private theorem alternating_succ (j : ℤ) :
    alternatingUnit (j+1) = -alternatingUnit j := by
  unfold alternatingUnit
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp

private theorem harmonicEntry_neg (α C y s t : ℝ) (R : ℤ) (h : ℕ)
    (u v : ℂ) (i j : ℤ) :
    harmonicEntry α C y (-s) t R h u v i j =
      alternatingUnit i * harmonicEntry α C y s t R h u v i j *
        alternatingUnit j := by
  unfold harmonicEntry
  split_ifs with he hf hb
  · subst j
    have hd : pathDiagonal α C (-s) t R h u v i =
        pathDiagonal α C s t R h u v i := by
      simp [pathDiagonal, reflectedConstant]
    rw [hd, mul_comm (alternatingUnit i), mul_assoc, alternating_sq, mul_one]
  · subst i
    simp only [alternating_succ, Complex.ofReal_neg, neg_mul,
      alternating_sandwich]
  · subst j
    simp only [alternating_succ, Complex.ofReal_neg, neg_mul, map_neg,
      mul_neg, alternating_sandwich]
  · simp

private def altDiagonal {ι : Type*} [DecidableEq ι] (f : ι → ℤ) : Matrix ι ι ℂ :=
  Matrix.diagonal (alternatingUnit ∘ f)

private theorem altDiagonal_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ) :
    altDiagonal f * altDiagonal f = 1 := by
  unfold altDiagonal
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Function.comp_apply, alternating_sq, Matrix.diagonal_one]

private theorem guardDetuning_neg (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (E : ℝ) :
    let S := altDiagonal (fun i : HarmonicInterior h => i.val)
    guardDetuning α C y (-s) t R h u v E =
      S * guardDetuning α C y s t R h u v E * S := by
  intro S
  ext i j
  simp only [S, altDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
    guardDetuning, Matrix.sub_apply, Matrix.scalar_apply, Matrix.of_apply,
    Function.comp_apply, harmonicEntry_neg]
  by_cases he : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    simp only [alternating_sandwich]
  · simp [Matrix.diagonal_apply_ne _ he]

/-- The diagonal equations are even in the hopping parameter at every
point where the original guard is invertible. -/
theorem effectivePair_diagonal_neg (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (E : ℝ) (hU : IsUnit (guardDetuning α C y s t R h u v E)) (i : Fin 2) :
    effectivePair α C y (-s) t R h u v E i i =
      effectivePair α C y s t R h u v E i i := by
  let S := altDiagonal (fun i : HarmonicInterior h => i.val)
  let P := altDiagonal (resonantHarmonic h)
  let A := guardDetuning α C y s t R h u v E
  let O := guardOut α C y s t R h u v
  let I := guardIn α C y s t R h u v
  have hS : S*S = 1 := altDiagonal_sq _
  have he := guardDetuning_neg α C y s t R h u v E
  change guardDetuning α C y (-s) t R h u v E = S*A*S at he
  have hI : guardIn α C y (-s) t R h u v = S*I*P := by
    ext i j
    simp [S,P,I,altDiagonal,guardIn,Matrix.mul_diagonal,Matrix.diagonal_mul,
      harmonicEntry_neg]
  have hO : guardOut α C y (-s) t R h u v = P*O*S := by
    ext i j
    simp [S,P,O,altDiagonal,guardOut,Matrix.mul_diagonal,Matrix.diagonal_mul,
      harmonicEntry_neg]
  have hAi : (S*A*S)⁻¹ = S*A⁻¹*S := by
    apply Matrix.inv_eq_right_inv
    calc
      (S*A*S)*(S*A⁻¹*S) = S*A*(S*S)*A⁻¹*S := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hS, Matrix.mul_one, Matrix.mul_assoc S A A⁻¹,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.mul_one,hS]
  have hc : (P*O*S)*(S*A⁻¹*S)*(S*I*P) = P*(O*A⁻¹*I)*P := by
    calc
      _ = P*O*(S*S)*A⁻¹*(S*S)*I*P := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hS,Matrix.mul_assoc]
  simp only [effectivePair,he,hAi,hO,hI,Matrix.add_apply,Matrix.of_apply,
    harmonicEntry_neg]
  rw [hc]
  simp only [P,altDiagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,Function.comp_apply,
    alternating_sandwich]
  rfl

/-- The middle denominator, and hence the normalized cofactor, is even
before any choice of crossing graph. -/
theorem forwardQuotient_neg (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (E : ℝ) :
    forwardQuotient α C y (-s) t R h u v E =
      forwardQuotient α C y s t R h u v E := by
  let f := guardMiddle h
  let S := altDiagonal (fun i : HarmonicInterior h => i.val)
  let Q := altDiagonal (fun i => (f i).val)
  let A := guardDetuning α C y s t R h u v E
  have hmat : (S*A*S).submatrix f f = Q * A.submatrix f f * Q := by
    ext i j
    simp only [Matrix.submatrix_apply, S, Q, altDiagonal, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Function.comp_apply]
  have hQ : Q*Q = 1 := altDiagonal_sq _
  have hdet := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  unfold forwardQuotient
  rw [← guardMiddle_detuning, ← guardMiddle_detuning,
    guardDetuning_neg]
  change _ / ((S*A*S).submatrix f f).det = _ / (A.submatrix f f).det
  rw [hmat, Matrix.det_mul, Matrix.det_mul,
    mul_comm Q.det (A.submatrix f f).det, mul_assoc, hdet, mul_one]

private theorem parityFreeCrossingComponent_derivative (C k E₀ : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => 2*C*Real.cos (k+q.2)-q.1)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2*C*Real.sin k) • ContinuousLinearMap.snd ℝ ℝ ℝ) (E₀,0) := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have ht : HasDerivAt (fun t : ℝ => k+t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add k
  have hc := (Real.hasDerivAt_cos (k+0)).comp 0 ht |>.const_mul (2*C)
  have hcin : HasFDerivAt (fun t : ℝ => 2*C*Real.cos (k+t))
      (ContinuousLinearMap.toSpanSingleton ℝ (-(2*C*Real.sin k))) 0 := by
    simpa only [Function.comp_apply, add_zero, mul_one, mul_neg] using hc.hasFDerivAt
  have hd : (ContinuousLinearMap.toSpanSingleton ℝ (-(2*C*Real.sin k))).comp Y =
      -((2*C*Real.sin k) • Y) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  have h := (hcin.comp (E₀,0) Y.hasFDerivAt).sub X.hasFDerivAt
  rw [hd] at h
  have hh : -((2*C*Real.sin k) • Y) - X = -X - (2*C*Real.sin k) • Y := by abel
  rw [hh] at h
  exact h

/-- Local uniqueness of the same analytic implicit crossing implies that
its energy and momentum graphs are even germs. -/
theorem actualCrossing_graph_even (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (hh : 0 < h) (u v : ℂ)
    (e t : ℝ → ℝ) (he : e 0 = rowFreeEnergy (Real.pi*α) R h C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) R h u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    ∀ᶠ s in 𝓝 0, e (-s) = e s ∧ t (-s) = t s := by
  let k₀ := harmonicMomentum (Real.pi*α) R h 0
  let k₁ := harmonicMomentum (Real.pi*α) R h h
  let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
  let F := actualCrossingEquations α C y R h u v
  have hcoords (q : ℝ × ℝ) :
      F (0,q) = (2*C*Real.cos (k₀+q.2)-q.1,2*C*Real.cos (k₁+q.2)-q.1) := by
    simp only [F, actualCrossingEquations, effectivePair_diag_at_zero,
      Complex.ofReal_re, pathMomentum, resonantHarmonic]
    norm_num [k₀,k₁]
  have hk : k₁ = -k₀ + (R : ℝ)*(2*Real.pi) := by
    simpa only [sub_zero] using harmonicMomentum_reflect (Real.pi*α) R h 0
  have hsin : Real.sin k₁ = -Real.sin k₀ := by
    rw [hk, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have hcos : Real.cos k₁ = Real.cos k₀ := by
    rw [hk, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hzero : F (0,(E₀,0)) = 0 := by
    rw [hcoords]
    simp [E₀, rowFreeEnergy, k₀, hcos]
  have han : AnalyticAt ℝ F (0,(E₀,0)) := by
    have hE : AnalyticAt ℝ (fun q : CrossingVariables => q.2.1) (0,(E₀,0)) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt _
    have hd (i : Fin 2) := (Complex.reCLM.analyticAt _).comp
      (effectivePair_entry_analyticAt_crossing α hα C y hC R h u v i i)
    exact ((hd 0).sub hE).prod ((hd 1).sub hE)
  have hd : HasFDerivAt (fun q => F (0,q))
      (crossingJacobian (2*C*Real.sin k₀)) (E₀,0) := by
    rw [show (fun q : ℝ × ℝ => F (0,q)) = (fun q =>
        (2*C*Real.cos (k₀+q.2)-q.1,2*C*Real.cos (k₁+q.2)-q.1)) from funext hcoords]
    have hm := (parityFreeCrossingComponent_derivative C k₀ E₀).prodMk
      (parityFreeCrossingComponent_derivative C k₁ E₀)
    have hh : -ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2*C*Real.sin k₁) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        -ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2*C*Real.sin k₀) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro q
      simp [hsin, smul_eq_mul]
    rwa [hh] at hm
  let speed := 2*C*Real.sin k₀
  have hv : speed ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hC)
    (resonanceSin_ne_zero α hα R h hh)
  let r : (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hfd : HasFDerivAt F (fderiv ℝ F (0,(E₀,0))) (0,(E₀,0)) :=
    han.differentiableAt.hasFDerivAt
  have hpart : HasFDerivAt (fun p => F (0,p)) ((fderiv ℝ F (0,(E₀,0))).comp r) (E₀,0) :=
    hfd.comp (E₀,0) r.hasFDerivAt
  have hi : (fderiv ℝ F (0,(E₀,0)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    change ((fderiv ℝ F (0,(E₀,0))).comp r).IsInvertible
    rw [hpart.unique hd]
    exact crossingJacobian_invertible hv
  have hcd : ContDiffAt ℝ ω F (0,(E₀,0)) := han.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let g := hcd.implicitFunction hn hi
  let p (s : ℝ) : CrossingVariables := (s,(e s,t s))
  let q (s : ℝ) : CrossingVariables := (-s,(e s,t s))
  have heT : Tendsto e (𝓝 0) (𝓝 E₀) := by simpa only [he] using heA.continuousAt.tendsto
  have htT : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [ht] using htA.continuousAt.tendsto
  have hp : Tendsto p (𝓝 0) (𝓝 (0,(E₀,0))) :=
    tendsto_id.prodMk_nhds (heT.prodMk_nhds htT)
  have hns : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero,id] using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  have hq : Tendsto q (𝓝 0) (𝓝 (0,(E₀,0))) :=
    hns.prodMk_nhds (heT.prodMk_nhds htT)
  have hg := hcd.eventually_apply_eq_iff_implicitFunction hn hi
  have hu := hp.eventually (guardDetuning_eventually_unit α hα C y hC R h u v)
  have hgP : ∀ᶠ s in 𝓝 0, g s = (e s,t s) := by
    filter_upwards [hp.eventually hg, htuned] with s hgs hs
    apply hgs.mp
    rw [hzero]
    change ((effectivePair α C y s (t s) R h u v (e s) 0 0).re - e s,
      (effectivePair α C y s (t s) R h u v (e s) 1 1).re - e s) = (0,0)
    rw [hs.1, hs.2, Complex.ofReal_re, sub_self]
  have hgQ : ∀ᶠ s in 𝓝 0, g (-s) = (e s,t s) := by
    filter_upwards [hq.eventually hg, htuned, hu] with s hgs hs hus
    apply hgs.mp
    rw [hzero]
    change ((effectivePair α C y (-s) (t s) R h u v (e s) 0 0).re - e s,
      (effectivePair α C y (-s) (t s) R h u v (e s) 1 1).re - e s) = (0,0)
    rw [effectivePair_diagonal_neg α C y s (t s) R h u v (e s) hus 0,
      effectivePair_diagonal_neg α C y s (t s) R h u v (e s) hus 1,
      hs.1, hs.2, Complex.ofReal_re, sub_self]
  filter_upwards [hns.eventually hgP,hgQ] with s hp hq
  exact ⟨congrArg Prod.fst (hp.symm.trans hq),congrArg Prod.snd (hp.symm.trans hq)⟩

theorem forwardQuotient_analyticAt_free (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (u v : ℂ) :
    let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
    AnalyticAt ℝ (fun q : CrossingVariables =>
      forwardQuotient α C y q.1 q.2.2 R h u v q.2.1) (0,(E₀,0)) := by
  let p : CrossingVariables := (0,(rowFreeEnergy (Real.pi*α) R h C 0,0))
  let N (q : CrossingVariables) :=
    ∏ j : Fin h, pathForward α y q.2.2 R h u v (j.val : ℤ)
  let A (q : CrossingVariables) :=
    interiorDetMatrix α C y q.1 q.2.2 R 1 h (h-1) u v (q.2.1 : ℂ)
  have hN : AnalyticAt ℝ N p := by
    refine Finset.analyticAt_fun_prod _ fun j _ => ?_
    have hθ : AnalyticAt ℝ (fun q : CrossingVariables =>
        pathMomentum α R h q.2.2 j.val + Real.pi*α) p := by
      unfold pathMomentum
      exact (analyticAt_const.add
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt p)).add analyticAt_const
    have hphase : AnalyticAt ℝ (fun q : CrossingVariables =>
        Reflection.phase (pathMomentum α R h q.2.2 j.val + Real.pi*α)) p := by
      unfold Reflection.phase
      have he : AnalyticAt ℝ Complex.exp
          ((pathMomentum α R h p.2.2 j.val + Real.pi*α : ℝ) * Complex.I) :=
        (analyticAt_cexp).restrictScalars
      exact AnalyticAt.comp (f := fun q : CrossingVariables =>
        ((pathMomentum α R h q.2.2 j.val + Real.pi*α : ℝ) : ℂ) * Complex.I) he
        (((Complex.ofRealCLM.analyticAt _).comp hθ).mul analyticAt_const)
    unfold pathForward Reflection.markFactor
    exact (analyticAt_const.add (analyticAt_const.mul hphase)).add
      (analyticAt_const.div hphase (Reflection.phase_ne_zero _))
  have hA (i j : Fin (h-1)) : AnalyticAt ℝ (fun q => A q i j) p := by
    let a := guardMiddle h i
    let b := guardMiddle h j
    have he : (fun q => A q i j) = fun q : CrossingVariables =>
        guardDetuning α C y q.1 q.2.2 R h u v q.2.1 a b := by
      funext q
      dsimp only [A]
      rw [← guardMiddle_detuning]
      rfl
    rw [he]
    have hcoe : AnalyticAt ℝ (fun q : CrossingVariables => (q.2.1 : ℂ)) p :=
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt p
    simp only [guardDetuning, Matrix.sub_apply, Matrix.of_apply, Matrix.scalar_apply]
    apply AnalyticAt.sub _ (harmonicEntry_analyticAt α C y R h u v a.val b.val p)
    by_cases hab : a = b
    · simpa only [hab, Matrix.diagonal_apply_eq] using hcoe
    · simpa only [Matrix.diagonal_apply_ne _ hab] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : CrossingVariables => (0 : ℂ)) p)
  have hd : AnalyticAt ℝ (fun q => (A q).det) p := by
    simp only [Matrix.det_apply']
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun i _ => hA (σ i) i)
  exact hN.div hd (forwardQuotient_free_denominator_ne_zero α hα C y hC R h u v)

theorem even_analytic_error {g : ℝ → ℂ} (ha : AnalyticAt ℝ g 0)
    (he : ∀ᶠ s in 𝓝 0, g (-s) = g s) :
    (fun s => g s - g 0) =O[𝓝 0] (fun s : ℝ => ‖s‖^2) := by
  obtain ⟨p,hp⟩ := ha
  let F (s : ℝ) := g s - p.partialSum 2 s
  have hF : F =O[𝓝 0] (fun s : ℝ => ‖s‖^2) := by
    simpa only [zero_add] using hp.isBigO_sub_partialSum_pow 2
  have hns : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero,id] using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  have hFn : (fun s => F (-s)) =O[𝓝 0] (fun s : ℝ => ‖s‖^2) := by
    have h := hF.comp_tendsto hns
    change (fun s => F (-s)) =O[𝓝 0] (fun s : ℝ => ‖-s‖^2) at h
    simpa only [norm_neg] using h
  have hsum := (hF.add hFn).const_mul_left (2 : ℂ)⁻¹
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with s hs
  have hlin : (p 1) (fun _ => -s) = -(p 1) (fun _ => s) := by
    simp
  have hpart (s : ℝ) : p.partialSum 2 s = g 0 + (p 1) (fun _ => s) := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one, hp.coeff_zero]
  simp only [F,hpart,hs,hlin]
  ring

/-- The off-diagonal entry of the effective matrix along the analytic crossing graph is
`s^h A` up to an error of order `s^(h+2)`; the two extra powers come from evenness in
`s`. -/
theorem actualCrossing_signed_amplitude_error (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : C ≠ 0)
    (u v : ℂ) (hs : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    let h := m.natAbs
    let R := 1-n
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in 𝓝 0,
      ‖effectivePair α C y s (t s) R h u v (e s) 1 0 -
        (s : ℂ)^h * (leadingAmplitude α n m C D x y : ℂ)‖ ≤ K * |s|^(h+2) := by
  intro h R
  let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
  let q (s : ℝ) : CrossingVariables := (s,(e s,t s))
  let Q (p : CrossingVariables) :=
    forwardQuotient α C y p.1 p.2.2 R h u v p.2.1
  let g (s : ℝ) := Q (q s)
  have hq₀ : q 0 = (0,(E₀,0)) := by simp [q,he,ht,E₀,R,h]
  have hqA : AnalyticAt ℝ q 0 := (analyticAt_id.prod (heA.prod htA))
  have hQA : AnalyticAt ℝ Q (q 0) := by
    rw [hq₀]
    exact forwardQuotient_analyticAt_free α hα C y hC R h u v
  have hgA : AnalyticAt ℝ g 0 := hQA.comp hqA
  have hgeven : ∀ᶠ s in 𝓝 0, g (-s) = g s := by
    filter_upwards [actualCrossing_graph_even α hα C y hC R h hh u v
      e t he ht heA htA htuned] with s hs
    change forwardQuotient α C y (-s) (t (-s)) R h u v (e (-s)) = _
    rw [hs.1,hs.2,forwardQuotient_neg]
  have hg₀ : g 0 = (leadingAmplitude α n m C D x y : ℂ) := by
    change Q (q 0) = _
    rw [hq₀]
    exact forwardQuotient_free_eq_leadingAmplitude α n m C D x y u v hs hp
  obtain ⟨K,hK,hbound⟩ := isBigO_iff'.mp (even_analytic_error hgA hgeven)
  refine ⟨K,hK.le,?_⟩
  have hqT : Tendsto q (𝓝 0) (𝓝 (0,(E₀,0))) := by
    rw [← hq₀]
    exact hqA.continuousAt
  filter_upwards [hbound, hqT.eventually
    (guardDetuning_eventually_unit α hα C y hC R h u v)] with s hb hu
  rw [effectivePair_forward_eq_power_mul_quotient _ _ _ _ _ _ _ hh _ _ _ hu,
    ← hg₀, ← mul_sub, norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  change |s|^h * ‖g s-g 0‖ ≤ _
  have hb' : ‖g s-g 0‖ ≤ K*|s|^2 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |s|)] using hb
  calc
    _ ≤ |s|^h * (K*|s|^2) := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by rw [pow_add]; ring

end ExtendedHarper
