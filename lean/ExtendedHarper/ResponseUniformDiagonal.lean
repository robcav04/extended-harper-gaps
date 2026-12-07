import ExtendedHarper.ResponseUniformWaves
import ExtendedHarper.ResponseWeakSeed
import ExtendedHarper.ResponseComplexBranch
import ExtendedHarper.ResponseGapResolvent
import ExtendedHarper.ResponseSourceProfile

/-! Uniform diagonal Green profile from the lifted waves and the
exact normalized splice, on the same graph as the weak edges. -/

noncomputable section
namespace ExtendedHarper

open Set Filter Topology
open scoped Matrix ComplexConjugate ContDiff
local notation "𝕋" => AddCircle PhasePeriod

private theorem responseFreeCrossing_derivative (C k E₀ : ℝ) :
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

theorem responseCrossing_graph_unique (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (hh : 0 < h) (u v : ℂ)
    (e t : ℝ → ℝ) (he : e 0 = rowFreeEnergy (Real.pi*α) R h C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) R h u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ))
    (e' t' : ℝ → ℝ) (he' : e' 0 = rowFreeEnergy (Real.pi*α) R h C 0) (ht' : t' 0 = 0)
    (heA' : AnalyticAt ℝ e' 0) (htA' : AnalyticAt ℝ t' 0)
    (htuned' : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t' s) R h u v (e' s)
      B 0 0 = (e' s : ℂ) ∧ B 1 1 = (e' s : ℂ)) :
    ∀ᶠ s in 𝓝 0, e s = e' s ∧ t s = t' s := by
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
    have hm := (responseFreeCrossing_derivative C k₀ E₀).prodMk
      (responseFreeCrossing_derivative C k₁ E₀)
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
  have hlocal := hcd.eventually_apply_eq_iff_implicitFunction hn hi
  have solve (e t : ℝ → ℝ) (he : e 0 = E₀) (ht : t 0 = 0)
      (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
      (hfix : ∀ᶠ s in 𝓝 0,
        let B := effectivePair α C y s (t s) R h u v (e s)
        B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
      ∀ᶠ s in 𝓝 0, g s = (e s,t s) := by
    let p (s : ℝ) : CrossingVariables := (s,(e s,t s))
    have heT : Tendsto e (𝓝 0) (𝓝 E₀) := by simpa only [he] using heA.continuousAt.tendsto
    have htT : Tendsto t (𝓝 0) (𝓝 0) := by simpa only [ht] using htA.continuousAt.tendsto
    have hp : Tendsto p (𝓝 0) (𝓝 (0,(E₀,0))) :=
      tendsto_id.prodMk_nhds (heT.prodMk_nhds htT)
    filter_upwards [hp.eventually hlocal,hfix] with s hs hf
    apply hs.mp
    rw [hzero]
    change ((effectivePair α C y s (t s) R h u v (e s) 0 0).re - e s,
      (effectivePair α C y s (t s) R h u v (e s) 1 1).re - e s) = (0,0)
    rw [hf.1,hf.2,Complex.ofReal_re,sub_self]
  filter_upwards [solve e t he ht heA htA htuned, solve e' t' he' ht' heA' htA' htuned'] with s hs hs'
  exact ⟨congrArg Prod.fst (hs.symm.trans hs'),congrArg Prod.snd (hs.symm.trans hs')⟩

private theorem response_group_identity (C k : ℝ) :
    (C : ℂ)*(Reflection.phase k-Reflection.phase (-k)) =
      Complex.I*((2*C*Real.sin k : ℝ) : ℂ) := by
  unfold Reflection.phase
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem response_bond_error (α C s φ : ℝ) (u v : ℂ) (j : ℤ)
    (hC : 0 < C) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    ‖bondAt α C s φ u v j-(C : ℂ)‖ ≤
      (‖u‖*‖v‖/C+‖u‖+‖v‖)*s := by
  let ζ := Reflection.phase (φ+(2*(j : ℝ)+1)*Real.pi*α)
  have hz : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  unfold bondAt reflectedBond reflectedConstant
  change ‖(C : ℂ)+(s : ℂ)^2*u*conj v/(C : ℂ)+(s : ℂ)*u*ζ+
    (s : ℂ)*conj v*conj ζ-(C : ℂ)‖ ≤ _
  rw [show (C : ℂ)+(s : ℂ)^2*u*conj v/(C : ℂ)+(s : ℂ)*u*ζ+
    (s : ℂ)*conj v*conj ζ-(C : ℂ) =
    ((s : ℂ)^2*u*conj v/(C : ℂ)+(s : ℂ)*u*ζ)+(s : ℂ)*conj v*conj ζ by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_conj,hz,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,abs_of_nonneg hs]
  have hsq : s^2 ≤ s := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
  calc
    _ ≤ s*‖u‖*‖v‖/C+s*‖u‖+s*‖v‖ := by gcongr
    _ = _ := by ring

private theorem response_carrier_bound (k : ℝ) (ρ r : ℂ) (j : ℤ) {U : ℝ}
    (hρ : ‖ρ‖ = 1) (hr : ‖r‖ ≤ 2*U) :
    ‖responseCarrier k ρ r j‖ ≤ 1+2*U := by
  unfold responseCarrier
  apply (norm_add_le _ _).trans
  simp only [norm_mul,hρ,one_mul,phase_norm,mul_one]
  exact add_le_add le_rfl hr

private theorem response_unweight {w c p : ℂ} (hc : c ≠ 0) {η : ℝ}
    (h : ‖w/c-p‖ ≤ η) : ‖w-c*p‖ ≤ ‖c‖*η := by
  have he : w-c*p = c*(w/c-p) := by field_simp
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

private theorem response_wave_tail {W : ℤ → ℂ} {T : ℂ} {b M P s : ℝ} {j : ℤ}
    (hT : ‖complexCarrier T j‖ = exponentialTail b j)
    {p : ℂ} (hp : ‖p‖ ≤ M)
    (hW : ‖W j / complexCarrier T j-p‖ ≤ P*s) :
    ‖W j‖ ≤ (M+P*s)*exponentialTail b j := by
  have hn : complexCarrier T j ≠ 0 := Complex.exp_ne_zero _
  have h := response_unweight hn hW
  rw [hT] at h
  calc
    _ = ‖(W j-complexCarrier T j*p)+complexCarrier T j*p‖ := by rw [sub_add_cancel]
    _ ≤ ‖W j-complexCarrier T j*p‖+‖complexCarrier T j*p‖ := norm_add_le _ _
    _ ≤ exponentialTail b j*(P*s)+exponentialTail b j*M := by
      exact add_le_add h (by rw [norm_mul,hT]; exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
    _ = _ := by ring

private theorem response_wave_central {W : ℤ → ℂ} {T : ℂ} {M P B s : ℝ}
    (hs : 0 ≤ s) (hP : 0 ≤ P) (hB : 0 ≤ B) (_hM : 0 ≤ M) (hT : ‖T‖ ≤ B*s)
    (hsB : B*s ≤ 1) {j : ℤ} (hj : j = 0 ∨ j = 1)
    {p : ℂ} (hp : ‖p‖ ≤ M) (h : ‖W j / complexCarrier T j-p‖ ≤ P*s) :
    ‖W j-p‖ ≤ (3*P+2*B*M)*s := by
  have hclose : ‖complexCarrier T j-1‖ ≤ 2*B*s := by
    rcases hj with rfl | rfl
    · simp only [complexCarrier, Int.cast_zero, mul_zero, Complex.exp_zero, sub_self, norm_zero]
      positivity
    · have ht : ‖T*Complex.I‖ ≤ 1 := by simpa using hT.trans hsB
      have hx := Complex.norm_exp_sub_one_le ht
      simpa [complexCarrier, mul_assoc] using
        hx.trans (by rw [norm_mul,Complex.norm_I,mul_one]; linarith only [hT])
  have hsize : ‖complexCarrier T j‖ ≤ 3 := by
    have hh := norm_add_le (complexCarrier T j-1) 1
    rw [sub_add_cancel,norm_one] at hh
    linarith only [hh,hclose,hsB]
  have hu := response_unweight (Complex.exp_ne_zero _) h
  calc
    _ = ‖(W j-complexCarrier T j*p)+(complexCarrier T j-1)*p‖ := by congr 1; ring
    _ ≤ ‖W j-complexCarrier T j*p‖+‖(complexCarrier T j-1)*p‖ := norm_add_le _ _
    _ ≤ 3*(P*s)+(2*B*s)*M := by
      exact add_le_add (hu.trans (mul_le_mul_of_nonneg_right hsize (mul_nonneg hP hs)))
        (by rw [norm_mul]; exact mul_le_mul hclose hp (norm_nonneg _) (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- Uniform complex diagonal response on any fixed interior rectangle,
for the weak crossing graph and with the signed physical phase. -/
theorem response_uniform_diagonal_rectangle_from_waves_and_resolvent
    {commonOffset : Bool}
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (u v : ℂ) (huv : u+v = (x : ℂ))
    (hprod : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ))
    (a b : ℝ) (ha : 0 ≤ a) (ha₁ : a < 1) (hb : 0 ≤ b)
    (hwaves : ResponseUniformWaveEstimates α C D x y n m u v e t (1+a+b) commonOffset)
    (W₀ : ℝ) (hW₀ : 0 ≤ W₀)
    (hResolved : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (X : ℂ), |X.re| ≤ a → |X.im| ≤ b → ∀ φ : ℝ,
      let A := leadingAmplitude α n m C D x y
      let μ := |A| * s^m.natAbs
      let z := (e s : ℂ)+(μ : ℂ)*X
      let J := reflectedRow α C D x y s φ u v
      z ∉ spectrum ℂ J ∧ ‖resolvent J z‖ ≤ W₀/μ) :
    ∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (X : ℂ), |X.re| ≤ a → |X.im| ≤ b → ∀ φ : ℝ,
      let A := leadingAmplitude α n m C D x y
      let z := (e s : ℂ)+((|A| *s^m.natAbs : ℝ) : ℂ)*X
      let J := reflectedRow α C D x y s φ u v
      z ∉ spectrum ℂ J ∧
        ‖resolvent J z rowOrigin 0 -
          (-(X+((A/ |A| : ℝ) : ℂ)*(Real.cos ((m : ℝ)*φ) : ℂ)) /
            ((responseVelocity α C n m : ℂ)*responseBranch X))‖ ≤ K*s := by
  let h := m.natAbs
  let R := 1-n
  let k := Real.pi*(1-((n : ℝ)+(m : ℝ)*α))
  let vel := 2*C*Real.sin k
  let A := leadingAmplitude α n m C D x y
  let ε := A/ |A|
  let U := 1+a+b
  let Y₀ := Real.sqrt (1-a^2)
  have hA₀ : 0 < |A| := abs_pos.mpr hA
  have hv : 0 < vel := (responseActual_order_speed α C n m hC hh hN₀ hN₁).1
  have hvel : responseVelocity α C n m = vel := by
    obtain ⟨_,ip,im,hd,_,hp,hm⟩ := responseActual_order_speed α C n m hC hh hN₀ hN₁
    have hk : 0 ≤ Real.sin k := (pos_of_mul_pos_right hv (by positivity : 0 ≤ 2*C)).le
    unfold responseVelocity
    change 2*C*|Real.sin (harmonicMomentum (Real.pi*α) (1-n) m.natAbs 0)| = vel
    fin_cases ip <;> fin_cases im
    · exact (hd rfl).elim
    · change Real.sin (harmonicMomentum (Real.pi*α) (1-n) m.natAbs 0) = Real.sin k at hp
      rw [hp,abs_of_nonneg hk]
    · change Real.sin (harmonicMomentum (Real.pi*α) (1-n) m.natAbs 0) = -Real.sin k at hm
      rw [hm,abs_neg,abs_of_nonneg hk]
    · exact (hd rfl).elim
  have hY₀ : 0 < Y₀ := Real.sqrt_pos.mpr (by nlinarith only [ha,ha₁,mul_pos (sub_pos.mpr ha₁) (show 0 < 1+a by positivity)])
  have hε₁ : |ε| = 1 := by dsimp [ε]; rw [abs_div, abs_abs, div_self hA₀.ne']
  have hε₂ : ε^2 = 1 := by rw [← sq_abs, hε₁, one_pow]
  have hεC : (ε : ℂ)^2 = 1 := by exact_mod_cast hε₂
  have hεN : ‖(ε : ℂ)‖ = 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact hε₁
  obtain ⟨Qt,hQt,hquad⟩ := actualCrossing_graph_quadratic α hα C y hC.ne' R h hh
    u v e t he ht heA htA htuned
  obtain ⟨P,K,hP,hK,hW⟩ := hwaves
  let B := Qt+|A| *U/vel
  let D₀ := ‖u‖*‖v‖/C+‖u‖+‖v‖
  let M₀ := 1+2*U
  let D₁ := 3*P+2*B*M₀
  let D₂ := D₀+D₁+K+1
  let M := C+M₀+P+D₁
  let Q := 6*M^2+M
  let f₀ := vel*Y₀
  let c := Y₀/vel
  let K₀ := K/ |A|
  let Ksplice := ((M^2/f₀)*(M*K₀/f₀)+W₀*(M*K₀/f₀)^2)*(1+1/c)
  let Kprofile := (2*M/f₀+M^2/f₀^2)*(Q+1)*D₂
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hf₀ : 0 < f₀ := mul_pos hv hY₀
  have hc : 0 < c := div_pos hY₀ hv
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hsmall {d q : ℝ} (hd : 0 < d) : ∀ᶠ s in 𝓝[>] (0 : ℝ), q*s ≤ d := by
    have ht : Tendsto (fun s : ℝ => q*s) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero,id] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul q
    exact (ht.eventually (eventually_le_nhds hd)).filter_mono nhdsWithin_le_nhds
  have hsP : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hs1 := hsmall (q := 1) (d := 1) (by norm_num)
  have hsB := hsmall (q := B) (d := 1) (by norm_num)
  have hsQ := hsmall (q := Q*D₂) hf₀
  have hsμ := hsmall (q := |A|) (d := 1) (by norm_num)
  refine ⟨Ksplice+Kprofile,by dsimp [Ksplice,Kprofile]; positivity,?_⟩
  filter_upwards [hsP,hs1,hsB,hsQ,hsμ,hquad.filter_mono nhdsWithin_le_nhds,hW,hResolved] with
    s hs hs₁ hsB hsQ hsμ hqt hw hsResolved X hX hXi φ
  rw [one_mul] at hs₁
  let μ := |A| *s^h
  have hsPow (d : ℕ) (hd : 0 < d) : s^d ≤ s := by
    simpa only [pow_one] using (pow_le_pow_of_le_one hs.le hs₁ (show 1 ≤ d by omega))
  have hμ : 0 < μ := mul_pos hA₀ (pow_pos hs _)
  have hμ₁ : μ ≤ 1 := (mul_le_mul_of_nonneg_left (hsPow h hh) hA₀.le).trans hsμ
  let Y := responseBranch X
  let z := (e s : ℂ)+(μ : ℂ)*X
  let J := reflectedRow α C D x y s φ u v
  let β := bondAt α C s φ u v
  let V := fun j => (eastwardSiteEnergy α (restoringHops C D x y s) (φ : 𝕋) j : ℂ)
  let ρ := Reflection.phase ((m : ℝ)*φ)
  obtain ⟨hXY,_,hYr,hXn,hYn⟩ := responseBranch_rectangle X ha ha₁ hb hX hXi
  have hY : Y₀ ≤ ‖Y‖ := hYr.trans (Complex.re_le_norm _)
  have hXU : ‖X‖ ≤ U := hXn.trans (by dsimp [U]; linarith only)
  obtain ⟨ip,im,_,_,hw⟩ := hw
  let T (σ : Bool) := responseOffset (t s) μ vel Y σ
  let r (σ : Bool) := responseRatio X Y (ε : ℂ) σ
  let W (σ : Bool) (j : ℤ) :=
    harmonicWave (Real.pi*α) R h (T σ) j
      (responseLiftCoefficients (Real.pi*α) C s y φ R h u v (if commonOffset then (t s : ℂ) else T σ) z (r σ) ip im)
  have hWave (σ : Bool) (j : ℤ) :
      ‖W σ j / complexCarrier (T σ) j - responseCarrier k ρ (r σ) j‖ ≤ P*s ∧
      ‖waveDefect β V z (W σ) j / complexCarrier (T σ) j‖ ≤ K*s^(h+1) :=
    hw X Y φ σ hXU hYn hXY j
  have hρ : ‖ρ‖ = 1 := phase_norm _
  have hr (σ : Bool) : ‖r σ‖ ≤ 2*U := by
    cases σ
    · change ‖(ε : ℂ)*(X-Complex.I*Y)‖ ≤ _
      rw [norm_mul,hεN,one_mul]
      have hn := norm_sub_le X (Complex.I*Y)
      rw [norm_mul,Complex.norm_I,one_mul] at hn
      exact hn.trans (by linarith only [hXU,hYn])
    · change ‖(ε : ℂ)*(X+Complex.I*Y)‖ ≤ _
      rw [norm_mul,hεN,one_mul]
      have hn := norm_add_le X (Complex.I*Y)
      rw [norm_mul,Complex.norm_I,one_mul] at hn
      exact hn.trans (by linarith only [hXU,hYn])
  have hcar (σ : Bool) (j : ℤ) : ‖responseCarrier k ρ (r σ) j‖ ≤ M₀ :=
    response_carrier_bound _ _ _ _ hρ (hr σ)
  have htBound : |t s| ≤ Qt*s := by
    exact (by simpa only [abs_of_pos hs] using hqt.2 : |t s| ≤ Qt*s^2).trans
      (mul_le_mul_of_nonneg_left (hsPow 2 (by decide)) hQt)
  have hshift :
      ‖Complex.I*(μ : ℂ)*Y/(vel : ℂ)‖ ≤ (|A| *U/vel)*s := by
    rw [norm_div,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hμ,abs_of_pos hv]
    have hpμ : μ ≤ |A| *s := mul_le_mul_of_nonneg_left (hsPow h hh) hA₀.le
    calc
      _ ≤ (|A| *s*U)/vel :=
        div_le_div_of_nonneg_right (mul_le_mul hpμ hYn (norm_nonneg _) (by positivity)) hv.le
      _ = _ := by ring
  have hT (σ : Bool) : ‖T σ‖ ≤ B*s := by
    have hbound : ‖(t s : ℂ)‖ + ‖Complex.I*(μ : ℂ)*Y/(vel : ℂ)‖ ≤ B*s := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (add_le_add htBound hshift).trans_eq (by dsimp [B]; ring)
    cases σ
    · exact (norm_sub_le _ _).trans hbound
    · exact (norm_add_le _ _).trans hbound
  have hcent (σ : Bool) (j : ℤ) (hj : j=0 ∨ j=1) :
      ‖W σ j-responseCarrier k ρ (r σ) j‖ ≤ D₁*s :=
    response_wave_central hs.le hP hB hM₀ (hT σ) hsB hj (hcar σ j) (hWave σ j).1
  have hcentD (σ : Bool) (j : ℤ) (hj : j=0 ∨ j=1) :
      ‖W σ j-responseCarrier k ρ (r σ) j‖ ≤ D₂*s :=
    (hcent σ j hj).trans (mul_le_mul_of_nonneg_right (by dsimp [D₂]; linarith only [hD₀,hD₁,hK]) hs.le)
  have hWN (σ : Bool) (j : ℤ) (hj : j=0 ∨ j=1) : ‖W σ j‖ ≤ M := by
    have htri := norm_add_le (W σ j-responseCarrier k ρ (r σ) j)
      (responseCarrier k ρ (r σ) j)
    rw [sub_add_cancel] at htri
    have hc := mul_le_of_le_one_right hD₁ hs₁
    dsimp [M]
    linarith only [htri,hcent σ j hj,hcar σ j,hc,hP,hC]
  have hsourceRes : ‖waveDefect β V z (W false) 0‖ ≤ D₂*s := by
    have hh' := (hWave false 0).2
    simp only [complexCarrier,Int.cast_zero,mul_zero,Complex.exp_zero,div_one] at hh'
    exact hh'.trans ((mul_le_mul_of_nonneg_left (hsPow (h+1) (by omega)) hK).trans
      (mul_le_mul_of_nonneg_right (by dsimp [D₂]; linarith only [hD₀,hD₁,hK]) hs.le))
  have hβ : ‖β 0-(C : ℂ)‖ ≤ D₂*s := (response_bond_error α C s φ u v 0 hC hs.le hs₁).trans
    (mul_le_mul_of_nonneg_right (by dsimp [D₂]; linarith only [hD₀,hD₁,hK]) hs.le)
  have hMC : ‖(C : ℂ)‖ ≤ M := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
    dsimp [M]
    linarith only [hM₀,hP,hD₁]
  have hm₀ : M₀ ≤ M := by dsimp [M]; linarith only [hC,hP,hD₁]
  have hsmallQ : (6*M^2+M)*(D₂*s) ≤ vel*Y₀ := by
    have hq := hsQ
    dsimp [Q,f₀] at hq
    simpa only [mul_assoc] using hq
  let F := waveDefect β V z (splicedWave (W false) (W true)) 0
  have hp := response_splice_source_profile β V (W false) (W true) z (C : ℂ)
    (Reflection.phase k) (Reflection.phase (-k)) X Y (ε : ℂ) m φ hv hY₀ hY hM
    (mul_nonneg hD₂ hs.le) hXY hεC (response_group_identity C k) hMC hβ
    (hWN false 0 (.inl rfl)) (hWN false 1 (.inr rfl))
    (hWN true 0 (.inl rfl)) (hWN true 1 (.inr rfl)) hsourceRes hsmallQ
  have hA₁ (σ : Bool) (j : ℤ) : ‖responseCarrier k ρ (r σ) j‖ ≤ M :=
    (hcar σ j).trans hm₀
  have hprofile : f₀ ≤ ‖F‖ ∧
      ‖splicedWave (W false) (W true) 0/F -
        (-(X+(ε : ℂ)*(Real.cos ((m : ℝ)*φ) : ℂ))/((vel : ℂ)*Y))‖ ≤ Kprofile*s := by
    have h := hp
      (by simpa [responseCarrier,ρ,Reflection.phase,r,responseRatio] using hA₁ true 0)
      (by simpa [responseCarrier,ρ,Reflection.phase,r,responseRatio] using hA₁ false 0)
      (by simpa [responseCarrier,ρ,Reflection.phase,r,responseRatio,neg_mul] using hA₁ true 1)
      (by simpa [responseCarrier,ρ,Reflection.phase,r,responseRatio,neg_mul] using hA₁ false 1)
      (by simpa [responseCarrier,ρ,Reflection.phase,r,responseRatio] using hcentD true 0 (.inl rfl))
      (by simpa [responseCarrier,ρ,Reflection.phase,r,responseRatio] using hcentD false 0 (.inl rfl))
      (by simpa [responseCarrier,ρ,Reflection.phase,r,responseRatio,neg_mul] using hcentD true 1 (.inr rfl))
      (by simpa [responseCarrier,ρ,Reflection.phase,r,responseRatio,neg_mul] using hcentD false 1 (.inr rfl))
    exact ⟨h.2.1,by simpa only [Kprofile,Q,mul_assoc] using h.2.2.2⟩
  have hRes : z ∉ spectrum ℂ J ∧ ‖resolvent J z‖ ≤ W₀/μ :=
    hsResolved X hX hXi φ
  let d := μ*Y.re/vel
  have hd : c*μ ≤ d := by
    dsimp [c,d]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYr hμ.le) hv.le).trans_eq'
    ring
  have hTailL (j : ℤ) (hj : j ≤ 0) : ‖complexCarrier (T false) j‖ = exponentialTail d j := by
    simpa only [T,responseOffset,mul_comm Complex.I (μ : ℂ)] using
      (complexCarrier_halflines (t s) μ vel Y j).1 hj
  have hTailR (j : ℤ) (hj : 0 ≤ j) : ‖complexCarrier (T true) j‖ = exponentialTail d j := by
    simpa only [T,responseOffset,mul_comm Complex.I (μ : ℂ)] using
      (complexCarrier_halflines (t s) μ vel Y j).2 hj
  have hPM : M₀+P*s ≤ M := by
    have hP' := mul_le_of_le_one_right hP hs₁
    dsimp [M]
    linarith only [hP',hC,hD₁]
  have hLeft (j : ℤ) (hj : j ≤ 0) : ‖W false j‖ ≤ M*exponentialTail d j :=
    (response_wave_tail (hTailL j hj) (hcar false j) (hWave false j).1).trans
      (mul_le_mul_of_nonneg_right hPM (Real.exp_pos _).le)
  have hRight (j : ℤ) (hj : 0 ≤ j) : ‖W true j‖ ≤ M*exponentialTail d j :=
    (response_wave_tail (hTailR j hj) (hcar true j) (hWave true j).1).trans
      (mul_le_mul_of_nonneg_right hPM (Real.exp_pos _).le)
  let η := K*s^(h+1)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hηK : η ≤ K₀*s*μ := by
    dsimp [η,K₀,μ]
    rw [pow_succ]
    exact le_of_eq (by field_simp [hA₀.ne'])
  have hdLeft (j : ℤ) (hj : j < 0) : ‖waveDefect β V z (W false) j‖ ≤ η*exponentialTail d j := by
    exact (div_le_iff₀ (show 0 < exponentialTail d j from Real.exp_pos _)).mp (by
      simpa only [norm_div,hTailL j hj.le,η] using (hWave false j).2)
  have hdRight (j : ℤ) (hj : 0 < j) : ‖waveDefect β V z (W true) j‖ ≤ η*exponentialTail d j :=
    (div_le_iff₀ (show 0 < exponentialTail d j from Real.exp_pos _)).mp (by simpa only [norm_div,hTailR j hj.le,η] using (hWave true j).2)
  have herr := responseSplice_source_error
    (reflectedRow_selfAdjoint α C D x y s φ u v) β V (W false) (W true) z F
    hμ hμ₁ hs.le hs₁ hM hc hd hf₀ hprofile.1 hη hK₀ hηK hW₀ hRes.1 hRes.2
    (reflectedRow_apply α C D x y s φ u v) hLeft hRight hdLeft hdRight rfl
  have herr' : ‖resolvent J z rowOrigin 0-splicedWave (W false) (W true) 0/F‖ ≤ Ksplice*s :=
    herr
  refine ⟨hRes.1,?_⟩
  rw [hvel]
  let f := splicedWave (W false) (W true) 0/F
  let g := -(X+(ε : ℂ)*(Real.cos ((m : ℝ)*φ) : ℂ))/((vel : ℂ)*Y)
  change ‖resolvent J z rowOrigin 0-g‖ ≤ _
  calc
    _ = ‖(resolvent J z rowOrigin 0-f)+(f-g)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖resolvent J z rowOrigin 0-f‖ + ‖f-g‖ := norm_add_le _ _
    _ ≤ Ksplice*s+Kprofile*s := add_le_add herr' hprofile.2
    _ = _ := by rw [add_mul]

end ExtendedHarper
