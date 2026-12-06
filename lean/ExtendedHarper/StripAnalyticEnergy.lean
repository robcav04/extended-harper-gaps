import ExtendedHarper.StripFourierEstimate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Smooth logarithmic energies of nonzero holomorphic Hilbert-valued
functions. Cauchy–Schwarz gives subharmonicity without a distributional
regularity assumption. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set
open scoped InnerProductSpace
set_option maxHeartbeats 1400000

structure StripComplexJet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : ℝ) (S : Set ℝ) (F : ℝ × ℝ → E) where
  F₁ : ℝ × ℝ → E
  F₂ : ℝ × ℝ → E
  continuous_F : ContinuousOn F (stripRectangle T S)
  continuous_F₁ : ContinuousOn F₁ (stripRectangle T S)
  continuous_F₂ : ContinuousOn F₂ (stripRectangle T S)
  has_X : ∀ x ∈ Icc 0 T, ∀ y ∈ S, HasDerivAt (fun t => F (t,y)) (F₁ (x,y)) x
  has_Y : ∀ x ∈ Icc 0 T, ∀ y ∈ S, HasDerivAt (fun t => F (x,t)) (Complex.I • F₁ (x,y)) y
  has_XX : ∀ x ∈ Icc 0 T, ∀ y ∈ S, HasDerivAt (fun t => F₁ (t,y)) (F₂ (x,y)) x
  has_XY : ∀ x ∈ Icc 0 T, ∀ y ∈ S, HasDerivAt (fun t => F₁ (x,t)) (Complex.I • F₂ (x,y)) y
  seam_F : ∀ y ∈ S, F (T,y) = F (0,y)
  seam_F₁ : ∀ y ∈ S, F₁ (T,y) = F₁ (0,y)

private theorem hasDerivAt_realInner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f g : ℝ → E} {f' g' : E} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun z => (⟪f z,g z⟫_ℂ).re)
      ((⟪f t,g'⟫_ℂ).re+(⟪f',g t⟫_ℂ).re) t := by
  let := InnerProductSpace.rclikeToReal ℂ E
  exact hf.inner ℝ hg

private theorem hasDerivAt_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun z => ‖f z‖^2) (2 * (⟪f t,f'⟫_ℂ).re) t := by
  let := InnerProductSpace.rclikeToReal ℂ E
  exact hf.norm_sq

private theorem hasDerivAt_smulI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun z => Complex.I • f z) (Complex.I • f') t := by
  exact hf.const_smul Complex.I

private theorem two_realInner_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) :
    (2*(⟪x,y⟫_ℂ).re)^2+(2*(⟪x,Complex.I • y⟫_ℂ).re)^2 = 4*‖⟪x,y⟫_ℂ‖^2 := by
  let z := ⟪x,y⟫_ℂ
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  have hy : (⟪x,Complex.I • y⟫_ℂ).re = -z.im := by
    rw [inner_smul_right]
    simp [Complex.mul_re,z]
  change (2*z.re)^2+(2*(⟪x,Complex.I • y⟫_ℂ).re)^2 = 4*‖z‖^2
  rw [hy]
  nlinarith only [hs]

private theorem inner_second_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y z : E) :
    2*((⟪x,z⟫_ℂ).re+(⟪y,y⟫_ℂ).re) +
        2*((⟪x,Complex.I • (Complex.I • z)⟫_ℂ).re+(⟪Complex.I • y,Complex.I • y⟫_ℂ).re)
      = 4*‖y‖^2 := by
  have hI : Complex.I • (Complex.I • z) = -z := by
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  have hn (v : E) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [hI,inner_neg_right,Complex.neg_re,hn,hn]
  rw [norm_smul,Complex.norm_I,one_mul]
  ring

private theorem hasDerivAt_logEnergy_second {e e₁ e₂ : ℝ → ℝ} {t : ℝ}
    (h : HasDerivAt e (e₁ t) t) (h₁ : HasDerivAt e₁ (e₂ t) t) (he : e t ≠ 0) :
    HasDerivAt (fun x => e₁ x/e x) (e₂ t/e t - (e₁ t)^2/(e t)^2) t := by
  convert h₁.div h he using 1
  field_simp [he]

/-- The logarithm of the squared norm of a nonzero complex Hilbert jet,
together with its actual pure derivatives and pointwise nonnegative Laplacian. -/
theorem smoothStrip_log_sq_norm_exact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ℝ} {S : Set ℝ} {F : ℝ × ℝ → E} (hF : StripComplexJet E T S F)
    (hn : ∀ p ∈ stripRectangle T S, F p ≠ 0) :
    ∃ jet : SmoothStrip T S (fun p => Real.log (‖F p‖^2)),
      ∀ p ∈ stripRectangle T S, jet.dxx p+jet.dyy p =
        (4*(‖F p‖^2*‖hF.F₁ p‖^2-‖⟪F p,hF.F₁ p⟫_ℂ‖^2))/((‖F p‖^2)^2) := by
  let e (p : ℝ × ℝ) := ‖F p‖^2
  let X (p : ℝ × ℝ) := 2 * (⟪F p,hF.F₁ p⟫_ℂ).re
  let Y (p : ℝ × ℝ) := 2 * (⟪F p,Complex.I • hF.F₁ p⟫_ℂ).re
  let XX (p : ℝ × ℝ) := 2*((⟪F p,hF.F₂ p⟫_ℂ).re+(⟪hF.F₁ p,hF.F₁ p⟫_ℂ).re)
  let YY (p : ℝ × ℝ) :=
    2*((⟪F p,Complex.I • (Complex.I • hF.F₂ p)⟫_ℂ).re+
       (⟪Complex.I • hF.F₁ p, Complex.I • hF.F₁ p⟫_ℂ).re)
  let R := stripRectangle T S
  have he (p : ℝ × ℝ) (hp : p ∈ R) : 0 < e p := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hn p hp))
  have ce : ContinuousOn e R := hF.continuous_F.norm.pow 2
  have hI {G : ℝ × ℝ → E} (h : ContinuousOn G R) :
      ContinuousOn (fun p => Complex.I • G p) R :=
    continuousOn_const.smul h
  have hinner {G H : ℝ × ℝ → E} (hG : ContinuousOn G R) (hH : ContinuousOn H R) :
      ContinuousOn (fun p => (⟪G p,H p⟫_ℂ).re) R :=
    Complex.continuous_re.comp_continuousOn (hG.inner hH)
  have cX : ContinuousOn X R := continuousOn_const.mul (hinner hF.continuous_F hF.continuous_F₁)
  have cY : ContinuousOn Y R := continuousOn_const.mul (hinner hF.continuous_F (hI hF.continuous_F₁))
  have cXX : ContinuousOn XX R := continuousOn_const.mul
    ((hinner hF.continuous_F hF.continuous_F₂).add (hinner hF.continuous_F₁ hF.continuous_F₁))
  have cYY : ContinuousOn YY R := continuousOn_const.mul
    ((hinner hF.continuous_F (hI (hI hF.continuous_F₂))).add
      (hinner (hI hF.continuous_F₁) (hI hF.continuous_F₁)))
  have hX (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ S) :
      HasDerivAt (fun t => e (t,y)) (X (x,y)) x :=
    hasDerivAt_energy (hF.has_X x hx y hy)
  have hY (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ S) :
      HasDerivAt (fun t => e (x,t)) (Y (x,y)) y :=
    hasDerivAt_energy (hF.has_Y x hx y hy)
  have hXX (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ S) :
      HasDerivAt (fun t => X (t,y)) (XX (x,y)) x :=
    (hasDerivAt_realInner (hF.has_X x hx y hy) (hF.has_XX x hx y hy)).const_mul 2
  have hYY (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ S) :
      HasDerivAt (fun t => Y (x,t)) (YY (x,y)) y :=
    (hasDerivAt_realInner (hF.has_Y x hx y hy)
      (hasDerivAt_smulI (hF.has_XY x hx y hy))).const_mul 2
  refine ⟨{
    dx := fun p => X p/e p
    dy := fun p => Y p/e p
    dxx := fun p => XX p/e p-(X p)^2/(e p)^2
    dyy := fun p => YY p/e p-(Y p)^2/(e p)^2
    f_cont := ce.log (fun p hp => (he p hp).ne')
    dx_cont := cX.div ce (fun p hp => (he p hp).ne')
    dy_cont := cY.div ce (fun p hp => (he p hp).ne')
    dxx_cont := (cXX.div ce (fun p hp => (he p hp).ne')).sub
      ((cX.pow 2).div (ce.pow 2) (fun p hp => pow_ne_zero _ (he p hp).ne'))
    dyy_cont := (cYY.div ce (fun p hp => (he p hp).ne')).sub
      ((cY.pow 2).div (ce.pow 2) (fun p hp => pow_ne_zero _ (he p hp).ne'))
    has_dx := ?_
    has_dy := ?_
    has_dxx := fun x hx y hy => hasDerivAt_logEnergy_second (e := fun t => e (t,y)) (e₁ := fun t => X (t,y))
      (e₂ := fun t => XX (t,y)) (t := x) (hX x hx y hy)
      (hXX x hx y hy) (he (x,y) ⟨hx,hy⟩).ne'
    has_dyy := fun x hx y hy => hasDerivAt_logEnergy_second (e := fun t => e (x,t)) (e₁ := fun t => Y (x,t))
      (e₂ := fun t => YY (x,t)) (t := y) (hY x hx y hy)
      (hYY x hx y hy) (he (x,y) ⟨hx,hy⟩).ne'
    seam_f := ?_
    seam_dx := ?_
  },?_⟩
  · intro x hx y hy
    exact (hX x hx y hy).log (he (x,y) ⟨hx,hy⟩).ne'
  · intro x hx y hy
    exact (hY x hx y hy).log (he (x,y) ⟨hx,hy⟩).ne'
  · intro y hy
    rw [hF.seam_F y hy]
  · intro y hy
    simp only [X,e,hF.seam_F y hy,hF.seam_F₁ y hy]
  · intro p hp
    change XX p/e p-(X p)^2/(e p)^2 + (YY p/e p-(Y p)^2/(e p)^2) = _
    rw [show XX p/e p-(X p)^2/(e p)^2 + (YY p/e p-(Y p)^2/(e p)^2) =
        ((XX p+YY p)*e p-((X p)^2+(Y p)^2))/(e p)^2 by
      field_simp [(he p hp).ne']; ring]
    rw [show XX p+YY p = 4*‖hF.F₁ p‖^2 from inner_second_sum (F p) (hF.F₁ p) (hF.F₂ p),
      show (X p)^2+(Y p)^2 = 4*‖⟪F p,hF.F₁ p⟫_ℂ‖^2 from two_realInner_sq_eq (F p) (hF.F₁ p)]
    dsimp only [e]
    ring

theorem smoothStrip_log_sq_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : ℝ} {S : Set ℝ} {F : ℝ × ℝ → E} (hF : StripComplexJet E T S F)
    (hn : ∀ p ∈ stripRectangle T S, F p ≠ 0) :
    ∃ jet : SmoothStrip T S (fun p => Real.log (‖F p‖^2)),
      ∀ p ∈ stripRectangle T S, 0 ≤ jet.dxx p+jet.dyy p := by
  obtain ⟨j,hj⟩ := smoothStrip_log_sq_norm_exact hF hn
  exact ⟨j,fun p hp => by
    rw [hj p hp]
    have hle : ‖⟪F p,hF.F₁ p⟫_ℂ‖^2 ≤ ‖F p‖^2 * ‖hF.F₁ p‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (sq_nonneg _)⟩

theorem smoothStrip_log_sq_abs_harmonic
    {T : ℝ} {S : Set ℝ} {F : ℝ × ℝ → ℂ} (hF : StripComplexJet ℂ T S F)
    (hn : ∀ p ∈ stripRectangle T S, F p ≠ 0) :
    ∃ jet : SmoothStrip T S (fun p => Real.log (‖F p‖^2)),
      ∀ p ∈ stripRectangle T S, jet.dxx p+jet.dyy p = 0 := by
  obtain ⟨j,hj⟩ := smoothStrip_log_sq_norm_exact hF hn
  exact ⟨j,fun p hp => by
    rw [hj p hp,RCLike.inner_apply, norm_mul,RCLike.norm_conj,mul_pow]
    simp [mul_comm]⟩

#print axioms smoothStrip_log_sq_norm
#print axioms smoothStrip_log_sq_abs_harmonic

private theorem hasDerivAt_complex_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {t : ℝ} {a c : ℂ} {v : E}
    (hF : HasDerivAt F v (a+(t : ℂ)*c)) :
    HasDerivAt (fun x : ℝ => F (a+(x : ℂ)*c)) (c • v) t := by
  have hh : HasDerivAt (fun x : ℝ => a+(x : ℂ)*c) c t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c).const_add a
  exact hF.scomp t hh

def entire_rectangular_complexJet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T γ : ℝ} (S : Set ℝ) {F : ℂ → E}
    (hF : AnalyticOnNhd ℂ F univ) (hP : ∀ z : ℂ, F (z+(T : ℂ)) = F z) :
    StripComplexJet E T S (fun p => F ((p.1 : ℂ)+((p.2+γ : ℝ) : ℂ)*Complex.I)) := by
  let ζ (p : ℝ × ℝ) := (p.1 : ℂ)+((p.2+γ : ℝ) : ℂ)*Complex.I
  have hc : Continuous ζ := by unfold ζ; fun_prop
  have hA : ∀ t : ℂ, HasDerivAt F (deriv F t) t := fun t =>
    (hF t (mem_univ _)).differentiableAt.hasDerivAt
  have hA' : ∀ t : ℂ, HasDerivAt (deriv F) (deriv (deriv F) t) t := fun t =>
    (hF.deriv t (mem_univ _)).differentiableAt.hasDerivAt
  have hx {G : ℂ → E} {v : E} (x y : ℝ) (hG : HasDerivAt G v (ζ (x,y))) :
      HasDerivAt (fun t => G (ζ (t,y))) v x := by
    have hh : HasDerivAt G v (((y+γ : ℝ) : ℂ)*Complex.I+(x : ℂ)*1) := by
      simpa [ζ,add_comm] using hG
    simpa [ζ,add_comm] using hasDerivAt_complex_line hh
  have hy {G : ℂ → E} {v : E} (x y : ℝ) (hG : HasDerivAt G v (ζ (x,y))) :
      HasDerivAt (fun t => G (ζ (x,t))) (Complex.I • v) y := by
    have hh : ∀ t : ℝ, ζ (x,t) = (x : ℂ)+(γ : ℂ)*Complex.I+(t : ℂ)*Complex.I := by
      intro t
      simp [ζ,Complex.ofReal_add]
      ring
    rw [hh y] at hG
    simpa only [hh] using hasDerivAt_complex_line hG
  have hdP (t : ℂ) : deriv F (t+(T : ℂ)) = deriv F t := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g : ℂ → E => deriv g t) (funext hP)
  have hZ (y : ℝ) : ζ (T,y) = ζ (0,y)+(T : ℂ) := by
    simp [ζ,add_comm]
  exact {
    F₁ := fun p => deriv F (ζ p)
    F₂ := fun p => deriv (deriv F) (ζ p)
    continuous_F := ((continuousOn_univ.mp hF.continuousOn).comp hc).continuousOn
    continuous_F₁ := ((continuousOn_univ.mp hF.deriv.continuousOn).comp hc).continuousOn
    continuous_F₂ := ((continuousOn_univ.mp hF.deriv.deriv.continuousOn).comp hc).continuousOn
    has_X := fun x _ y _ => hx x y (hA (ζ (x,y)))
    has_XX := fun x _ y _ => hx x y (hA' (ζ (x,y)))
    has_Y := fun x _ y _ => hy x y (hA (ζ (x,y)))
    has_XY := fun x _ y _ => hy x y (hA' (ζ (x,y)))
    seam_F := fun y _ => by change F (ζ (T,y)) = F (ζ (0,y)); rw [hZ,hP]
    seam_F₁ := fun y _ => by rw [hZ,hdP]
  }

#print axioms entire_rectangular_complexJet

def SmoothStrip.linear_comb {T : ℝ} {S : Set ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : SmoothStrip T S f) (hg : SmoothStrip T S g) (a b : ℝ) :
    SmoothStrip T S (fun p => a*f p+b*g p) where
  dx p := a*hf.dx p+b*hg.dx p
  dy p := a*hf.dy p+b*hg.dy p
  dxx p := a*hf.dxx p+b*hg.dxx p
  dyy p := a*hf.dyy p+b*hg.dyy p
  f_cont := (continuousOn_const.mul hf.f_cont).add (continuousOn_const.mul hg.f_cont)
  dx_cont := (continuousOn_const.mul hf.dx_cont).add (continuousOn_const.mul hg.dx_cont)
  dy_cont := (continuousOn_const.mul hf.dy_cont).add (continuousOn_const.mul hg.dy_cont)
  dxx_cont := (continuousOn_const.mul hf.dxx_cont).add (continuousOn_const.mul hg.dxx_cont)
  dyy_cont := (continuousOn_const.mul hf.dyy_cont).add (continuousOn_const.mul hg.dyy_cont)
  has_dx x hx y hy := ((hf.has_dx x hx y hy).const_mul a).add ((hg.has_dx x hx y hy).const_mul b)
  has_dy x hx y hy := ((hf.has_dy x hx y hy).const_mul a).add ((hg.has_dy x hx y hy).const_mul b)
  has_dxx x hx y hy := ((hf.has_dxx x hx y hy).const_mul a).add ((hg.has_dxx x hx y hy).const_mul b)
  has_dyy x hx y hy := ((hf.has_dyy x hx y hy).const_mul a).add ((hg.has_dyy x hx y hy).const_mul b)
  seam_f y hy := by rw [hf.seam_f y hy,hg.seam_f y hy]
  seam_dx y hy := by rw [hf.seam_dx y hy,hg.seam_dx y hy]

theorem entire_normalized_log_energy_fourier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {γ d M α β : ℝ} (hd : 0 < d) (hα : 0 ≤ α) {S : Set ℝ} (hS : IsOpen S)
    (hsub : Icc (-2*d) (2*d) ⊆ S) {F : ℂ → E} {D : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hD : AnalyticOnNhd ℂ D univ)
    (hpF : ∀ z : ℂ, F (z+((2*Real.pi : ℝ) : ℂ)) = F z)
    (hpD : ∀ z : ℂ, D (z+((2*Real.pi : ℝ) : ℂ)) = D z)
    (hnF : ∀ z : ℂ, z.im-γ ∈ S → F z ≠ 0)
    (hnD : ∀ z : ℂ, z.im-γ ∈ S → D z ≠ 0)
    (hM : ∀ z : ℂ, z.im-γ ∈ Icc (-2*d) (2*d) →
      |α*Real.log (‖F z‖^2)+β*Real.log (‖D z‖^2)| ≤ M)
    (n : ℤ) (hn : n ≠ 0) :
    ‖fourierCoeffOn Real.two_pi_pos (fun x =>
      ((α*Real.log (‖F ((x : ℂ)+(γ : ℂ)*Complex.I)‖^2) +
        β*Real.log (‖D ((x : ℂ)+(γ : ℂ)*Complex.I)‖^2) : ℝ) : ℂ)) n‖ ≤
      6*M/((n.natAbs : ℝ)*d) := by
  let ϕ (p : ℝ × ℝ) := (p.1 : ℂ)+((p.2+γ : ℝ) : ℂ)*Complex.I
  have hm (p : ℝ × ℝ) : (ϕ p).im-γ = p.2 := by simp [ϕ,Complex.mul_im]
  let JF := entire_rectangular_complexJet (T := 2*Real.pi) (γ := γ) S hF hpF
  let JD := entire_rectangular_complexJet (T := 2*Real.pi) (γ := γ) S hD hpD
  obtain ⟨JF',hF'⟩ := smoothStrip_log_sq_norm JF (fun p hp => hnF (ϕ p) (by rw [hm]; exact hp.2))
  obtain ⟨JD',hD'⟩ := smoothStrip_log_sq_abs_harmonic JD (fun p hp => hnD (ϕ p) (by rw [hm]; exact hp.2))
  let J := JF'.linear_comb JD' α β
  have hLap (p : ℝ × ℝ) (hp : p ∈ stripRectangle (2*Real.pi) (Icc (-2*d) (2*d))) :
      0 ≤ J.dxx p+J.dyy p := by
    have hpos := hF' p (show p ∈ stripRectangle (2*Real.pi) S from ⟨hp.1,hsub hp.2⟩)
    have hzero := hD' p (show p ∈ stripRectangle (2*Real.pi) S from ⟨hp.1,hsub hp.2⟩)
    change 0 ≤ α*JF'.dxx p+β*JD'.dxx p + (α*JF'.dyy p+β*JD'.dyy p)
    calc
      0 ≤ α*(JF'.dxx p+JF'.dyy p) := mul_nonneg hα hpos
      _ = α*(JF'.dxx p+JF'.dyy p)+β*(JD'.dxx p+JD'.dyy p) := by rw [hzero,mul_zero,add_zero]
      _ = _ := by ring
  have h := strip_fourierCoeffOn_decay hd hS hsub J
    (fun p hp => hM (ϕ p) (by rw [hm]; exact hp.2)) hLap n hn
  simpa only [zero_add] using h

#print axioms entire_normalized_log_energy_fourier
end ExtendedHarper
