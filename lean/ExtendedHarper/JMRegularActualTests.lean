import ExtendedHarper.JMParameterProjectorTests
import ExtendedHarper.JMShiftedFourierPerturbation
import ExtendedHarper.JMBoundedStrip
import ExtendedHarper.JMRegularRecenter
import ExtendedHarper.JMRegularProjectorDamped

/-! The bounded-strip neighborhood supplies the genuine common harmonic
test disks for the rational Avila approximants. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator
local notation "T" => PhasePeriod
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem jm_actualTests_shiftCircle_eq {r y w t : ℝ} {A : ℂ → TransferMatrix}
    (hp : Function.Periodic A (T : ℂ)) (ht : t ∈ Ioo (-w) w) (hty : t+y ∈ Ioo (-r) r) :
    analyticShiftCircleTransfer (jmRecenterCocycle A y) t ht
        (fun z _ => jm_recenter_periodic_global hp y z) =
      analyticShiftCircleTransfer A (t+y) hty (fun z _ => hp z) := by
  funext φ
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [analyticShiftCircleTransfer_repr,analyticShiftCircleTransfer_repr,jmRecenterCocycle,
    Complex.ofReal_add,add_mul,add_assoc]

private theorem jm_actualTests_one_height
    (r β : ℝ) (hβ : Irrational β) (A : ℂ → TransferMatrix)
    (hp : Function.Periodic A (T : ℂ))
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip (-r) r))
    (hdet : ∀ z ∈ analyticDetStrip (-r) r, (A z).det = 1)
    (a α : ℝ) (j : ℤ) (har : a < r) (hpos : |(j : ℝ)| *a < α)
    (haff : ∀ y ∈ Icc (-a) a, analyticShiftLyapunov (l := -r) (r := r) A (T*β) y
      (fun z _ => hp z) = α+(j : ℝ)*y)
    (y w : ℝ) (hw : 0 < w) (hyw : |y|+w < a)
    (p : ℕ → ℤ) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (hred : ∀ n, Int.gcd (q n : ℤ) (p n) = 1) (hqtop : Tendsto q atTop atTop)
    (hβlim : Tendsto (fun n => rationalFlux (p n) (q n)) atTop (𝓝 β)) :
    ∃ R > (0 : ℝ), ∃ M : ℝ, ∀ᶠ n in atTop, ∀ i k (u : ℂ), ‖u‖ = 1 →
      let ξ := T*rationalFlux (p n) (q n)
      let U := jmPeriodicDampedFourierTestGrowth (l := -r) (r := r) A (fun z _ => hp z) ξ y w i k u
      HarmonicOnNhd U (ball 0 (2*R)) ∧
      (∀ z ∈ closedBall (0 : ℂ) R, |U z| ≤ M) ∧
      HasDerivAt (fun t : ℝ => U (t : ℂ))
        (∫ φ, ((jmAnalyticPeriodProjectorSlice (l := -r) (r := r) A
          (fun z _ => hp z) ξ (q n) y φ * jmProjectorDampedFourierTest w i k u φ).trace).re ∂μ₀) 0 := by
  let C := jmRecenterCocycle A y
  let Pp (z : ℂ) (_ : z ∈ analyticDetStrip (-w) w) := jm_recenter_periodic_global hp y z
  have ha : 0 < a := (by positivity : 0 < |y|+w).trans hyw
  have hY : y ∈ Ioo (-r) r := abs_lt.mp (show |y| < r by linarith)
  have hSmall : analyticDetStrip (-w) w ⊆ analyticDetStrip (-r-y) (r-y) := by
    intro z hz
    exact ⟨by linarith [hz.1, (abs_le.mp (le_refl |y|)).1],
      by linarith [hz.2,le_abs_self y]⟩
  have hc : AnalyticOnNhd ℂ C (analyticDetStrip (-w) w) := (jm_recenter_analytic hA y).mono hSmall
  have hd (z : ℂ) (hz : z ∈ analyticDetStrip (-w) w) : (C z).det = 1 :=
    jm_recenter_det_one hdet y z (hSmall hz)
  obtain ⟨M,hM,hBound⟩ := jm_periodic_uniform_norm_on_closed_band (l := -r) (r := r)
    (c := -a) (d := a) (by linarith) (by linarith) har hA.continuousOn (fun z _ => hp z)
  have hnorm (z : ℂ) (hz : z ∈ analyticDetStrip (-w) w) : ‖C z‖ ≤ M := by
    apply hBound
    rw [jm_recenter_im]
    have hlow := (abs_le.mp (le_refl |y|)).1
    exact ⟨by linarith [hz.1],by linarith [hz.2,le_abs_self y]⟩
  obtain ⟨C₀,_,heC⟩ := jmBoundedSL2Strip_pack hM C hc Pp hd hnorm
  let a' := w/2
  let b' := w/4
  have ha' : 0 < a' := by dsimp [a']; positivity
  have hb' : 0 < b' := by dsimp [b']; positivity
  have hba' : b' < a' := by dsimp [a',b']; linarith
  have haw' : a' < w := by dsimp [a']; linarith
  have hαy : 0 < α + (j : ℝ)*y := by
    have hjy : |(j : ℝ)*y| ≤ |(j : ℝ)| *a := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith [(abs_le.mp hjy).1]
  have hAff (s : ℝ) (hs : s ∈ ({-b',0,b'} : Finset ℝ)) :
      analyticShiftLyapunov (l := -w) (r := w) (jmBoundedStripLift C₀.1) (T*β) s
        (fun z _ => C₀.2.2.1 z) = (α+(j : ℝ)*y)+(j : ℝ)*s := by
    have hs' : |s| ≤ b' := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> simp [abs_of_pos hb',hb'.le]
    have hsW : s ∈ Ioo (-w) w := abs_lt.mp (hs'.trans_lt (hba'.trans haw'))
    have hsY : s+y ∈ Icc (-a) a :=
      abs_le.mp ((abs_add_le _ _).trans (by linarith))
    have hsYr : s+y ∈ Ioo (-r) r := ⟨by linarith [hsY.1],by linarith [hsY.2]⟩
    rw [jm_analyticShiftLyapunov_congr_strip hsW _ Pp heC]
    unfold analyticShiftLyapunov
    rw [dite_eq_left hsW, jm_actualTests_shiftCircle_eq hp hsW hsYr]
    have hF := haff (s+y) hsY
    unfold analyticShiftLyapunov at hF
    rw [dite_eq_left hsYr] at hF
    linarith
  obtain ⟨ε,hε,N,hSep⟩ :=
    jm_regular_sl2_uniform_rational_separation
      (l := -w) (r := w) (a := a') (b := b') (d := 0)
      (by linarith) haw' hba' le_rfl hb' C₀ hβ (α+(j : ℝ)*y) j
      (by simpa using hαy) hAff
  let ε' := min (ε/2) 1
  have hε' : 0 < ε' := lt_min (half_pos hε) zero_lt_one
  have hεε : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨δ,hδ,hPert⟩ := jmShiftedFourier_uniform_exponential 0 w M ε' hM hε'
  have hsimp : analyticDetStrip (0-w) (0+w) = analyticDetStrip (-w) w := by simp
  let P₀ (z : ℂ) (_ : z ∈ analyticDetStrip (0-w) (0+w)) :=
    jm_recenter_periodic_global hp y z
  have hRadius : 0 < δ/4 := by positivity
  refine ⟨δ/4,hRadius,Real.log (M+ε'),?_⟩
  have hqN : ∀ᶠ n in atTop, N ≤ q n := (tendsto_atTop.mp hqtop) N
  have hβN : ∀ᶠ n in atTop, |rationalFlux (p n) (q n)-β| < ε := by
    filter_upwards [hβlim (ball_mem_nhds β hε)] with n hn
    change rationalFlux (p n) (q n) ∈ ball β ε at hn
    simpa only [mem_ball,Real.dist_eq] using hn
  filter_upwards [hqN,hβN] with n hn hrat i k u hu
  let ξ := T*rationalFlux (p n) (q n)
  let ω : 𝕋 := ξ
  let K := jmFourierDamping w k
  let Y := analyticShiftCircleTransfer A y hY (fun z _ => hp z)
  let Test (φ : 𝕋) := ((K : ℝ) : ℂ) • jmProjectorFourierTest i k u φ
  have hQ : q n • ω = 0 := by
    have hr := rationalRotation_period (p n) (q n) (hq n)
    simpa only [ω,ξ,longitudinalRotation,PhasePeriod,Int.cast_one,mul_one] using hr
  have hYc : Continuous Y := analyticShiftCircleTransfer_continuous hA hY _
  have hYdet (φ : 𝕋) : (Y φ).det = 1 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [show Y (x : 𝕋) = A ((x : ℂ)+(y : ℂ)*Complex.I) from
      analyticShiftCircleTransfer_repr _ _ _ _ _]
    exact hdet _ (by simpa [analyticDetStrip,Complex.mul_im] using hY)
  have hData (t : ℂ) (ht : ‖t‖ < δ) :
      (∀ φ, 2 < ‖(jacobiCocycleProduct (jmExpParameter Y Test t) ω (q n) φ).trace‖) ∧
      (∀ φ, ‖jmExpParameter Y Test t φ‖ ≤ M+ε') := by
    let W := jmShiftedFourierLift 0 w k u (jmProjectorTestMatrix i)
    let C' := jmStripExpPerturbation C W t
    obtain ⟨hC'a,hC'p,hC'd,hC'close,hC'bound⟩ := hPert
      (A := C) (hsimp.symm ▸ hc) P₀ (hsimp.symm ▸ hd) (hsimp.symm ▸ hnorm) k u t i hu ht
    rw [hsimp] at hC'a hC'p hC'd hC'close hC'bound
    obtain ⟨U,_,heU⟩ := jmBoundedSL2Strip_pack (add_nonneg hM hε'.le) C'
      hC'a hC'p hC'd hC'bound
    have hdist : dist U C₀ < ε := (jmBoundedSL2Strip_dist_le hε'.le U C₀
      (fun z hz => by rw [heU z hz,heC z hz]; exact (hC'close z hz).le)).trans_lt hεε
    have hZero : (0 : ℝ) ∈ Ioo (-w) w := by constructor <;> linarith
    let F := analyticShiftCircleTransfer C' 0 hZero hC'p
    have hF : F = jmExpParameter Y Test t := by
      funext φ
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
      have hW : W (x : ℂ) = Test (x : 𝕋) := by
        simpa only [W,Test,K,Complex.ofReal_zero,zero_mul,add_zero] using
          jmShiftedFourierLift_center 0 w k u i x
      rw [show F (x : 𝕋) = C' (x : ℂ) from by simp [F,analyticShiftCircleTransfer_repr]]
      rw [show C' (x : ℂ) = C (x : ℂ) * NormedSpace.exp (t • W (x : ℂ)) from rfl,
        hW,show C (x : ℂ) = Y (x : 𝕋) from
          (analyticShiftCircleTransfer_repr A y hY (fun z _ => hp z) x).symm]
      rfl
    rw [← hF]
    constructor
    · intro φ
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
      have hx : (x : ℂ) ∈ analyticDetStrip (-w) w := by simp [analyticDetStrip,hw]
      have hs := (hSep (p n) (q n) U (hq n) hn (hred n) hrat hdist x 0 (by simp)).1
      rw [Complex.ofReal_zero,zero_mul,add_zero,
        jm_analyticPeriodTrace_congr_strip heU (p n) (q n) hx] at hs
      have htrace := jm_recenter_periodTrace_real_eq_circleTrace C' hC'p (p n) (q n) hZero x
      rw [show jmRecenterCocycle C' 0 = C' from by funext z; simp [jmRecenterCocycle]] at htrace
      exact htrace ▸ hs
    · intro φ
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
      rw [show F (x : 𝕋) = C' (x : ℂ) from by simp [F,analyticShiftCircleTransfer_repr]]
      exact hC'bound _ (by simp [analyticDetStrip,hw])
  have hsep (t : ℂ) (ht : t ∈ ball (0 : ℂ) (2*(δ/4))) : ∀ φ,
      2 < ‖(jacobiCocycleProduct (jmExpParameter Y Test t) ω (q n) φ).trace‖ := by
    rw [mem_ball,dist_zero_right] at ht
    exact (hData t (by linarith)).1
  have hb (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (δ/4)) : ∀ φ,
      ‖jmExpParameter Y Test t φ‖ ≤ M+ε' := by
    rw [mem_closedBall,dist_zero_right] at ht
    exact (hData t (by linarith)).2
  obtain ⟨harm,bdd,der⟩ := jmExpParameter_damped_fourier_test Y ω (q n) (hq n) hQ
    hYc hYdet i k u K (δ/4) (M+ε') hRadius (by positivity) hsep hb
  have htest : Test = jmProjectorDampedFourierTest w i k u := rfl
  have hg : jmPeriodicDampedFourierTestGrowth (l := -r) (r := r) A (fun z _ => hp z) ξ y w i k u =
      (fun t => cocycleLyapunov (jmExpParameter Y Test t) ω) := by
    funext t
    simp only [jmPeriodicDampedFourierTestGrowth,dite_eq_left hY,Y,ω,htest]
    rfl
  dsimp only
  rw [hg]
  refine ⟨harm,bdd,?_⟩
  have hP : jmAnalyticPeriodProjectorSlice (l := -r) (r := r) A (fun z _ => hp z) ξ (q n) y =
      jmPeriodExpandingProjector Y ω (q n) := by
    simp only [jmAnalyticPeriodProjectorSlice,dite_eq_left hY,Y,ω]
  rw [hP,jm_projector_damped_pair_eq_mul]
  exact der

/-- One tested parameter disk and real-part bound work for both outer
phase heights and all rational approximants and damped Fourier tests. -/
theorem jmEventuallyDampedHarmonicTests_actual :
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
          HarmonicOnNhd U (ball 0 (2*R)) ∧
          (∀ z ∈ closedBall (0 : ℂ) R, |U z| ≤ M) ∧
          HasDerivAt (fun t : ℝ => U (t : ℂ))
            (∫ φ, ((jmAnalyticPeriodProjectorSlice (l := -r) (r := r) A
              (fun z _ => hper z) ξ (q n) y φ * jmProjectorDampedFourierTest w i k u φ).trace).re ∂μ₀) 0 := by
  intro r β _hr hβ A hper hA hdet a b α j hb hba har hpos haff p q hq hred hqtop hβlim
  let w := min (b/2) ((a-b)/2)
  have hw : 0 < w := lt_min (by positivity) (by linarith)
  have hwb : w < b := (min_le_left _ _).trans_lt (by linarith)
  have hwa : b+w < a := by have hh : w ≤ (a-b)/2 := min_le_right _ _; linarith
  obtain ⟨RMinus,hRMinus,MMinus,hMinus⟩ := jm_actualTests_one_height r β hβ A hper hA hdet
    a α j har hpos haff (-b) w hw (by simpa [abs_of_pos hb] using hwa)
    p q hq hred hqtop hβlim
  obtain ⟨RPlus,hRPlus,MPlus,hPlus⟩ := jm_actualTests_one_height r β hβ A hper hA hdet
    a α j har hpos haff b w hw (by simpa [abs_of_pos hb] using hwa) p q hq hred hqtop hβlim
  let R := min RMinus RPlus
  let M := max MMinus MPlus
  refine ⟨w,⟨hw,hwb⟩,R,lt_min hRMinus hRPlus,M,?_⟩
  filter_upwards [hMinus,hPlus] with n hnMinus hnPlus y hy i k u hu
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · obtain ⟨hh,hM,hD⟩ := hnMinus i k u hu
    exact ⟨hh.mono (ball_subset_ball (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))),
      fun z hz => (hM z (closedBall_subset_closedBall (min_le_left _ _) hz)).trans (le_max_left _ _),hD⟩
  · obtain ⟨hh,hM,hD⟩ := hnPlus i k u hu
    exact ⟨hh.mono (ball_subset_ball (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))),
      fun z hz => (hM z (closedBall_subset_closedBall (min_le_right _ _) hz)).trans (le_max_right _ _),hD⟩

end ExtendedHarper
