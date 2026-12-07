import ExtendedHarper.ResponseWeakSeed
import ExtendedHarper.FloorAssembly

/-! The value of the potential at the weak vacancy (Corollary A.3), from the uniform
real Lyapunov estimate at the scaled energy. -/

noncomputable section
namespace ExtendedHarper
open Filter Set
open scoped Topology

/-- Uniform real Lyapunov estimate in the central scaled window of the
tuned graph. The exponent is the divided scalar Jacobi exponent. -/
def UniformRealLyapunovResponse : Prop :=
  ∀ (α : ℝ), Irrational α → ∀ (n m : ℤ), 0 < m.natAbs →
    ∀ (C D x y : ℝ), 0 < C → |D| ≤ C → |x| ≤ C+D → |y| ≤ C+D →
    ∀ (u v : ℂ), u+v = (x : ℂ) → u*v = ((C*D : ℝ) : ℂ) →
    let h := m.natAbs
    let R := 1-n
    let N := (n : ℝ)+(m : ℝ)*α
    let A := leadingAmplitude α n m C D x y
    let vel := responseVelocity α C n m
    0 < N → N < 1 → A ≠ 0 →
    ∀ e t : ℝ → ℝ,
      e 0 = rowFreeEnergy (Real.pi*α) R h C 0 → t 0 = 0 →
      AnalyticAt ℝ e 0 → AnalyticAt ℝ t 0 →
      (∀ᶠ s in 𝓝 0,
        let B := effectivePair α C y s (t s) R h u v (e s)
        B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) →
      ∃ K ≥ (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X ∈ Icc (-(1/2 : ℝ)) (1/2),
        let μ := |A| * s^h
        let E := e s+μ*X
        |physicalDividedLyapunov α C D x y s (E : ℂ) -
          μ/vel*Real.sqrt (1-X^2)| ≤ K*s^(h+1)

private theorem weakHeight_shifted_profile (X μ v M Lerr L : ℝ)
    (hμ : 0 < μ) (hv : 0 < v) (hX : |X| ≤ 1/2) (hXM : |X| ≤ v*M)
    (hL : |L-μ/v*Real.sqrt (1-X^2)| ≤ Lerr) :
    |L-μ/v| ≤ Lerr + μ*M := by
  let Y := Real.sqrt (1-X^2)
  have hX₂ : X^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg X) hX 2
  have hy₂ : Y^2 = 1-X^2 := Real.sq_sqrt (by linarith)
  have hy₀ : 0 ≤ Y := Real.sqrt_nonneg _
  have hy₁ : Y ≤ 1 := (sq_le_sq₀ hy₀ zero_le_one).mp (by rw [hy₂]; nlinarith)
  have hy : 1-Y ≤ X^2 := by
    nlinarith [mul_nonneg hy₀ (sub_nonneg.mpr hy₁)]
  have hXs : X^2 ≤ |X| := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (abs_nonneg X) (show 0 ≤ 1-|X| by linarith)]
  calc
    _ = |(L-μ/v*Y)+(μ/v*Y-μ/v)| := by rw [sub_add_sub_cancel]
    _ ≤ |L-μ/v*Y|+|μ/v*Y-μ/v| := abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add hL
      rw [show μ/v*Y-μ/v = μ/v*(Y-1) by ring,abs_mul,
        abs_of_nonneg (div_nonneg hμ.le hv.le),abs_of_nonpos (sub_nonpos.mpr hy₁),neg_sub]
      have hh := mul_le_mul_of_nonneg_left (hy.trans (hXs.trans hXM)) (div_nonneg hμ.le hv.le)
      exact hh.trans_eq (by field_simp)

private theorem weakHeight_tube_resolvent (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (l r e μ : ℝ) (hg : BoundedGap H l r) (hμ : 0 < μ)
    (hL : l < e-(3/4)*μ) (hR : e+(3/4)*μ < r)
    (X : ℂ) (hX : X ∈ responseTube) :
    (e : ℂ)+(μ : ℂ)*X ∉ spectrum ℂ H := by
  intro hs
  rw [← hH.spectrumRestricts.algebraMap_image] at hs
  obtain ⟨z,hz,hz'⟩ := hs
  have he : z = e+μ*X.re := by
    have hh := congrArg Complex.re hz'
    change (z : ℂ).re = ((e : ℂ)+(μ : ℂ)*X).re at hh
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hh
  have hl : l < z := by
    rw [he]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hX.1).1 hμ.le]
  have hr : z < r := by
    rw [he]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hX.1).2 hμ.le]
  apply hg.2.2.2 z hl hr
  rw [realSpectrum_eq_real_algebraSpectrum H hH]
  exact hz

private theorem weakHeight_unit_force_vacancy (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (E : ℝ) (hE : (E : ℂ) ∉ spectrum ℂ H) (hzero : planeRealGreen H E = 0) :
    PlaneVacancyMode H (E : ℂ) (resolvent H (E : ℂ) origin) := by
  let w := resolvent H (E : ℂ) origin
  have htrace : originTrace (resolvent H (E : ℂ)) = 0 :=
    Complex.ext hzero (originTrace_resolvent_im_zero H hH E)
  have hforce := (planeGapEquiv H (E : ℂ) hE).apply_symm_apply origin
  rw [planeGapEquiv_symm_apply,planeGapEquiv_apply] at hforce
  refine ⟨planeResolvent_origin_ne_zero hE,?_,?_⟩
  · simpa only [originTrace_apply] using htrace
  · intro p hp
    change ((E : ℂ) • w-H w) p = 0
    rw [show (E : ℂ) • w-H w = origin from hforce,origin,lp.single_apply_ne 2 (0,0) 1 hp]
/-- The two quantile-edge estimates for a specified crossing centre. -/
def WeakEdgesAt (α C D x y : ℝ) (n m : ℤ) (e : ℝ → ℝ) (K : ℝ) : Prop :=
  let h := m.natAbs
  let A := |leadingAmplitude α n m C D x y|
  ∀ᶠ s in 𝓝[>] (0 : ℝ),
    let H := hamiltonian α (restoringHops C D x y s)
    let N := (n : ℝ)+(m : ℝ)*α
    let l := leftEdge H N
    let r := rightEdge H N
    integratedCount H (e s) = N ∧
    BoundedGap H l r ∧ e s ∈ Ioo l r ∧
    connectedComponentIn (realSpectrum H)ᶜ (e s) = Ioo l r ∧
    |l-(e s-A*s^h)| ≤ K*s^(h+2) ∧
    |r-(e s+A*s^h)| ≤ K*s^(h+2) ∧
    |(r-l)-2*A*s^h| ≤ (2*K)*s^(h+2)

/-- The weak-vacancy estimates at the same specified crossing centre. -/
def WeakVacancyAt (α C D x y : ℝ) (n m : ℤ) (e : ℝ → ℝ) : Prop :=
  let h := m.natAbs
  let A := leadingAmplitude α n m C D x y
  let N := (n : ℝ)+(m : ℝ)*α
  let vel := responseVelocity α C n m
  ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
    let H := hamiltonian α (restoringHops C D x y s)
    let hH := hamiltonian_selfAdjoint α (restoringHops C D x y s)
    let l := leftEdge H N
    let r := rightEdge H N
    let μ := |A| * s^h
    let L (E : ℝ) := physicalDividedLyapunov α C D x y s (E : ℂ)
    ∃ E ∈ Ioo l r,
      |E-e s| ≤ vel*K*μ*s ∧
      planeRealGreen H E = 0 ∧
      IsMaxOn (gapLogPotential H hH) (Ioo l r) E ∧
      IsMaxOn L (Ioo l r) E ∧
      (∀ E' ∈ Ioo l r, planeRealGreen H E' = 0 → E' = E) ∧
      PlaneVacancyMode H (E : ℂ) (resolvent H (E : ℂ) origin) ∧
      |vel*μ*‖resolvent H (E : ℂ) origin‖^2-1| ≤ 28*vel*K*s ∧
      |L E-μ/vel| ≤ (J+|A| * K)*s^(h+1) ∧
      gapLogPotential H hH E = L E + Real.log C ∧
      |(gapLogPotential H hH E - Real.log C)-μ/vel| ≤ (J+|A| * K)*s^(h+1)

/-- Corollary A.3 (the vacancy) on the centring graph that also gives the edges
(Proposition A.1) and the response (Proposition A.2). The two uniform estimates are
hypotheses here; they are proved in `uniformDiagonalResponse_checked` and
`uniformRealLyapunovResponse`. -/
theorem weakGap_vacancy
    (hresponse : UniformDiagonalResponse)
    (hlyapunov : UniformRealLyapunovResponse)
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ))
    (K₀ : ℝ) (hgap : WeakEdgesAt α C D x y n m e K₀) :
    WeakVacancyAt α C D x y n m e := by
  unfold WeakVacancyAt
  unfold WeakEdgesAt at hgap
  intro h A N vel
  obtain ⟨K,hK,hGreen⟩ := hresponse α hα n m hh C D x y hC hD hx hy u v huv hp
    hN₀ hN₁ hA e t he ht heA htA htuned
  obtain ⟨J,hJ,hLyap⟩ := hlyapunov α hα n m hh C D x y hC hD hx hy u v huv hp
    hN₀ hN₁ hA e t he ht heA htA htuned
  have ha : 0 < |A| := abs_pos.mpr hA
  have hv : 0 < vel := responseVelocity_pos α C hα hC n m hh
  have hs : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), K*s < (1/2)/vel := by
    have hlim : Tendsto (fun s : ℝ => K*s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hi.const_mul K
    exact hlim.eventually (eventually_lt_nhds (by positivity))
  have hsmall₀ : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), K₀*s^2 < |A|/4 := by
    have hlim : Tendsto (fun s : ℝ => K₀*s^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (hi.pow 2).const_mul K₀
    exact hlim.eventually (eventually_lt_nhds (by positivity))
  have hs₁ : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ≤ 1 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  refine ⟨K,J,hK,hJ,?_⟩
  filter_upwards [hgap,hGreen,hLyap,hs,hs₁,hsmall,hsmall₀]
    with s hgs hG hLy hsp hs₁ hsm hsm₀
  let b := restoringHops C D x y s
  let H := hamiltonian α b
  let l := leftEdge H N
  let r := rightEdge H N
  let μ := |A| * s^h
  have hμ : 0 < μ := by dsimp [μ]; positivity
  obtain ⟨_,hg,_,_,hel,her,_⟩ := hgs
  have err : K₀*s^(h+2) < μ/4 := by
    have ht := mul_lt_mul_of_pos_right hsm₀ (pow_pos hsp h)
    simp only [pow_add]
    change K₀*(s^h*s^2) < |A| * s^h/4
    nlinarith
  have hL : l < e s-(3/4)*μ := by
    have hh : l-(e s-μ) ≤ K₀*s^(h+2) := (abs_le.mp hel).2
    linarith
  have hR : e s+(3/4)*μ < r := by
    have hh : -(K₀*s^(h+2)) ≤ r-(e s+μ) := (abs_le.mp her).1
    linarith
  have havg (X : ℂ) (hX : X ∈ responseTube) :
      ‖originTrace (resolvent H ((e s : ℂ)+(μ : ℂ)*X)) -
        (-X/((vel : ℂ)*responseSquareRoot X))‖ ≤ K*s := by
    have hz := weakHeight_tube_resolvent H (hamiltonian_selfAdjoint α b)
      l r (e s) μ hg hμ hL hR X hX
    exact response_plane_average_error α C D x y s hα hC.ne' u v huv hp
      ((e s : ℂ)+(μ : ℂ)*X) X ((A/|A| : ℝ) : ℂ) m (by omega) vel (K*s) hz (hG X hX)
  obtain ⟨X,hX,hE,hXM,hzero,_,hunique,hnorm⟩ := response_vacancy_of_average
    H (hamiltonian_selfAdjoint α b) l r (e s) μ vel (K*s) hg hμ hv
    (mul_nonneg hK hsp.le) hL hR hsm havg
  let E := e s+μ*X
  let hH := hamiltonian_selfAdjoint α b
  let L (E' : ℝ) := physicalDividedLyapunov α C D x y s (E' : ℂ)
  have hres (E' : ℝ) (hE' : E' ∈ Ioo l r) : (E' : ℂ) ∉ spectrum ℂ H :=
    hg.2.2.2 E' hE'.1 hE'.2
  have hidentity (E' : ℝ) (hE' : E' ∈ Ioo l r) :
      gapLogPotential H hH E' = L E' + Real.log C := by
    apply EReal.coe_injective
    rw [gapLogPotential_eq_siteLogPotential H hH E' (real_not_mem_spectrum_of_complex (hres E' hE'))]
    exact (southeastThouless_real α C D x y s E' hC hD hx ⟨hsp.le,hs₁⟩).2
  have hnorm' : |vel*μ*‖resolvent H (E : ℂ) origin‖^2-1| ≤ 28*vel*K*s :=
    hnorm.trans_eq (by ring)
  have hₗ : |L E-μ/vel| ≤ (J+|A| * K)*s^(h+1) := by
    have h := weakHeight_shifted_profile X μ vel (K*s) (J*s^(h+1)) (L E)
      hμ hv (abs_le.mpr hX) hXM (hLy X hX)
    exact h.trans_eq (by dsimp [μ]; rw [pow_succ]; ring)
  have hmax := response_gap_max_of_green_zero H hH hg hE hzero
  have hLmax : IsMaxOn L (Ioo l r) E := by
    intro E' hE'
    have hh := hmax hE'
    change gapLogPotential H hH E' ≤ gapLogPotential H hH E at hh
    rw [hidentity E hE,hidentity E' hE'] at hh
    change L E' ≤ L E
    linarith
  refine ⟨E,hE,?_,hzero,hmax,hLmax,hunique,
    weakHeight_unit_force_vacancy H hH E (hres E hE) hzero,hnorm',hₗ,hidentity E hE,?_⟩
  · change |e s+μ*X-e s| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hμ]
    exact (mul_le_mul_of_nonneg_left hXM hμ.le).trans_eq (by ring)
  · rw [hidentity E hE,add_sub_cancel_right]
    exact hₗ

end ExtendedHarper
