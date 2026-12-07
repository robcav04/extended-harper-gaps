import Mathlib.Analysis.Calculus.Deriv.Star
import ExtendedHarper.JMRegularityReduction
import ExtendedHarper.AnalyticDetSquareRootCocycle

/-! The paired determinant normalization at nonsingular real Harper
couplings. In radians the two square-root signs cancel on one original
period, rather than only on a double cover. -/

noncomputable section

namespace ExtendedHarper
open Filter Topology Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
set_option maxHeartbeats 700000

local notation "T" => PhasePeriod
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem jmNorm_period_ne : (T : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (phasePeriod_pos.out.ne')

def jmPairedBond (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (z : ℂ) : ℂ :=
  jmBond ℓ₁ ℓ₂ ℓ₃ β (z/(T : ℂ))

def jmPairedNumerator (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) : TransferMatrix :=
  jmTransfer ℓ₁ ℓ₂ ℓ₃ β E (z/(T : ℂ))

private theorem jm_radian_midpoint (β : ℝ) (z : ℂ) :
    (2*(Real.pi : ℂ)*Complex.I)*(z/(T : ℂ)+(β : ℂ)/2) =
      (z+(Real.pi : ℂ)*(β : ℂ))*Complex.I := by
  simp only [PhasePeriod, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem jmPairedBond_formula (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (z : ℂ) :
    jmPairedBond ℓ₁ ℓ₂ ℓ₃ β z =
      (ℓ₃ : ℂ)*Complex.exp (-((z+(Real.pi : ℂ)*(β : ℂ))*Complex.I)) + (ℓ₂ : ℂ) +
        (ℓ₁ : ℂ)*Complex.exp ((z+(Real.pi : ℂ)*(β : ℂ))*Complex.I) := by
  change (ℓ₃ : ℂ)*Complex.exp (-((2*(Real.pi : ℂ)*Complex.I)*(z/(T : ℂ)+(β : ℂ)/2))) +
      (ℓ₂ : ℂ) + (ℓ₁ : ℂ)*Complex.exp ((2*(Real.pi : ℂ)*Complex.I)*(z/(T : ℂ)+(β : ℂ)/2)) = _
  rw [jm_radian_midpoint]

theorem jmPairedBond_entire (ℓ₁ ℓ₂ ℓ₃ β : ℝ) :
    AnalyticOnNhd ℂ (jmPairedBond ℓ₁ ℓ₂ ℓ₃ β) univ := by
  intro z _
  rw [show jmPairedBond ℓ₁ ℓ₂ ℓ₃ β = _ from funext (jmPairedBond_formula ℓ₁ ℓ₂ ℓ₃ β)]
  fun_prop

private theorem jm_exp_period (z : ℂ) :
    Complex.exp ((z+(T : ℂ))*Complex.I) = Complex.exp (z*Complex.I) := by
  rw [add_mul, Complex.exp_add]
  simp [PhasePeriod, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]

theorem jmPairedBond_periodic (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (z : ℂ) :
    jmPairedBond ℓ₁ ℓ₂ ℓ₃ β (z+(T : ℂ)) = jmPairedBond ℓ₁ ℓ₂ ℓ₃ β z := by
  rw [jmPairedBond_formula, jmPairedBond_formula, add_right_comm z]
  simp only [Complex.exp_neg, jm_exp_period]

theorem jmPreviousBond_conj (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (z : ℂ) :
    jmPreviousBond ℓ₁ ℓ₂ ℓ₃ β (z/(T : ℂ)) =
      conj (jmPairedBond ℓ₁ ℓ₂ ℓ₃ β (conj z-((T*β : ℝ) : ℂ))) := by
  change (ℓ₃ : ℂ)*Complex.exp (2*(Real.pi : ℂ)*Complex.I*(z/(T : ℂ)-(β : ℂ)/2)) +
    (ℓ₂ : ℂ) + (ℓ₁ : ℂ)*Complex.exp (-(2*(Real.pi : ℂ)*Complex.I*(z/(T : ℂ)-(β : ℂ)/2))) = _
  rw [jmPairedBond_formula]
  simp only [map_add, map_mul, map_neg, map_sub, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_mul]
  have hm : 2*(Real.pi : ℂ)*Complex.I*(z/(T : ℂ)-(β : ℂ)/2) =
      ((z-(T : ℂ)*(β : ℂ))+(Real.pi : ℂ)*(β : ℂ))*Complex.I := by
    simp only [PhasePeriod, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  simp only [PhasePeriod, Complex.ofReal_mul, Complex.ofReal_ofNat] at hm ⊢
  rw [hm]
  simp only [mul_neg, neg_neg]

theorem jmPairedNumerator_explicit (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z =
      !![E-2*Complex.cos z, -conj (jmPairedBond ℓ₁ ℓ₂ ℓ₃ β (conj z-((T*β : ℝ) : ℂ)));
        jmPairedBond ℓ₁ ℓ₂ ℓ₃ β z, 0] := by
  have h : 2*(Real.pi : ℂ)*(z/(T : ℂ)) = z := by
    simp only [PhasePeriod, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  simp only [jmPairedNumerator, jmTransfer, h, jmPreviousBond_conj,
    jmPairedBond]

theorem jmPairedNumerator_det (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z).det =
      jmPairedBond ℓ₁ ℓ₂ ℓ₃ β z *
        conj (jmPairedBond ℓ₁ ℓ₂ ℓ₃ β (conj z-((T*β : ℝ) : ℂ))) := by
  rw [jmPairedNumerator_explicit, Matrix.det_fin_two]
  simp
  ring

private theorem jm_conjShift_mem {r : ℝ} (ξ : ℝ) {z : ℂ}
    (hz : z ∈ analyticDetStrip (-r) r) : conj z-(ξ : ℂ) ∈ analyticDetStrip (-r) r := by
  change -r < z.im ∧ z.im < r at hz
  change -r < (conj z-(ξ : ℂ)).im ∧ (conj z-(ξ : ℂ)).im < r
  simp only [Complex.sub_im, Complex.conj_im, Complex.ofReal_im, sub_zero]
  constructor <;> linarith [hz.1,hz.2]

private theorem jm_conjShift_analytic {r : ℝ} (ξ : ℝ) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (analyticDetStrip (-r) r)) :
    AnalyticOnNhd ℂ (fun z => conj (g (conj z-(ξ : ℂ)))) (analyticDetStrip (-r) r) := by
  have ho : IsOpen (analyticDetStrip (-r) r) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  apply DifferentiableOn.analyticOnNhd _ ho
  intro z hz
  have hd : DifferentiableAt ℂ (fun w : ℂ => g (w-(ξ : ℂ))) (conj z) := by
    exact (hg _ (jm_conjShift_mem ξ hz)).differentiableAt.comp (conj z)
      (show DifferentiableAt ℂ (fun w : ℂ => w-(ξ : ℂ)) (conj z) by fun_prop)
  change DifferentiableWithinAt ℂ (conj ∘ (fun w : ℂ => g (w-(ξ : ℂ))) ∘ conj) _ z
  have h := hd.conj_conj
  rw [Complex.conj_conj] at h
  exact h.differentiableWithinAt

private theorem jm_normBase_per (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E (z+(T : ℂ)) =
      jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z := by
  rw [jmPairedNumerator_explicit, jmPairedNumerator_explicit,
    jmPairedBond_periodic]
  have h := jmPairedBond_periodic ℓ₁ ℓ₂ ℓ₃ β (conj z-((T*β : ℝ) : ℂ))
  have ht : conj (z+(T : ℂ))-((T*β : ℝ) : ℂ) =
      (conj z-((T*β : ℝ) : ℂ))+(T : ℂ) := by
    simp only [map_add, Complex.conj_ofReal]
    ring
  rw [ht, h]
  simp [PhasePeriod, Complex.ofReal_mul, Complex.cos_add_two_pi]

private theorem jm_normBase_entry_analytic (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) {r : ℝ}
    (i j : Fin 2) :
    AnalyticOnNhd ℂ (fun z => jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z i j)
      (analyticDetStrip (-r) r) := by
  have hc := (jmPairedBond_entire ℓ₁ ℓ₂ ℓ₃ β).mono
    (subset_univ (analyticDetStrip (-r) r))
  have hb := jm_conjShift_analytic (T*β) hc
  simp_rw [jmPairedNumerator_explicit]
  fin_cases i <;> fin_cases j
  · change AnalyticOnNhd ℂ (fun z => E-2*Complex.cos z) _
    fun_prop
  · exact hb.neg
  · exact hc
  · exact analyticOnNhd_const

private theorem jm_periodic_root_sign {r : ℝ} (hr : 0 < r) {c g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (analyticDetStrip (-r) r))
    (hroot : ∀ z ∈ analyticDetStrip (-r) r, g z ^ 2 = c z)
    (hn : ∀ z ∈ analyticDetStrip (-r) r, c z ≠ 0)
    (hper : ∀ z ∈ analyticDetStrip (-r) r, c (z+(T : ℂ)) = c z) :
    ∃ s : ℂ, s ∈ ({1,-1} : Set ℂ) ∧
      ∀ z ∈ analyticDetStrip (-r) r, g (z+(T : ℂ)) = s*g z := by
  let U := analyticDetStrip (-r) r
  let q := fun z => g (z+(T : ℂ))/g z
  have h0 : (0 : ℂ) ∈ U := by simpa [U, analyticDetStrip] using hr
  have hgz (z : ℂ) (hz : z ∈ U) : g z ≠ 0 := by
    intro e
    exact hn z hz (by rw [← hroot z hz,e]; norm_num)
  have htr (z : ℂ) (hz : z ∈ U) : z+(T : ℂ) ∈ U := by
    simpa [U, analyticDetStrip, Complex.add_im] using hz
  have hqc : ContinuousOn q U :=
    (hg.continuousOn.comp (continuous_id.add continuous_const).continuousOn htr).div
      hg.continuousOn hgz
  have hmap : MapsTo q U ({1,-1} : Set ℂ) := by
    intro z hz
    have he : q z ^ 2 = 1 := by
      dsimp [q]
      rw [div_pow,hroot _ (htr _ hz),hroot _ hz,hper _ hz,div_self (hn _ hz)]
    have he' : q z ^ 2 = (1 : ℂ)^2 := by simpa using he
    have h := sq_eq_sq_iff_eq_or_eq_neg.mp he' 
    simpa only [mem_insert_iff, mem_singleton_iff] using h
  have hcv : Convex ℝ U := (convex_halfSpace_im_gt (-r)).inter (convex_halfSpace_im_lt r)
  have hdis : IsDiscrete ({1,-1} : Set ℂ) := ((finite_singleton (-1 : ℂ)).insert 1).isDiscrete
  refine ⟨q 0, hmap h0, fun z hz => ?_⟩
  have h := hcv.isPreconnected.constant_of_mapsTo hdis hqc hmap hz h0
  exact (div_eq_iff (hgz _ hz)).mp h

/-- The paired bond yields an analytic determinant-one normalization
on the original phase circle on a symmetric strip without bond zeros. -/
theorem jmPaired_normalization (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hreal : ∀ x : ℝ, jmPairedBond ℓ₁ ℓ₂ ℓ₃ β (x : ℂ) ≠ 0) :
    ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (analyticDetStrip (-r) r) ∧
      (∀ z ∈ analyticDetStrip (-r) r, g z ^ 2 = (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z).det) ∧
      (∀ z ∈ analyticDetStrip (-r) r, g z ≠ 0) ∧
      (∀ z ∈ analyticDetStrip (-r) r, g (z+(T : ℂ)) = g z) ∧
      (∀ z ∈ analyticDetStrip (-r) r, ((g z)⁻¹ • jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z).det = 1) ∧
      (∀ i j : Fin 2, AnalyticOnNhd ℂ (fun z => (g z)⁻¹ *
        jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z i j) (analyticDetStrip (-r) r)) := by
  let c := jmPairedBond ℓ₁ ℓ₂ ℓ₃ β
  let ξ : ℝ := T*β
  let : Fact (0 < T) := phasePeriod_pos
  have hc := jmPairedBond_entire ℓ₁ ℓ₂ ℓ₃ β
  have hper (z : ℂ) : c (z+(T : ℂ)) = c z := jmPairedBond_periodic ℓ₁ ℓ₂ ℓ₃ β z
  have hne : c 0 ≠ 0 := by simpa only [Complex.ofReal_zero] using hreal 0
  have hzero : (0 : ℂ) ∈ analyticDetStrip (-1) 1 := by norm_num [analyticDetStrip]
  obtain ⟨r,hr,hd⟩ := analyticDet_ne_zero_punctured_strip (p := T)
    (hc.mono (subset_univ _)) ⟨0,hzero,hne⟩ (γ := 0) (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
    (fun z _ => hper z)
  let U := analyticDetStrip (-r) r
  have hn (z : ℂ) (hz : z ∈ U) : c z ≠ 0 := by
    by_cases hi : z.im = 0
    · have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
      rw [he]
      exact hreal _
    · apply hd z
      · simpa only [sub_zero, abs_pos] using hi
      · simpa only [sub_zero] using (abs_lt.mpr hz)
  obtain ⟨b,hb,hbsq,-⟩ := analyticDetSquareRoot_double_period (p := T) (by linarith : -r < r)
    (hc.differentiableOn.mono (subset_univ _)) hn (fun z _ => hper z)
  obtain ⟨s,hs,hsg⟩ := jm_periodic_root_sign hr hb hbsq hn (fun z _ => hper z)
  let g := fun z => b z * conj (b (conj z-(ξ : ℂ)))
  have hg : AnalyticOnNhd ℂ g U := hb.mul (jm_conjShift_analytic ξ hb)
  have hgsq (z : ℂ) (hz : z ∈ U) : g z ^ 2 = (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z).det := by
    dsimp only [g]
    rw [mul_pow, ← map_pow, hbsq _ hz, hbsq _ (jm_conjShift_mem ξ hz), jmPairedNumerator_det]
  have hgn (z : ℂ) (hz : z ∈ U) : g z ≠ 0 := by
    intro he
    have hom := mul_ne_zero (hn z hz) ((map_ne_zero (starRingEnd ℂ)).2 (hn _ (jm_conjShift_mem ξ hz)))
    apply hom
    rw [← jmPairedNumerator_det ℓ₁ ℓ₂ ℓ₃ β E, ← hgsq _ hz, he]
    norm_num
  refine ⟨r,hr,g,hg,hgsq,hgn,?_,?_,?_⟩
  · intro z hz
    have hzt : conj z-(ξ : ℂ) ∈ U := jm_conjShift_mem ξ hz
    have hh : conj (z+(T : ℂ))-(ξ : ℂ) = (conj z-(ξ : ℂ))+(T : ℂ) := by
      simp only [map_add, Complex.conj_ofReal]
      ring
    dsimp only [g]
    rw [hsg _ hz, hh, hsg _ hzt, map_mul]
    have hs' : s * conj s = 1 := by
      rcases hs with h|h
      · simp [h]
      · change s = -1 at h
        simp [h]
    calc
      _ = (s*conj s)*(b z*conj (b (conj z-(ξ : ℂ)))) := by ring
      _ = _ := by rw [hs',one_mul]
  · intro z hz
    rw [Matrix.det_smul,Fintype.card_fin,← hgsq z hz,← mul_pow,inv_mul_cancel₀ (hgn z hz),one_pow]
  · intro i j
    have hi : AnalyticOnNhd ℂ (fun z => (g z)⁻¹) U := fun z hz => (hg z hz).inv (hgn z hz)
    exact hi.mul (jm_normBase_entry_analytic ℓ₁ ℓ₂ ℓ₃ β E i j)

/-- Integer right derivatives of a radians-parametrized normalization,
at points of a punctured neighborhood of the real axis. -/
def JMRadiansIntegerDerivatives (N : ℝ → ℝ) : Prop :=
  ∀ᶠ u in 𝓝[≠] 0, ∃ k : ℤ, HasDerivWithinAt N (k : ℝ) (Ioi u) u

/-- Passing to turns multiplies the integer right derivative by (2π).
A locally constant numerator/normalization log correction contributes
zero derivative; no integer assertion at the central phase is needed. -/
theorem jm_acceleration_of_locally_constant_correction {L N : ℝ → ℝ} {C : ℝ}
    (hc : L =ᶠ[𝓝 0] fun y => N (T*y)+C)
    (hN : JMRadiansIntegerDerivatives N) :
    JMLocalIntegerAcceleration L (2*Real.pi) := by
  have hT : 0 < T := phasePeriod_pos.out
  have hm : Tendsto (fun y : ℝ => T*y) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h : Continuous (fun y : ℝ => T*y) := continuous_const.mul continuous_id
      have ht : Tendsto (fun y : ℝ => T*y) (𝓝[≠] (0:ℝ)) (𝓝 (T*0)) :=
        (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using ht
    · filter_upwards [self_mem_nhdsWithin] with x hx
      show T*x ≠ 0
      exact mul_ne_zero hT.ne' hx
  obtain ⟨U,hU,hopen,h0⟩ := eventually_nhds_iff.mp hc
  have hU₀ : ∀ᶠ y : ℝ in 𝓝 0, y ∈ U := hopen.mem_nhds h0
  have hU' : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ∈ U := hU₀.filter_mono nhdsWithin_le_nhds
  unfold JMRadiansIntegerDerivatives at hN
  filter_upwards [hm.eventually hN, hU'] with x hx hxU
  obtain ⟨k,hk⟩ := hx
  have hi : HasDerivWithinAt (fun y : ℝ => T*y) T (Ioi x) x := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id x).const_mul T).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ => T*y) (Ioi x) (Ioi (T*x)) :=
    fun y hy => mul_lt_mul_of_pos_left hy hT
  have hd : HasDerivWithinAt (fun y : ℝ => N (T*y)+C) ((k:ℝ)*T) (Ioi x) x :=
    (hk.comp x hi hmaps).add_const C
  have hloc : ∀ᶠ y : ℝ in 𝓝 x, y ∈ U := hopen.mem_nhds hxU
  have he : L =ᶠ[𝓝[Ioi x] x] fun y => N (T*y)+C :=
    (hloc.filter_mono nhdsWithin_le_nhds).mono hU
  exact ⟨k, (hd.congr_of_eventuallyEq he (hU x hxU)).derivWithin (uniqueDiffWithinAt_Ioi x)⟩

/-- The holomorphic square-root-normalized cocycle. -/
def jmSqrtNormalized (A : ℂ → TransferMatrix) (g : ℂ → ℂ) (z : ℂ) : TransferMatrix :=
  (g z)⁻¹ • A z

theorem jmSqrtNormalized_per {r : ℝ} {A : ℂ → TransferMatrix} {g : ℂ → ℂ}
    (hA : ∀ z ∈ analyticDetStrip (-r) r, A (z+(T : ℂ)) = A z)
    (hg : ∀ z ∈ analyticDetStrip (-r) r, g (z+(T : ℂ)) = g z) :
    ∀ z ∈ analyticDetStrip (-r) r, jmSqrtNormalized A g (z+(T : ℂ)) =
      jmSqrtNormalized A g z := by
  intro z hz
  simp only [jmSqrtNormalized, hA z hz, hg z hz]

/-- Exact finite-product modulus normalization yields the explicit
horizontal logarithmic determinant correction to the Lyapunov exponent. -/
theorem jmSqrtNormalized_exponent {r : ℝ} (_hr : 0 < r)
    (A : ℂ → TransferMatrix) (g : ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip (-r) r))
    (hg : AnalyticOnNhd ℂ g (analyticDetStrip (-r) r))
    (hper : ∀ z ∈ analyticDetStrip (-r) r, A (z+(T : ℂ)) = A z)
    (hgper : ∀ z ∈ analyticDetStrip (-r) r, g (z+(T : ℂ)) = g z)
    (hgn : ∀ z ∈ analyticDetStrip (-r) r, g z ≠ 0)
    (hgsq : ∀ z ∈ analyticDetStrip (-r) r, g z ^ 2 = (A z).det)
    (ξ : ℝ) {ε : ℝ} (he : ε ∈ Ioo (-r) r) :
    analyticShiftLyapunov (jmSqrtNormalized A g) ξ ε
      (jmSqrtNormalized_per hper hgper) =
      analyticShiftLyapunov A ξ ε hper -
        horizontalPhaseMean (fun z => Real.log ‖(A z).det‖) ε/2 := by
  let B := jmSqrtNormalized A g
  let hp := jmSqrtNormalized_per hper hgper
  let CA := analyticShiftCircleTransfer A ε he hper
  let CB := analyticShiftCircleTransfer B ε he hp
  let ω : 𝕋 := (ξ : 𝕋)
  let τ : ℝ → ℂ := fun t => (t : ℂ)+(ε : ℂ)*Complex.I
  have hτ (t : ℝ) : τ t ∈ analyticDetStrip (-r) r := by
    simpa [τ, analyticDetStrip, Complex.mul_im] using he
  have hga : Function.Periodic (g ∘ τ) T := by
    intro t
    change g (((t+T : ℝ) : ℂ)+(ε : ℂ)*Complex.I) = g (τ t)
    rw [Complex.ofReal_add, add_right_comm]
    exact hgper _ (hτ t)
  let G : 𝕋 → ℂ := hga.lift
  have hB : AnalyticOnNhd ℂ B (analyticDetStrip (-r) r) := by
    intro z hz
    exact ((hg z hz).inv (hgn z hz)).smul (hA z hz)
  have hBdet (z : ℂ) (hz : z ∈ analyticDetStrip (-r) r) : (B z).det = 1 := by
    dsimp only [B, jmSqrtNormalized]
    rw [Matrix.det_smul, Fintype.card_fin, ← hgsq z hz, ← mul_pow, inv_mul_cancel₀ (hgn z hz), one_pow]
  have hAdet : ∃ z ∈ analyticDetStrip (-r) r, (A z).det ≠ 0 :=
    ⟨τ 0, hτ 0, by rw [← hgsq _ (hτ 0)]; exact pow_ne_zero _ (hgn _ (hτ 0))⟩
  have hBd : ∃ z ∈ analyticDetStrip (-r) r, (B z).det ≠ 0 :=
    ⟨τ 0, hτ 0, by rw [hBdet _ (hτ 0)]; exact one_ne_zero⟩
  have ha (φ : 𝕋) : G φ ≠ 0 := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    change hga.lift (t : 𝕋) ≠ 0
    rw [Function.Periodic.lift_coe]
    exact hgn _ (hτ t)
  have hs (φ : 𝕋) : G φ ^ 2 = (CA φ).det := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    change hga.lift (t : 𝕋)^2 = (analyticShiftCircleTransfer A ε he hper (t : 𝕋)).det
    rw [Function.Periodic.lift_coe, analyticShiftCircleTransfer_repr]
    exact hgsq _ (hτ t)
  have hb : CB = fun φ => (G φ)⁻¹ • CA φ := by
    funext φ
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    change analyticShiftCircleTransfer B ε he hp (t : 𝕋) =
      (hga.lift (t : 𝕋))⁻¹ • analyticShiftCircleTransfer A ε he hper (t : 𝕋)
    rw [Function.Periodic.lift_coe, analyticShiftCircleTransfer_repr, analyticShiftCircleTransfer_repr]
    rfl
  obtain ⟨hne,hi⟩ := analyticShiftCircleTransfer_log_det_hypotheses hA hAdet he hper
  let d := ∫ φ, Real.log ‖(CA φ).det‖ ∂μ₀
  have hm (n : ℕ) :
      jacobiCocycleLogMean CB ω n = jacobiCocycleLogMean CA ω n - (n:ℝ)*d/2 := by
    rw [hb, analyticDetJacobiLogMean_eq CA G ω n ha hs]
    exact avalancheNormalize_logMean CA ω (analyticShiftCircleTransfer_continuous hA he hper) hne hi n
  have hAT : Tendsto (fun n => jacobiCocycleLogMean CA ω n/(n:ℝ)) atTop
      (𝓝 (analyticShiftLyapunov A ξ ε hper)) :=
    analyticShiftLyapunov_tendsto hA hAdet ξ he hper
  have hBT : Tendsto (fun n => jacobiCocycleLogMean CB ω n/(n:ℝ)) atTop
      (𝓝 (analyticShiftLyapunov B ξ ε hp)) :=
    analyticShiftLyapunov_tendsto hB hBd ξ he hp
  have hCT : Tendsto (fun n => jacobiCocycleLogMean CB ω n/(n:ℝ)) atTop
      (𝓝 (analyticShiftLyapunov A ξ ε hper - d/2)) := by
    apply (hAT.sub_const (d/2)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hm, sub_div]
    field_simp
  have hd : d = horizontalPhaseMean (fun z => Real.log ‖(A z).det‖) ε := by
    unfold d
    rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage PhasePeriod 0,
      zero_add,intervalIntegral.integral_of_le phasePeriod_pos.out.le,horizontalPhaseMean,
      integral_Icc_eq_integral_Ioc]
    simp only [PhasePeriod, smul_eq_mul, CA, analyticShiftCircleTransfer_repr]
  exact (tendsto_nhds_unique hBT hCT).trans (by rw [hd])

/-- No clipping is needed on the compact fundamental rectangle when
the holomorphic scalar is nonzero throughout the closed substrip. -/
private theorem jm_logNormMean_convex {a b : ℝ} {F : ℂ → ℂ}
    (hab : a ≤ b) (hA : AnalyticOnNhd ℂ F {z : ℂ | z.im ∈ Icc a b})
    (hper : ∀ z : ℂ, z.im ∈ Icc a b → F (z+(T : ℂ)) = F z)
    (hn : ∀ z : ℂ, z.im ∈ Icc a b → F z ≠ 0) :
    ConvexOn ℝ (Icc a b) (horizontalPhaseMean (fun z => Real.log ‖F z‖)) := by
  let f : ℝ × ℝ → ℂ := fun u => (u.1 : ℂ)+(u.2 : ℂ)*Complex.I
  let K := f '' (Icc 0 T ×ˢ Icc a b)
  have hf : Continuous f := by unfold f; fun_prop
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hf
  have hKne : K.Nonempty := ⟨f (0,a), ⟨(0,a), ⟨⟨le_rfl, phasePeriod_pos.out.le⟩, le_rfl, hab⟩,rfl⟩⟩
  have hsub : K ⊆ {z : ℂ | z.im ∈ Icc a b} := by
    rintro z ⟨⟨x,y⟩,⟨-,hy⟩,rfl⟩
    simpa [f, Complex.mul_im] using hy
  obtain ⟨w,hw,hmin⟩ := hK.exists_isMinOn hKne (hA.continuousOn.norm.mono hsub)
  have hη : 0 < ‖F w‖ := norm_pos_iff.mpr (hn w (hsub hw))
  apply (convexOn_horizontalPhaseMean_analytic_logNorm_clip_Icc hab hη hA hper).congr
  intro y hy
  unfold horizontalPhaseMean
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have ht' : (t : ℂ)+(y : ℂ)*Complex.I ∈ K := ⟨(t,y), ⟨ht,hy⟩,rfl⟩
  dsimp only
  rw [max_eq_right (hmin ht')]

private theorem jm_logNormMean_midpoint {a : ℝ} {F : ℂ → ℂ}
    (ha : 0 ≤ a) (hA : AnalyticOnNhd ℂ F {z : ℂ | z.im ∈ Icc (-a) a})
    (hp : ∀ z : ℂ, z.im ∈ Icc (-a) a → F (z+(T : ℂ)) = F z)
    (hn : ∀ z : ℂ, z.im ∈ Icc (-a) a → F z ≠ 0)
    {y : ℝ} (hy : y ∈ Icc (-a) a) :
    let L := horizontalPhaseMean (fun z => Real.log ‖F z‖)
    L y+L (-y) = 2*L 0 := by
  let L := horizontalPhaseMean (fun z => Real.log ‖F z‖)
  let G := fun z => (F z)⁻¹
  have hG : AnalyticOnNhd ℂ G {z : ℂ | z.im ∈ Icc (-a) a} :=
    fun z hz => (hA z hz).inv (hn z hz)
  have h₁ : ConvexOn ℝ (Icc (-a) a) L :=
    jm_logNormMean_convex (by linarith) hA hp hn
  have h₂ : ConvexOn ℝ (Icc (-a) a) (fun ε => -L ε) := by
    apply (jm_logNormMean_convex (by linarith) hG
      (fun z hz => by simp only [G, hp z hz]) (fun z hz => inv_ne_zero (hn z hz))).congr
    intro ε _
    simp only [horizontalPhaseMean, G, norm_inv, Real.log_inv, integral_neg, mul_neg, L]
  have hny : -y ∈ Icc (-a) a := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hhalf : 0 ≤ (1/2 : ℝ) := by norm_num
  have hsum : (1/2 : ℝ)+1/2 = 1 := by norm_num
  have hu := h₁.2 hy hny hhalf hhalf hsum
  have hv := h₂.2 hy hny hhalf hhalf hsum
  have he : (1/2:ℝ)*y+(1/2:ℝ)*(-y) = 0 := by ring
  simp only [smul_eq_mul, he] at hu hv
  change L y + L (-y) = 2*L 0
  linarith only [hu,hv]

private theorem jm_periodic_integral_shift {f : ℝ → ℝ} (hp : Function.Periodic f T) (s : ℝ) :
    (∫ t in Icc 0 T, f (t+s)) = ∫ t in Icc 0 T, f t := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le phasePeriod_pos.out.le,
    ← intervalIntegral.integral_of_le phasePeriod_pos.out.le]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T s,
    hp.intervalIntegral_add_eq s 0, zero_add]

private theorem jm_detLog_pair (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) {r : ℝ}
    (hn : ∀ z ∈ analyticDetStrip (-r) r, jmPairedBond ℓ₁ ℓ₂ ℓ₃ β z ≠ 0)
    {y : ℝ} (hy : y ∈ Ioo (-r) r) :
    let L := horizontalPhaseMean (fun z => Real.log ‖jmPairedBond ℓ₁ ℓ₂ ℓ₃ β z‖)
    horizontalPhaseMean (fun z => Real.log ‖(jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z).det‖) y
      = L y+L (-y) := by
  let c := jmPairedBond ℓ₁ ℓ₂ ℓ₃ β
  let ξ : ℝ := T*β
  let W (v t : ℝ) := (t : ℂ)+(v : ℂ)*Complex.I
  let f (v t : ℝ) := Real.log ‖c (W v t)‖
  have hW (v : ℝ) (hv : v ∈ Ioo (-r) r) (t : ℝ) : W v t ∈ analyticDetStrip (-r) r := by
    simpa [W, analyticDetStrip, Complex.mul_im] using hv
  have hc := jmPairedBond_entire ℓ₁ ℓ₂ ℓ₃ β
  have hF (v : ℝ) (hv : v ∈ Ioo (-r) r) : Continuous (f v) := by
    have hw : Continuous (W v) := by unfold W; fun_prop
    have hcw : Continuous (c ∘ W v) := hc.continuousOn.comp_continuous hw (fun _ => mem_univ _)
    exact hcw.norm.log (fun t => norm_ne_zero_iff.mpr (hn _ (hW v hv t)))
  have hny : -y ∈ Ioo (-r) r := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hi (v : ℝ) (hv : v ∈ Ioo (-r) r) : IntegrableOn (f v) (Icc 0 T) :=
    (hF v hv).continuousOn.integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun t => f (-y) (t+(-ξ))) (Icc 0 T) :=
    ((hF (-y) hny).comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hp : Function.Periodic (f (-y)) T := by
    intro t
    have he : W (-y) (t+T) = W (-y) t+(T : ℂ) := by
      simp [W, Complex.ofReal_add, add_right_comm]
    simp only [f, he, c, jmPairedBond_periodic]
  have hpair (t : ℝ) : Real.log ‖(jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E (W y t)).det‖ =
      f y t + f (-y) (t+(-ξ)) := by
    have hW' : conj (W y t)-(ξ : ℂ) = W (-y) (t+(-ξ)) := by
      simp only [W, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_add, Complex.ofReal_neg]
      ring
    rw [jmPairedNumerator_det, show ((T*β : ℝ) : ℂ) = (ξ : ℂ) from rfl, hW',
      Complex.norm_mul, Complex.norm_conj, Real.log_mul (norm_ne_zero_iff.mpr (hn _ (hW y hy t)))
        (norm_ne_zero_iff.mpr (hn _ (hW (-y) hny (t+(-ξ)))))]
  change (T⁻¹ * ∫ t in Icc 0 T, Real.log ‖(jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E (W y t)).det‖) =
    T⁻¹*(∫ t in Icc 0 T, f y t) + T⁻¹*(∫ t in Icc 0 T, f (-y) t)
  simp_rw [hpair]
  rw [integral_add (hi y hy) hj, jm_periodic_integral_shift hp, mul_add]

/-- The determinant log correction is constant near the real axis: it is
the sum of the forward bond logarithmic means at opposite heights. -/
theorem jmPaired_detLogMean_const (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) {r : ℝ}
    (hr : 0 < r)
    (hn : ∀ z ∈ analyticDetStrip (-r) r, jmPairedBond ℓ₁ ℓ₂ ℓ₃ β z ≠ 0)
    {y : ℝ} (hy : y ∈ Icc (-(r/2)) (r/2)) :
    horizontalPhaseMean (fun z => Real.log ‖(jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z).det‖) y =
      horizontalPhaseMean (fun z => Real.log ‖(jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z).det‖) 0 := by
  have h₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have h₁ : y ∈ Ioo (-r) r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [jm_detLog_pair ℓ₁ ℓ₂ ℓ₃ β E hn h₁, jm_detLog_pair ℓ₁ ℓ₂ ℓ₃ β E hn h₀]
  have hm := jm_logNormMean_midpoint (a := r/2) (by positivity)
    ((jmPairedBond_entire ℓ₁ ℓ₂ ℓ₃ β).mono (subset_univ _))
    (fun z _ => jmPairedBond_periodic ℓ₁ ℓ₂ ℓ₃ β z)
    (fun z hz => hn z ⟨by linarith [hz.1], by linarith [hz.2]⟩) hy
  rw [neg_zero]
  exact hm.trans (two_mul _)

theorem jmPairedNumerator_analytic (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (r : ℝ) :
    AnalyticOnNhd ℂ (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E) (analyticDetStrip (-r) r) := by
  have hp : AnalyticOnNhd ℂ (fun z => fun i j : Fin 2 => jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z i j)
      (analyticDetStrip (-r) r) :=
    analyticOnNhd_pi_iff.mpr (fun i => analyticOnNhd_pi_iff.mpr (fun j =>
      jm_normBase_entry_analytic ℓ₁ ℓ₂ ℓ₃ β E (r := r) i j))
  let L : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] TransferMatrix :=
    ⟨⟨fun x => x, fun x y => rfl⟩, fun c x => rfl⟩
  let Lc : (Fin 2 → Fin 2 → ℂ) →L[ℂ] TransferMatrix := ⟨L,L.continuous_of_finiteDimensional⟩
  intro z hz
  exact (Lc.analyticAt _).comp (hp z hz)

private theorem jm_pairedShift_raw_eq (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    {r : ℝ} (y : ℝ) (hy : T*y ∈ Ioo (-r) r) :
    analyticShiftLyapunov (l := -r) (r := r) (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E)
        (T*β) (T*y) (fun z _ => jm_normBase_per ℓ₁ ℓ₂ ℓ₃ β E z) =
      jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E y := by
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
  change jmTransfer ℓ₁ ℓ₂ ℓ₃ β E (((t : ℂ)+(T*y : ℝ)*Complex.I)/(T : ℂ)) =
    jmTransfer ℓ₁ ℓ₂ ℓ₃ β E ((t : ℂ)/(T : ℂ)+(y : ℂ)*Complex.I)
  congr 1
  push_cast
  field_simp [jmNorm_period_ne]

/-- The normalized exponent in *radians*, with the original rotation
frequency (not a doubled-circle rotation). -/
def jmPairedNormalizedLyapunov (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) (r : ℝ) (g : ℂ → ℂ)
    (hgper : ∀ z ∈ analyticDetStrip (-r) r, g (z+(T : ℂ)) = g z) (ε : ℝ) : ℝ :=
  analyticShiftLyapunov (jmSqrtNormalized (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E) g)
    (T*β) ε (jmSqrtNormalized_per (fun z _ => jm_normBase_per ℓ₁ ℓ₂ ℓ₃ β E z) hgper)

/-- For couplings whose bond has no real zero, the `SL(2,ℂ)` acceleration theorem
applies to the analytic determinant-one normalisation and gives the integer acceleration
of the undivided shifted exponent. -/
theorem jmAcceleration_from_paired_normalized (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hreal : ∀ x : ℝ, jmPairedBond ℓ₁ ℓ₂ ℓ₃ β (x : ℂ) ≠ 0) :
    ∃ r > 0, ∃ g : ℂ → ℂ, ∃ hgper : ∀ z ∈ analyticDetStrip (-r) r, g (z+(T : ℂ)) = g z,
      (∀ z ∈ analyticDetStrip (-r) r,
        (jmSqrtNormalized (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E) g z).det = 1) ∧
      AnalyticOnNhd ℂ (jmSqrtNormalized (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E) g)
        (analyticDetStrip (-r) r) ∧
      (JMRadiansIntegerDerivatives (jmPairedNormalizedLyapunov ℓ₁ ℓ₂ ℓ₃ β E r g hgper) →
        JMLocalIntegerAcceleration (jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E) (2*Real.pi)) := by
  obtain ⟨r,hr,g,hg,hgsq,hgn,hgp,hdet,-⟩ := jmPaired_normalization ℓ₁ ℓ₂ ℓ₃ β E hreal
  let A := jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E
  let L := jmPairedNormalizedLyapunov ℓ₁ ℓ₂ ℓ₃ β E r g hgp
  let corr := horizontalPhaseMean (fun z => Real.log ‖(A z).det‖) 0 / 2
  have hA : AnalyticOnNhd ℂ A (analyticDetStrip (-r) r) :=
    jmPairedNumerator_analytic ℓ₁ ℓ₂ ℓ₃ β E r
  have hN : AnalyticOnNhd ℂ (jmSqrtNormalized A g) (analyticDetStrip (-r) r) :=
    fun z hz => ((hg z hz).inv (hgn z hz)).smul (hA z hz)
  refine ⟨r,hr,g,hgp,hdet,hN,fun hquant => ?_⟩
  apply jm_acceleration_of_locally_constant_correction (L := jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E)
    (N := L) (C := corr) ?_ hquant
  have hc : Continuous (fun y : ℝ => T*y) := continuous_const.mul continuous_id
  have hh : ∀ᶠ y : ℝ in 𝓝 0, T*y ∈ Ioo (-(r/2)) (r/2) := by
    apply hc.continuousAt.eventually
    have h0 : T*0 ∈ Ioo (-(r/2)) (r/2) := by
      rw [mul_zero]
      exact ⟨by linarith,by linarith⟩
    exact Ioo_mem_nhds h0.1 h0.2
  have hn (z : ℂ) (hz : z ∈ analyticDetStrip (-r) r) :
      jmPairedBond ℓ₁ ℓ₂ ℓ₃ β z ≠ 0 := by
    intro h
    have he := hgsq z hz
    rw [jmPairedNumerator_det, h, zero_mul] at he
    exact (pow_ne_zero _ (hgn z hz)) he
  filter_upwards [hh] with y hy
  have hy' : T*y ∈ Ioo (-r) r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have he := jmSqrtNormalized_exponent hr A g hA hg
    (fun z _ => jm_normBase_per ℓ₁ ℓ₂ ℓ₃ β E z) hgp hgn hgsq (T*β) hy'
  change L (T*y) = _ at he
  rw [jm_pairedShift_raw_eq ℓ₁ ℓ₂ ℓ₃ β E y hy'] at he
  have hC := jmPaired_detLogMean_const ℓ₁ ℓ₂ ℓ₃ β E hr hn
    (show T*y ∈ Icc (-(r/2)) (r/2) from ⟨hy.1.le,hy.2.le⟩)
  change horizontalPhaseMean (fun z => Real.log ‖(A z).det‖) (T*y) =
    horizontalPhaseMean (fun z => Real.log ‖(A z).det‖) 0 at hC
  rw [hC] at he
  change jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E y =
      L (T*y) + horizontalPhaseMean (fun z => Real.log ‖(A z).det‖) 0 / 2
  linarith only [he]

end ExtendedHarper
