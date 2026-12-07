import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import ExtendedHarper.GapTestAssembly
import ExtendedHarper.FiniteSquareLimit
import ExtendedHarper.HarmonicSchur
import ExtendedHarper.JacobiOperator
import ExtendedHarper.DividedTransfer
import ExtendedHarper.VacancyMode
import ExtendedHarper.QuadrantPairing
import ExtendedHarper.HeightDerivative
import ExtendedHarper.RowGauge
import ExtendedHarper.RowResponse
import ExtendedHarper.JMRegions
import ExtendedHarper.Tridiagonal
import ExtendedHarper.WeakEdgesLocal
import ExtendedHarper.ReflectedOperator
import ExtendedHarper.ComplexLift
import ExtendedHarper.CrossingImplicit
import ExtendedHarper.FinitePath
import ExtendedHarper.FloorBridge
import ExtendedHarper.StrictHeight
import ExtendedHarper.EffectivePair
import ExtendedHarper.ExponentialTails
import ExtendedHarper.GuardLeakage
import ExtendedHarper.ParityReduction
import ExtendedHarper.ScalarThouless
import ExtendedHarper.AxialSignReduction
import ExtendedHarper.FiniteMinMax
import ExtendedHarper.GuardCofactor
import ExtendedHarper.OffRealTransferBound
import ExtendedHarper.PhaseLiftEstimates
import ExtendedHarper.RealBoundary
import ExtendedHarper.SignTransport
import ExtendedHarper.ScalarThoulessLimit
import ExtendedHarper.FloorAssembly
import ExtendedHarper.AnalyticDetSquareRoot
import ExtendedHarper.JMLargeShift
import ExtendedHarper.ScalarThoulessIntegral
import ExtendedHarper.JMPeriodTrace
import ExtendedHarper.AmplitudeCofactor
import ExtendedHarper.JMLargeShiftLyapunov
import ExtendedHarper.JMMahlerEnvelope
import ExtendedHarper.ResponseCone
import ExtendedHarper.JMTraceRadius
import ExtendedHarper.JMTraceTruncation
import ExtendedHarper.JMFiniteSlopes
import ExtendedHarper.JMLaurentEnvelope
import ExtendedHarper.JMRegularityReduction
import ExtendedHarper.JMAcceleration
import ExtendedHarper.JMDichotomyResolvent
import ExtendedHarper.ResponseWaveBasis
import ExtendedHarper.AmplitudeParity
import ExtendedHarper.ResponseLiftBounds
import ExtendedHarper.JMSL2Acceleration
import ExtendedHarper.JMNormalizationBridge
import ExtendedHarper.JMDichotomyGauge
import ExtendedHarper.WeakGapFilling
import ExtendedHarper.CrossingQuadraticGraph
import ExtendedHarper.TransferHilbertEnergy
import ExtendedHarper.ResponseSpliceError
import ExtendedHarper.ResponseComplexSchur
import ExtendedHarper.ResponseRetainedDefect
import ExtendedHarper.JMPhysicalAcceleration
import ExtendedHarper.JMRegularTrace
import ExtendedHarper.AxialCouplingReduction
import ExtendedHarper.AnalyticJointLyapunovContinuity
import ExtendedHarper.JMDenseExtension
import ExtendedHarper.ParitySquareFloor
import ExtendedHarper.JMInvariantSplittingDichotomy
import ExtendedHarper.JMRealFormula
import ExtendedHarper.JMBoundedStrip
import ExtendedHarper.JMRegularProjectorDamped
import ExtendedHarper.JMProjectorLimit
import ExtendedHarper.JMParameterLogMean
import ExtendedHarper.JMShiftedFourierPerturbation
import ExtendedHarper.JMSplittingPositiveGrowth
import ExtendedHarper.ResponseGapResolvent
import ExtendedHarper.ResponseSourceProfile
import ExtendedHarper.ResponseComplexRemainder
import ExtendedHarper.ResponseComplexBranch
import ExtendedHarper.ValueOnSpectrum
import ExtendedHarper.FloorClosedRegions
import ExtendedHarper.ResponseUniformDiagonal
import ExtendedHarper.ResponseUniformGrowth
import ExtendedHarper.VacancyHeight
import ExtendedHarper.BoundedComponentLabel
import ExtendedHarper.ChosenRestoringPath
import ExtendedHarper.RationalPotentialLowerReal
import ExtendedHarper.RationalPotentialUpperReal
import ExtendedHarper.RestoringLayerStack
import ExtendedHarper.AxialChambersHeightExample
import ExtendedHarper.FluxLift
import ExtendedHarper.WeakGapCentreSign
import ExtendedHarper.WeakGapEdges
import ExtendedHarper.WeakGapResponseDiagonal
import ExtendedHarper.WeakGapLyapunovGrowth

/-! Theorem 1.1 and the results of §§3–6 and Appendix A in their final form, assembled
from the section-level proofs. `MainResults` lists them in the order of the paper. -/

noncomputable section
namespace ExtendedHarper

open Set Filter MeasureTheory Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-- The full-strength sign identity (6.1) for every restoring path with `A ≠ 0`. -/
theorem restoringMirrorSign : RestoringSignTransport :=
  restoringSign_of_inputs restoringFloor_all
    weakSignInputs

/-- Theorem 1.1 in its printed form (the gap test, `GapTest`): for every choice of a
largest entry, opening and closing at each label, and exhaustion and uniqueness of the
labels of bounded gaps. -/
theorem extendedHarper_gap_test : GapTest :=
  gapLaw_of_floor_and_seed restoringFloor_all
    weakSignInputs

/-- Theorem 1.1, with the test polynomial written in closed form (`GapLaw`, using
`mark`); equivalent to the printed form by `gapTest_iff_gapLaw`. -/
theorem extendedHarper_theorem_1_1 : GapLaw :=
  gapTest_iff_gapLaw.mp extendedHarper_gap_test

/-- Each bounded connected component is the open interval between
the quantile edges at its unique label. -/
theorem extendedHarper_bounded_component_label
    (α : ℝ) (hα : Irrational α) (t : Hoppings) {E : ℝ}
    (hE : E ∉ realSpectrum (hamiltonian α t))
    (hlo : BddBelow (connectedComponentIn (realSpectrum (hamiltonian α t))ᶜ E))
    (hhi : BddAbove (connectedComponentIn (realSpectrum (hamiltonian α t))ᶜ E)) :
    let H := hamiltonian α t
    ∃! label : ℤ × ℤ, 0 < filling α label ∧ filling α label < 1 ∧
      connectedComponentIn (realSpectrum H)ᶜ E =
        Ioo (leftEdge H (filling α label)) (rightEdge H (filling α label)) :=
  boundedComponent_label extendedHarper_gap_test α hα t hE hlo hhi

/-- The all-phase Green and real Lyapunov estimates for a specified
crossing centre. At any fixed `δ`, the estimate with `δ/2` supplies a
complex neighbourhood of the entire real interval for `δ`. -/
def WeakResponseAt (α C D x y : ℝ) (n m : ℤ) (e : ℝ → ℝ) : Prop :=
  let h := m.natAbs
  let A := leadingAmplitude α n m C D x y
  let vel := responseVelocity α C n m
  ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ K ≥ 0, ∀ᶠ s : ℝ in 𝓝[>] 0,
    let μ := |A| * s^h
    (∀ (X : ℂ), |X.re| ≤ 1-δ → |X.im| ≤ 1/4 → ∀ φ : ℝ,
      let E := (e s : ℂ)+(μ : ℂ)*X
      let J := diagonalJacobiOperator α (restoringHops C D x y s) (φ : AddCircle PhasePeriod)
      E ∉ spectrum ℂ J ∧
      ‖resolvent J E rowOrigin 0 -
        (-(X+((A / |A| : ℝ) : ℂ)*(Real.cos ((m : ℝ)*φ) : ℂ)) /
          ((vel : ℂ)*responseBranch X))‖ ≤ K*s) ∧
    (∀ X : ℝ, |X| ≤ 1-δ →
      |physicalDividedLyapunov α C D x y s ((e s+μ*X : ℝ) : ℂ) -
        μ/vel*Real.sqrt (1-X^2)| ≤ K*s^(h+1))

theorem weakGap_response
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    WeakResponseAt α C D x y n m e := by
  unfold WeakResponseAt
  intro h A vel
  intro δ hδ
  have ha : 0 ≤ 1-δ := sub_nonneg.mpr hδ.2.le
  have ha₁ : 1-δ < 1 := sub_lt_self _ hδ.1
  obtain ⟨G,hG,hgreen⟩ := uniform_diagonal_from_weak_edges α hα n m hh
    C D x y hC hD hx u v huv hp hN₀ hN₁ hA e t he ht heA htA htuned
    (1-δ) (1/4) ha ha₁ (by norm_num)
  obtain ⟨L,hL,hLy⟩ := lyapunov_uniform_of_graph α hα n m hh
    C D x y hC hD hx u v huv hp hN₀ hN₁ hA e t he ht heA htA htuned (1-δ) ha ha₁
  refine ⟨G+L,add_nonneg hG hL,?_⟩
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  filter_upwards [hgreen,hLy,hpos] with s hg hl hs
  constructor
  · intro X hX hXi φ
    obtain ⟨hZ,herr⟩ := hg X hX hXi φ
    have htransport := reflectedRow_spectrum_and_green α C D x y s φ hC.ne' huv hp
    have hz := htransport.2 _ hZ 0
    change resolvent (reflectedRow α C D x y s φ u v)
      ((e s : ℂ)+((|A| * s^h : ℝ) : ℂ)*X) rowOrigin 0 =
      resolvent (diagonalJacobiOperator α (restoringHops C D x y s) (φ : AddCircle PhasePeriod))
      ((e s : ℂ)+((|A| * s^h : ℝ) : ℂ)*X) rowOrigin 0 at hz
    refine ⟨htransport.1 ▸ hZ,?_⟩
    rw [← hz]
    exact herr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hs.le)
  · intro X hX
    exact (hl X hX).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hG) (pow_nonneg hs.le _))

/-- The signed real coefficient equals the printed unpaired product
for either ordering of the roots. The mark tests are exactly its zeros. -/
theorem leadingReflectionCoefficient
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (u v : ℂ)
    (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ)) :
    let h := m.natAbs
    let R := 1-n
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    let θ := Reflection.midpointAngle w R h
    let A := leadingAmplitude α n m C D x y
    (A : ℂ) =
      (∏ j ∈ Finset.range h, Reflection.markFactor u v y (θ j)) /
        ((∏ j ∈ Finset.range (h-1),
          (E₀-rowFreeEnergy w R h C ((j : ℤ)+1)) : ℝ) : ℂ) ∧
    (A = 0 ↔ ∃ j < h, Reflection.restoredMark x y (C*D) (θ j) = 0) := by
  intro h R w E₀ θ A
  have hq := forwardQuotient_free_eq_leadingAmplitude α n m C D x y u v huv hp
  change forwardQuotient α C y 0 0 R h u v E₀ = (A : ℂ) at hq
  have hmid (j : ℕ) :
      pathForward α y 0 R h u v (j : ℤ) = Reflection.markFactor u v y (θ j) := by
    change pathForward α y 0 R h u v (j : ℤ) =
      Reflection.markFactor u v y (Reflection.midpointAngle (Real.pi*α) R h j)
    unfold pathForward pathMomentum harmonicMomentum Reflection.midpointAngle
    push_cast
    congr 1
    ring
  constructor
  · rw [← hq, forwardQuotient, forwardQuotient_free_denominator,
      Fin.prod_univ_eq_prod_range (fun j : ℕ =>
        pathForward α y 0 R h u v (j : ℤ)) h]
    simp_rw [hmid]
    rfl
  · have hm := leadingAmplitude_ne_zero_iff α hα n m C D x y hC.ne'
    change A ≠ 0 ↔ ∀ j < h, Reflection.restoredMark x y (C*D) (θ j) ≠ 0 at hm
    constructor
    · intro hz
      by_contra! hnone
      exact (hm.mpr hnone) hz
    · rintro ⟨j,hj,hz⟩
      by_contra hn
      exact (hm.mp hn j hj) hz

/-- The printed restoring-path vacancy and strict height law. -/
theorem restoringVacancy_height
    {α C D x y τ : ℝ} (hα : Irrational α)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hτ : τ ≤ 0)
    {l r : ℝ} (hlr : l < r) :
    let H t := hamiltonian α (restoringHops C D x y (Real.exp t))
    let hH t := hamiltonian_selfAdjoint α (restoringHops C D x y (Real.exp t))
    let U := siteLogPotential (siteEnergyMeasure (H τ) (hH τ))
    (l : ℂ) ∈ spectrum ℂ (H τ) → (r : ℂ) ∈ spectrum ℂ (H τ) →
    (∀ e ∈ Ioo l r, (e : ℂ) ∉ spectrum ℂ (H τ)) →
    ∃ E ∈ Ioo l r, IsMaxOn U (Icc l r) E ∧
      (∀ e ∈ Ioo l r, IsMaxOn U (Icc l r) e → e = E) ∧
      (Real.log C : EReal) < U E ∧
      ∃ v : Plane, PlaneVacancyMode (H τ) (E : ℂ) v ∧
        ((E : ℂ) • v-H τ v : Plane) = origin ∧
        (∀ w : Plane, ((E : ℂ) • w-H τ w : Plane) = origin → w = v) ∧
        (∀ e ∈ Ioo l r, ∀ w, PlaneVacancyMode (H τ) (e : ℂ) w →
          e = E ∧ ∃ a : ℂ, a ≠ 0 ∧ w = a • v) ∧
        ∃ F : ℝ → ℝ, F τ = E ∧ ContDiffAt ℝ 1 F τ ∧
          (∀ᶠ t in 𝓝 τ, (F t : ℂ) ∉ spectrum ℂ (H t) ∧ planeRealGreen (H t) (F t) = 0) ∧
          let rate := 2 * ((∑' p : Site, printedQuadrantWeight p * ‖v p‖^2) /
            (∑' p : Site, ‖v p‖^2))
          HasDerivAt (fun t => gapLogPotential (H t) (hH t) (F t) - Real.log C) rate τ ∧
          0 < rate ∧ rate < 2 ∧
          ∀ (L R : ℝ → ℝ), ContinuousAt L τ → ContinuousAt R τ →
            L τ = l → R τ = r →
            (∀ᶠ t in 𝓝 τ, t ≤ 0 →
              (L t : ℂ) ∈ spectrum ℂ (H t) ∧ (R t : ℂ) ∈ spectrum ℂ (H t) ∧
              (∀ e ∈ Ioo (L t) (R t), (e : ℂ) ∉ spectrum ℂ (H t))) →
            ∀ᶠ t in 𝓝 τ, t ≤ 0 → F t ∈ Ioo (L t) (R t) ∧
              IsMaxOn (siteLogPotential (siteEnergyMeasure (H t) (hH t))) (Icc (L t) (R t)) (F t) :=
  restoringVacancy_height_proposition restoringFloor_all hα hC hD hx hy hτ hlr

/-- The persistence corollary on the restoring path: nonzero
marks keep the gap at the same filling open at every positive strength. -/
theorem restoringGap_persistence
    (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hmark : ∀ j < m.natAbs, Reflection.restoredMark x y (C*D)
      (Reflection.midpointAngle (Real.pi*α) (1-n) m.natAbs j) ≠ 0)
    {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    let H := hamiltonian α (restoringHops C D x y b)
    let N := (n : ℝ)+(m : ℝ)*α
    leftEdge H N < rightEdge H N := by
  have hh : 0 < m.natAbs := by
    apply Int.natAbs_pos.mpr
    intro hm
    simp only [hm,Int.cast_zero,zero_mul,add_zero] at hN₀ hN₁
    have hn₀ : 0 < n := by exact_mod_cast hN₀
    have hn₁ : n < 1 := by exact_mod_cast hN₁
    omega
  have hA := (leadingAmplitude_ne_zero_iff α hα n m C D x y hC.ne').mpr hmark
  have hseed : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∃ e ∈ Ioo (leftEdge (hamiltonian α (restoringHops C D x y a)) ((n : ℝ)+(m : ℝ)*α))
        (rightEdge (hamiltonian α (restoringHops C D x y a)) ((n : ℝ)+(m : ℝ)*α)),
        leadingAmplitude α n m C D x y *
          (restoringMidpointGreen α (restoringHops C D x y a) e).re < 0 :=
    eventually_nhdsWithin_iff.mpr
      (weakSignInputs α hα n m hh C D x y hC hD hx hy hN₀ hN₁ hA)
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hlt : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < b :=
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hab, e, he, _⟩ := (hpos.and (hlt.and hseed)).exists
  exact gap_persists (restoringFloor_all α hα C D x y hC hD hx hy)
    hN₀ hN₁ ha hab.le (show b ≤ 1 from hb₁) (he.1.trans he.2)

/-- Proposition 6.2 (closing of the gap): if the test polynomial vanishes at a midpoint
angle, the gap at filling `N` is closed at `s = 1`. -/
theorem restoringGap_closing
    (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hmark : ∃ j < m.natAbs, Reflection.restoredMark x y (C*D)
      (Reflection.midpointAngle (Real.pi*α) (1-n) m.natAbs j) = 0) :
    let H := hamiltonian α (restoringHops C D x y 1)
    let N := (n : ℝ)+(m : ℝ)*α
    leftEdge H N = rightEdge H N := by
  obtain ⟨j,hj,hzero⟩ := hmark
  have hh : 0 < m.natAbs := (Nat.zero_le j).trans_lt hj
  have hA : leadingAmplitude α n m C D x y = 0 := by
    by_contra hne
    exact ((leadingAmplitude_ne_zero_iff α hα n m C D x y hC.ne').mp hne
      j hj) hzero
  exact cancellation_edges_eq restoringMirrorSign α hα n m hh
    C D x y hC hD hx hy hN₀ hN₁ hA

/-- The two-sided rational spectral-potential estimate in the appendix. The real
Haar logarithmic mean proves both bounds, including at band edges. -/
theorem rationalSpectrum_potential_bounds
    (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : Int.gcd (q : ℤ) p = 1)
    (C D x y s E : ℝ) (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Icc (0 : ℝ) 1) :
    let t := restoringHops C D x y s
    let H := hamiltonian (rationalFlux p q) t
    let U := siteLogPotential (siteEnergyMeasure H (hamiltonian_selfAdjoint (rationalFlux p q) t))
    (E : ℂ) ∈ spectrum ℂ H →
      (Real.log C : EReal) ≤ U E ∧
      U E ≤ ((Real.log C + Real.log 24/(q : ℝ) : ℝ) : EReal) := by
  intro t H U hE
  exact ⟨rationalPlane_potential_lower_via_real_Haar p q hq hpq hC E,
    rationalPlane_potential_upper_via_real_Haar p q hq hpq hC hD hx hy hs E hE⟩

end ExtendedHarper
