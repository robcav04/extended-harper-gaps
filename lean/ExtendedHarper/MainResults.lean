import ExtendedHarper.AmplitudeCofactor
import ExtendedHarper.AxialChambersHeightExample
import ExtendedHarper.AxialCouplingReduction
import ExtendedHarper.AxialMarks
import ExtendedHarper.BorelCalculus
import ExtendedHarper.BorelCalibration
import ExtendedHarper.BorelIndicator
import ExtendedHarper.BorelUnique
import ExtendedHarper.ChosenRestoringPath
import ExtendedHarper.Covariance
import ExtendedHarper.CovariantProjection
import ExtendedHarper.DFZContinuousCircle
import ExtendedHarper.DiagonalJacobi
import ExtendedHarper.DiagonalSpectrum
import ExtendedHarper.DirectIntegralSpectrum
import ExtendedHarper.EdgeLipschitz
import ExtendedHarper.FermiProjection
import ExtendedHarper.FiniteSquareLimit
import ExtendedHarper.FloorClosedRegions
import ExtendedHarper.FluxLift
import ExtendedHarper.FreeChainMomentum
import ExtendedHarper.GapEdges
import ExtendedHarper.GapLawAssembly
import ExtendedHarper.GapLawExamples
import ExtendedHarper.GapLogDerivative
import ExtendedHarper.GapRigidity
import ExtendedHarper.GapTest
import ExtendedHarper.GoldenFlux
import ExtendedHarper.HanCutMirror
import ExtendedHarper.HanRemark
import ExtendedHarper.HarmonicSchur
import ExtendedHarper.HarmonicSetup
import ExtendedHarper.HeightLeftDerivative
import ExtendedHarper.IntervalSchur
import ExtendedHarper.InvariantProbability
import ExtendedHarper.IrrationalReflection
import ExtendedHarper.JMZeroExponent
import ExtendedHarper.JacobiExchange
import ExtendedHarper.JacobiGapLabeling
import ExtendedHarper.JacobiSiteMeasure
import ExtendedHarper.LandauGauge
import ExtendedHarper.LayerStackSymmetry
import ExtendedHarper.LeadingCoefficient
import ExtendedHarper.MagneticTrace
import ExtendedHarper.MagneticWalkGeometry
import ExtendedHarper.MainTheorem
import ExtendedHarper.MirrorResponse
import ExtendedHarper.MirrorSignTransport
import ExtendedHarper.MovingFermiCount
import ExtendedHarper.NegativeScale
import ExtendedHarper.OriginalFloorRadius
import ExtendedHarper.PlaneGreenDerivative
import ExtendedHarper.QuadrantAllFlux
import ExtendedHarper.RationalBandBound
import ExtendedHarper.RationalWindingCorners
import ExtendedHarper.ReflectedOperator
import ExtendedHarper.ReflectionFactors
import ExtendedHarper.ReflectionPairs
import ExtendedHarper.ResponseUniformDiagonal
import ExtendedHarper.ResponseWeakHeight
import ExtendedHarper.RestoringLayerStack
import ExtendedHarper.RestoringParameters
import ExtendedHarper.RestoringSymmetries
import ExtendedHarper.SiteMeasure
import ExtendedHarper.StrictHeight
import ExtendedHarper.TiedAxialExample
import ExtendedHarper.TransferTrial
import ExtendedHarper.TrialForce
import ExtendedHarper.ValueOnSpectrum
import ExtendedHarper.VerticalResponse
import ExtendedHarper.WeakGapAppendix
import ExtendedHarper.WeakGapCentreSign
import ExtendedHarper.WeakGapEdges
import ExtendedHarper.WeakGapMidpoint
import ExtendedHarper.WeakGapPlaneInterior
import ExtendedHarper.WeakReflectionExamples
import ExtendedHarper.WeakRowHolomorphic

/-! # The results of the paper

Every result of the paper that the library proves, in the order of the paper. Each
numbered result is restated here under its number (`lemma_3_1`, `theorem_4_1`, ...) and
proved by the library theorem named after `:=`; the other statements of the text are
listed by their library names. Each result is followed by one `#print axioms` line; every
result uses no axioms other than `propext`, `Classical.choice` and `Quot.sound`. `MAP.md`
gives the file of every declaration. -/

noncomputable section

namespace ExtendedHarper

open Set Filter MeasureTheory Topology
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

-- the restatements name every hypothesis of the library statements
set_option linter.unusedVariables false

/-! ## Theorem 1.1 (The gap test)

`extendedHarper_theorem_1_1` is Theorem 1.1 with the test polynomial in closed form
(`GapLaw`); `extendedHarper_gap_test` is the printed form (`GapTest`), for every choice of a
largest entry; `extendedHarper_bounded_component_label` is the last sentence in terms of
connected components. -/

#print axioms ExtendedHarper.extendedHarper_gap_test
#print axioms ExtendedHarper.extendedHarper_theorem_1_1
#print axioms ExtendedHarper.extendedHarper_bounded_component_label
#print axioms ExtendedHarper.gapTest_iff_gapLaw
#print axioms ExtendedHarper.zero_operator_quantile_edges

/-! ## The paragraphs after Theorem 1.1

Opposite midpoint angles, ties, the axial forms of the test, the axial square and the
example `(3, -1, 1, 0)`. -/

#print axioms ExtendedHarper.gapTestPolynomial_eq_of_tie
#print axioms ExtendedHarper.gapTestPolynomial_firstHalf_iff
#print axioms ExtendedHarper.gapTestPolynomial_east_transverse
#print axioms ExtendedHarper.transverse_half_turn
#print axioms ExtendedHarper.east_axial_zero_middle
#print axioms ExtendedHarper.north_axial_zero_middle
#print axioms ExtendedHarper.axial_mark_eq_square_min
#print axioms ExtendedHarper.axial_gap_open_iff_both_hoppings
#print axioms ExtendedHarper.axial_single_band_if_missing_hop
#print axioms ExtendedHarper.diagonal_example_mark
#print axioms ExtendedHarper.diagonal_example_complementary_gap

/-! ## Remark 1.2 (Relation to Han's theorem) -/

/-- Remark 1.2 (Relation to Han's theorem): for `(a, b, c, d) = (3, 1, 3/4, 1/4)`, Han's
couplings `(c/b, a/b, d/b) = (3/4, 3, 1/4)` lie strictly inside region II. -/
theorem remark_1_2_parameters :
    hanCouplings hanCounterexampleHops = ⟨3/4,3,1/4⟩ ∧
    (hanOpenII (hanCouplings hanCounterexampleHops)) ∧
    hanDual (hanCouplings hanCounterexampleHops) =
      ⟨1/12,1/3,1/4⟩ :=
  han_example_parameters

#print axioms remark_1_2_parameters

/-- Remark 1.2: at the golden flux and filling `N = α`, the test polynomial vanishes at the
single midpoint angle `π`, so the gap is closed. -/
theorem remark_1_2_closed_gap :
    let α := goldenFlux
    let H := hamiltonian α hanCounterexampleHops
    leftEdge H α = rightEdge H α :=
  han_golden_gap

#print axioms remark_1_2_closed_gap

/-- Remark 1.2: at the resonant phase the dual bond between sites 0 and 1 vanishes and the
two dual half-rows carry partner solutions at the same energy. -/
theorem remark_1_2_dual_resonance :
    ∀ (α : ℝ),
      let φ : AddCircle PhasePeriod := ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod)
      let J := eastwardJacobiOperator α hanDualHops φ
      (∃ k n : ℤ, 2*((Real.pi-Real.pi*α)/(2*Real.pi)) = (k : ℝ)*α+(n : ℝ)) ∧
      eastwardBond α hanDualHops φ 0 = 0 ∧
      ∀ (E : ℂ) (f : Row), f ≠ 0 → (∀ j : ℤ, 1 ≤ j → f j = 0) → J f = E • f →
        ∃ g : Row, J g = E • g ∧ ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 :=
  han_dual_resonant_partner

#print axioms remark_1_2_dual_resonance

#print axioms ExtendedHarper.han_eastward_normalization
#print axioms ExtendedHarper.negativeScale_filling
#print axioms ExtendedHarper.goldenFlux_properties
#print axioms ExtendedHarper.goldenFlux_DC
#print axioms ExtendedHarper.han_mark_pi
#print axioms ExtendedHarper.han_example_gap
#print axioms ExtendedHarper.cutPhase_resonant
#print axioms ExtendedHarper.han_dual_cut
#print axioms ExtendedHarper.eastwardCutPhase_reflect
#print axioms ExtendedHarper.halfRow_sameEnergy_partner
#print axioms ExtendedHarper.cut_two_independent_at_same_energy
#print axioms ExtendedHarper.han_dual_halves_independent

/-! ## §2.1 The site spectral probability and the trace per site

Gauges and magnetic phases, the site spectral probability (2.1), the trace per site, full
support, gap edges, and the stability of the filling in a gap. -/

#print axioms ExtendedHarper.landauHop_eq_axial_zpow
#print axioms ExtendedHarper.landauEastNorth
#print axioms ExtendedHarper.landauGauge_intertwines
#print axioms ExtendedHarper.magneticHalfTriangle_phase
#print axioms ExtendedHarper.magneticUnitSquare_phase
#print axioms ExtendedHarper.magneticWalk_origin_cyclic
#print axioms ExtendedHarper.originTrace_cyclic
#print axioms ExtendedHarper.integral_siteEnergyMeasure_continuous
#print axioms ExtendedHarper.integratedCount_eq_siteCDF
#print axioms ExtendedHarper.borel_operator
#print axioms ExtendedHarper.borelCFC_spec
#print axioms ExtendedHarper.borelCFC_bound_independent
#print axioms ExtendedHarper.borelCFC_indicator
#print axioms ExtendedHarper.borelCFC_eq_continuous_parts
#print axioms ExtendedHarper.borel_real_unique
#print axioms ExtendedHarper.borel_indicator_projection
#print axioms ExtendedHarper.magneticHop_opposite_commute
#print axioms ExtendedHarper.hamiltonian_opposite_commute
#print axioms ExtendedHarper.diagonal_eq_origin_of_opposite_commute
#print axioms ExtendedHarper.covariant_projection_eq_zero
#print axioms ExtendedHarper.siteEnergyMeasure_Ioo_pos
#print axioms ExtendedHarper.edges_boundedGap
#print axioms ExtendedHarper.boundedGap_eq_edges
#print axioms ExtendedHarper.integratedCount_eq_inside_edges
#print axioms ExtendedHarper.eventually_integratedCount_movingEnergy_eq_kato
#print axioms ExtendedHarper.eventually_integratedCount_eq
#print axioms ExtendedHarper.integratedCount_eq_along_resolvent_path_kato
#print axioms ExtendedHarper.projectionBridge_intertwines
#print axioms ExtendedHarper.trace_eq_of_nearby_projections

/-! ## §2.2 Jacobi operators and the restoring path

The Jacobi decomposition, the bond-modulus identity (2.2), Proposition 2.1, the root-modulus
bound (2.4) and the layer stack. -/

/-- Proposition 2.1 (Restoring the hops): the parameters of the restoring path for a chosen
largest entry `r₀`. -/
theorem proposition_2_1 :
    ∀ (t : Hoppings) (axis : MarkAxis)
      (hmax : |(markEntries t axis).1| = magnitude t),
      let r := (markEntries t axis).1
      let r₁ := (markEntries t axis).2.1
      let r₂ := (markEntries t axis).2.2
      let x := (chosenAxials t axis).1
      let y := (chosenAxials t axis).2
      let C := restoringC t
      let D := restoringD t
      C+D = |r| ∧ |D| ≤ C ∧ C*D = t.southeast*t.northeast ∧
      |x| ≤ C+D ∧ |y| ≤ C+D ∧ x^2+y^2 = r₁^2+r₂^2 ∧ x*y = markSign r*r₁*r₂ :=
  chosenRestoringPath_parameters

#print axioms proposition_2_1

/-- Proposition 2.1: the endpoint `s = 1` of the restoring path has the site spectral
probability of the given lattice. -/
theorem proposition_2_1_site_probability :
    ∀ (t : Hoppings) (axis : MarkAxis)
      (hmax : |(markEntries t axis).1| = magnitude t) (α : ℝ),
      siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (hamiltonian α (chosenRestoringHops t axis 1))
        (hamiltonian_selfAdjoint α (chosenRestoringHops t axis 1)) :=
  chosenRestoringPath_siteMeasure

#print axioms proposition_2_1_site_probability

/-- The root-modulus bound (2.4). -/
theorem equation_2_4 :
    ∀ {C D X : ℝ} {u v : ℂ} (hC : 0 < C) (hD : |D| ≤ C)
      (hX : |X| ≤ C+D) (hs : u+v = (X : ℂ)) (hp : u*v = (C*D : ℝ)),
      ‖u‖ ≤ C ∧ ‖v‖ ≤ C :=
  restoring_root_norm_le

#print axioms equation_2_4

#print axioms ExtendedHarper.siteEnergyMeasure_eq_bind_rows
#print axioms ExtendedHarper.eastwardJacobi_spectrum_eq_plane
#print axioms ExtendedHarper.diagonalJacobi_spectrum_eq_plane
#print axioms ExtendedHarper.squaredBond_formula
#print axioms ExtendedHarper.eastwardRow_moments_swap
#print axioms ExtendedHarper.siteEnergyMeasure_eastward_exchange
#print axioms ExtendedHarper.siteEnergyMeasure_diagonal_invariants
#print axioms ExtendedHarper.siteEnergyMeasure_transposeHops
#print axioms ExtendedHarper.siteEnergyMeasure_alternateHops
#print axioms ExtendedHarper.restoring_endpoint
#print axioms ExtendedHarper.mark_eq_restored
#print axioms ExtendedHarper.restoringC_ge_abs
#print axioms ExtendedHarper.restoringC_mul_D
#print axioms ExtendedHarper.restoringC_add_D
#print axioms ExtendedHarper.restoringC_pos
#print axioms ExtendedHarper.restoringLayerStack_character
#print axioms ExtendedHarper.restoringStackHamiltonian_slice
#print axioms ExtendedHarper.restoringStackHamiltonian_selfAdjoint
#print axioms ExtendedHarper.layerStack_hop_character
#print axioms ExtendedHarper.layerStack_hop_log_deriv
#print axioms ExtendedHarper.restoringStack_layer_commute
#print axioms ExtendedHarper.restoringStack_planar_commute

/-! ## §3.1 One crossing for each chain spacing

The mirror row (3.1), the harmonic momenta, the two routes for `h = 2`, Lemma 3.1 and the
factorisations after it. -/

/-- Lemma 3.1 (Leading reflection coefficient): the product formula (3.2) for `A`, for
either ordering of the roots, and its vanishing criterion. -/
theorem lemma_3_1 :
    ∀ (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
      (C D x y : ℝ) (hC : 0 < C) (u v : ℂ)
      (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ)),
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
      (A = 0 ↔ ∃ j < h, Reflection.restoredMark x y (C*D) (θ j) = 0) :=
  leadingReflectionCoefficient

#print axioms lemma_3_1

#print axioms ExtendedHarper.restoring_mirror_coefficients
#print axioms ExtendedHarper.restoring_zero_count_at_label
#print axioms ExtendedHarper.rowFreeEnergy_eq_at_resonance_iff
#print axioms ExtendedHarper.harmonic_step_midpoint
#print axioms ExtendedHarper.harmonic_small_distant_detuning
#print axioms ExtendedHarper.weakReflection_two_routes
#print axioms ExtendedHarper.weakReflection_two_detuning
#print axioms ExtendedHarper.weakReflection_two_common_numerator
#print axioms ExtendedHarper.weakReflection_two_binomials
#print axioms ExtendedHarper.leadingAmplitude_eq_product
#print axioms ExtendedHarper.leadingAmplitude_ne_zero_iff
#print axioms ExtendedHarper.reflectedRow_spectrum_and_green
#print axioms ExtendedHarper.effectivePair_forward_eq_power_mul_quotient
#print axioms ExtendedHarper.forwardQuotient_free_denominator
#print axioms ExtendedHarper.forwardQuotient_free_eq_leadingAmplitude
#print axioms ExtendedHarper.effectivePair_forward_normalized_tendsto
#print axioms ExtendedHarper.Reflection.midpoint_factor_product
#print axioms ExtendedHarper.Reflection.midpoint_factor_product_ne_zero_iff
#print axioms ExtendedHarper.Reflection.paired_mark
#print axioms ExtendedHarper.detuning_product_norm
#print axioms ExtendedHarper.row_detuning_product
#print axioms ExtendedHarper.cut_bond_product_primitive
#print axioms ExtendedHarper.forward_double_factor
#print axioms ExtendedHarper.one_factor_cancellation
#print axioms ExtendedHarper.intervalEffectivePair_forward_quotient
#print axioms ExtendedHarper.intervalDetuning_eventually_unit
#print axioms ExtendedHarper.responseCrossing_graph_unique

/-! ## §3.2 Opening a gap with one reflected wave -/

/-- Lemma 3.2 (Testing an energy and a point force), the energy test. -/
theorem lemma_3_2_trial :
    ∀ (J : RowOperator) (hJ : IsSelfAdjoint J)
      (β : ℤ → ℂ) (V : ℤ → ℝ) (E b M M' a η : ℝ) (lam κ : ℂ)
      (P Q R : ℤ → M₂)
      (hb : 0 < b) (hM : 0 < M) (hM' : 0 < M') (hη : 0 ≤ η) (ha : η < a)
      (hlam : a ≤ |1-‖lam‖|) (hκ : a ≤ |1-‖κ‖|)
      (hβ : ∀ j, b ≤ ‖β j‖)
      (hrow : ∀ (f : Row) j, J f j = conj (β (j-1))*f (j-1) + (V j : ℂ)*f j + β j*f (j+1))
      (hP : ∀ j, ‖P j‖ ≤ M) (hQ : ∀ j, ‖Q j‖ ≤ M')
      (hPQ : ∀ j, P j * Q j = 1)
      (hQP : ∀ j, Q j * P j = 1)
      (hR : ∀ j, ‖R j‖ ≤ η)
      (hstep : ∀ j, dividedJacobiStep (β j) (β (j-1)) (V j) (E : ℂ) * P j =
        P (j+1) * (!![lam,0;0,κ]+R j)),
      ∀ e ∈ spectrum ℝ J, (a-η)*b/(M*M') ≤ |E-e| :=
  rowTransferTrial_spectral_margin

#print axioms lemma_3_2_trial

/-- Lemma 3.2, the point-force reciprocity estimate (3.4). -/
theorem lemma_3_2_reciprocity :
    ∀ (J : RowOperator) (hJ : IsSelfAdjoint J)
      (z : ℂ) (d : ℝ) (hd : 0 < d) (hsep : ∀ w ∈ spectrum ℂ J, d ≤ ‖z-w‖)
      (f : Row),
      let r := (algebraMap ℂ RowOperator z-J) f-rowOrigin
      ‖(resolvent J z rowOrigin) 0-f 0‖ ≤ ‖r‖*(‖f‖+‖r‖/d) :=
  rowPointForce_reciprocity

#print axioms lemma_3_2_reciprocity

/-- Proposition 3.3 (Opening and central sign on the symmetric Jacobi operator). -/
theorem proposition_3_3 :
    ∀ (α : ℝ) (hα : Irrational α) (n m : ℤ)
      (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
      (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
      (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1),
      let h := m.natAbs
      let R := 1-n
      let N := (n : ℝ)+(m : ℝ)*α
      let A := leadingAmplitude α n m C D x y
      let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
      ∃ e t, centreGraph α C y R h u v e t ∧
        (∀ e' t', centreGraph α C y R h u v e' t' →
          ∀ᶠ s in 𝓝 0, e s = e' s ∧ t s = t' s) ∧
        (∃ M ≥ 0, ∀ᶠ s in 𝓝 0, |e s-E₀| ≤ M*|s|^2 ∧ |t s| ≤ M*|s|^2) ∧
        (A ≠ 0 → ∃ c > 0, ∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
          let T := restoringHops C D x y s
          let H := hamiltonian α T
          let μ := |A| * s^h
          let vel := 2*C*Real.sin (Real.pi*(1-N))
          e s ∈ Ioo (leftEdge H N) (rightEdge H N) ∧ integratedCount H (e s) = N ∧
            (∀ q ∈ realSpectrum H, c*μ ≤ |e s-q|) ∧
            ‖restoringMidpointGreen α T (e s) + (((A/|A|)/vel : ℝ) : ℂ)‖ ≤ K*s) :=
  weakGap_openingAndCentralSign

#print axioms proposition_3_3

/-! ## §4 The logarithmic potential on the spectrum -/

/-- Theorem 4.1 (Value on the spectrum): `𝓛_s(E) = 𝒰_s(E) - log C ≥ 0`, with equality
`𝒰_s = log C` on the spectrum. -/
theorem theorem_4_1 :
    ∀ (α : ℝ) (hα : Irrational α) (C D x y s E : ℝ)
      (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
      (hs : s ∈ Icc (0 : ℝ) 1),
      let t := restoringHops C D x y s
      let H := hamiltonian α t
      let ν := siteEnergyMeasure H (hamiltonian_selfAdjoint α t)
      let L := physicalDividedLyapunov α C D x y s (E : ℂ)
      ν {E} = 0 ∧ Integrable (fun e => Real.log |E-e|) ν ∧
        (∫ e, Real.log |E-e| ∂ν) = L + Real.log C ∧ 0 ≤ L ∧
        ((E : ℂ) ∈ spectrum ℂ H → L = 0) :=
  valueOnSpectrum

#print axioms theorem_4_1

/-- Theorem 4.1, Step 2: the zero-exponent theorem of Jitomirskaya–Marx in the closed
regions II and III, bonds with zeros included. -/
theorem theorem_4_1_step_2 :
    ∀ (α : ℝ) (hα : Irrational α)
      (c : EHCouplings) (hc : c.regionII ∨ c.regionIII) (E : ℝ),
      let t := jmCanonicalHops (c.leftDiagonal,c.axis,c.rightDiagonal)
      let b := fun φ => eastwardBond α t φ 0
      let V := fun φ => eastwardSiteEnergy α t φ 0
      let ω := longitudinalRotation α 1
      (E : ℂ) ∈ spectrum ℂ (jmCanonicalRow α (c.leftDiagonal,c.axis,c.rightDiagonal)) →
        eastwardDividedLyapunov α t (E : ℂ) = 0 ∧
        Tendsto (fun n : ℕ =>
          jacobiCocycleLogMean (dividedJacobiCocycle b V ω (E : ℂ)) ω n / (n : ℝ))
          atTop (𝓝 0) :=
  jm_zeroExponent_closedRegions

#print axioms theorem_4_1_step_2

#print axioms ExtendedHarper.restoringFloor_all
#print axioms ExtendedHarper.eastwardJacobiOperator_add_one_flux
#print axioms ExtendedHarper.rootRadius_mono_abs
#print axioms ExtendedHarper.rootRadius_diag
#print axioms ExtendedHarper.rootRadius_eq_max_norm
#print axioms ExtendedHarper.restoringC_eq_largest_root_radius
#print axioms ExtendedHarper.originalLattice_floor
#print axioms ExtendedHarper.jmAxialRadius_le
#print axioms ExtendedHarper.unitAxialSquare_chambers_eq_open_path_charpoly
#print axioms ExtendedHarper.unitAxialSquare_chambers_height_periodLyapunov_real
#print axioms ExtendedHarper.unitAxialSquare_siteLogPotential_eq_chambers_height_real
#print axioms ExtendedHarper.unitAxialSquare_chambers_gap_unique_peak

/-! ## §5 Restoring the hoppings -/

/-- Proposition 5.1 (A vacancy and the change in gap height). -/
theorem proposition_5_1 :
    ∀ {α C D x y τ : ℝ} (hα : Irrational α)
      (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hτ : τ ≤ 0)
      {l r : ℝ} (hlr : l < r),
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
  restoringVacancy_height

#print axioms proposition_5_1

/-- Corollary 5.2 (Persistence). -/
theorem corollary_5_2 :
    ∀ (α : ℝ) (hα : Irrational α) (n m : ℤ)
      (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
      (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
      (hmark : ∀ j < m.natAbs, Reflection.restoredMark x y (C*D)
        (Reflection.midpointAngle (Real.pi*α) (1-n) m.natAbs j) ≠ 0)
      {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1),
      let H := hamiltonian α (restoringHops C D x y b)
      let N := (n : ℝ)+(m : ℝ)*α
      leftEdge H N < rightEdge H N :=
  restoringGap_persistence

#print axioms corollary_5_2

#print axioms ExtendedHarper.gapLogPotential_hasDerivAt
#print axioms ExtendedHarper.planeRealGreen_hasDerivAt
#print axioms ExtendedHarper.planeGreen_eq_southeast_phase_mean

/-! ## §6 A cancelled reflection and the list of gaps -/

/-- Lemma 6.1 (A force at the centre of a symmetric Jacobi operator moves that site). -/
theorem lemma_6_1 :
    ∀ (J : RowOperator)
      (hnear : IsNearestNeighbor J) (hcomm : ∀ f, J (rowReflect f) = rowReflect (J f))
      (z : ℂ) (hz : z ∉ spectrum ℂ J),
      inner ℂ rowOrigin (resolvent J z rowOrigin) ≠ 0 :=
  mirror_resolvent_at_origin_ne_zero

#print axioms lemma_6_1

/-- The full-strength sign identity (6.1): on every restoring path with `A ≠ 0`, at `s = 1`,
`A · Re G_{J₀}(E) < 0` at every energy `E` of the gap at filling `N`. -/
theorem equation_6_1 :
    RestoringSignTransport :=
  restoringMirrorSign

#print axioms equation_6_1

/-- Proposition 6.2 (Closing of the gap). -/
theorem proposition_6_2 :
    ∀ (α : ℝ) (hα : Irrational α) (n m : ℤ)
      (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
      (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
      (hmark : ∃ j < m.natAbs, Reflection.restoredMark x y (C*D)
        (Reflection.midpointAngle (Real.pi*α) (1-n) m.natAbs j) = 0),
      let H := hamiltonian α (restoringHops C D x y 1)
      let N := (n : ℝ)+(m : ℝ)*α
      leftEdge H N = rightEdge H N :=
  restoringGap_closing

#print axioms proposition_6_2

#print axioms ExtendedHarper.central_response_ne_zero
#print axioms ExtendedHarper.restoringMidpointGreen_re_ne_zero
#print axioms ExtendedHarper.tiedAxial_opposite_centre_sign
#print axioms ExtendedHarper.gapLaw_exhaustion_of_eastwardJacobiLabels
#print axioms ExtendedHarper.eastwardJacobiLabels
#print axioms ExtendedHarper.dfz_corollary_1_3_harper_circle
#print axioms ExtendedHarper.dfz_corollary_1_3_continuous_circle
#print axioms ExtendedHarper.eastwardCircle_invariant_probability_unique
#print axioms ExtendedHarper.integratedCount_lt_for_distinct_boundedGaps
#print axioms ExtendedHarper.filling_injective

/-! ## Appendix A. Gap edges, decay, the vacancy, and finite-period estimates -/

/-- Proposition A.1 (Both edges of the weak gap). -/
theorem proposition_A_1 :
    ∀ (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
      (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
      (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
      (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
      (hA : leadingAmplitude α n m C D x y ≠ 0)
      (e t : ℝ → ℝ)
      (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
      (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
      (htuned : ∀ᶠ s in 𝓝 0,
        let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
        B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)),
      ∃ K ≥ 0, WeakEdgesAt α C D x y n m e K :=
  weakGap_edges

#print axioms proposition_A_1

/-- Proposition A.2 (Site resolvent and decay between the two edges). -/
theorem proposition_A_2 :
    ∀ (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
      (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
      (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
      (hA : leadingAmplitude α n m C D x y ≠ 0)
      (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
      (e t : ℝ → ℝ)
      (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
      (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
      (htuned : ∀ᶠ s in 𝓝 0,
        let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
        B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)),
      WeakResponseAt α C D x y n m e :=
  weakGap_response

#print axioms proposition_A_2

/-- Corollary A.3 (The plane site resolvent and the vacancy), the vacancy: on the centring
graph of Propositions A.1 and A.2, the vacancy energy, the vacancy mode and the gap height
`|A| s^h / v_* + O(s^(h+1))`. -/
theorem corollary_A_3_vacancy :
    ∀ (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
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
      (K₀ : ℝ) (hgap : WeakEdgesAt α C D x y n m e K₀),
      WeakVacancyAt α C D x y n m e :=
  weakGap_vacancy uniformDiagonalResponse_checked uniformRealLyapunovResponse

#print axioms corollary_A_3_vacancy

/-- Corollary A.3 (The plane site resolvent and the vacancy), the plane site resolvent. -/
theorem corollary_A_3_plane :
    ∀ (α : ℝ) (hα : Irrational α) (n m : ℤ)
      (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
      (hA : leadingAmplitude α n m C D x y ≠ 0)
      (e : ℝ → ℝ) (hedge : ∃ K ≥ 0, WeakEdgesAt α C D x y n m e K)
      (hresponse : WeakResponseAt α C D x y n m e),
      WeakPlaneInteriorAt α C D x y n m e :=
  weakGap_plane_interior

#print axioms corollary_A_3_plane

/-- Appendix A.1: Propositions A.1 and A.2 and Corollary A.3 hold with the same centring
solution `(E_s, ϑ_s)`. -/
theorem appendix_A_1_same_centre :
    ∀ (α : ℝ) (hα : Irrational α) (n m : ℤ)
      (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
      (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
      (hA : leadingAmplitude α n m C D x y ≠ 0),
      ∃ u v : ℂ, u+v = (x : ℂ) ∧ u*v = ((C*D : ℝ) : ℂ) ∧
      ∃ e t : ℝ → ℝ,
        AnalyticAt ℝ e 0 ∧
        e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0 ∧
        t 0 = 0 ∧ AnalyticAt ℝ t 0 ∧
        (∀ᶠ s in 𝓝 0,
          let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
          B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) ∧
        (∀ e' t', centreGraph α C y (1-n) m.natAbs u v e' t' →
          ∀ᶠ s in 𝓝 0, e s = e' s ∧ t s = t' s) ∧
        (∃ M ≥ 0, ∀ᶠ s in 𝓝 (0 : ℝ),
          |e s-rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0| ≤ M*|s|^2 ∧ |t s| ≤ M*|s|^2) ∧
        (∃ K ≥ 0, WeakEdgesAt α C D x y n m e K) ∧
        WeakResponseAt α C D x y n m e ∧
        WeakVacancyAt α C D x y n m e ∧
        WeakPlaneInteriorAt α C D x y n m e ∧
        (∀ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ φ : ℝ,
          let A := leadingAmplitude α n m C D x y
          let v := responseVelocity α C n m
          let μ := |A| * s^m.natAbs
          let J := diagonalJacobiOperator α (restoringHops C D x y s) (φ : AddCircle PhasePeriod)
          AnalyticOnNhd ℂ
            (fun X : ℂ => resolvent J ((e s : ℂ)+(μ : ℂ)*X) rowOrigin 0 -
              (-(X+((A/|A| : ℝ) : ℂ)*(Real.cos ((m.natAbs : ℝ)*φ) : ℂ)) /
                ((v : ℂ)*responseBranch X)))
            {X : ℂ | |X.re| < 1-δ ∧ |X.im| < 1/4}) ∧
        (∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
          let T := restoringHops C D x y s
          let H := hamiltonian α T
          let N := (n : ℝ)+(m : ℝ)*α
          let l := leftEdge H N
          let r := rightEdge H N
          let mid := (l+r)/2
          let A := leadingAmplitude α n m C D x y
          let vel := responseVelocity α C n m
          mid ∈ Ioo l r ∧
            ‖restoringMidpointGreen α T mid+(((A/|A|)/vel : ℝ) : ℂ)‖ ≤ K*s) :=
  weakGap_appendix

#print axioms appendix_A_1_same_centre

/-- Corollary A.4 (Strict growth of the gap height). -/
theorem corollary_A_4 :
    ∀ {α : ℝ} (hα : Irrational α)
      (C D x y : ℝ) {s : ℝ} {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' s)
      (hE : (F s : ℂ) ∉ spectrum ℂ (hamiltonian α (restoringHops C D x y (Real.exp s))))
      (hz : planeRealGreen (hamiltonian α (restoringHops C D x y (Real.exp s))) (F s) = 0),
      let v := resolvent (hamiltonian α (restoringHops C D x y (Real.exp s))) (F s : ℂ) origin
      let rate := 2 * ((∑' p : Site, printedQuadrantWeight p * ‖v p‖^2) /
        (∑' p : Site, ‖v p‖^2))
      HasDerivAt (fun t =>
        gapLogPotential (hamiltonian α (restoringHops C D x y (Real.exp t)))
          (hamiltonian_selfAdjoint α _) (F t) - Real.log C) rate s ∧
        0 < rate ∧ rate < 2 :=
  restoringGap_height_strict_derivative

#print axioms corollary_A_4

/-- Proposition A.5 (Potential on the spectrum at rational flux). -/
theorem proposition_A_5 :
    ∀ (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : Int.gcd (q : ℤ) p = 1)
      (C D x y s E : ℝ) (hC : 0 < C) (hD : |D| ≤ C)
      (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Icc (0 : ℝ) 1),
      let t := restoringHops C D x y s
      let H := hamiltonian (rationalFlux p q) t
      let U := siteLogPotential (siteEnergyMeasure H (hamiltonian_selfAdjoint (rationalFlux p q) t))
      (E : ℂ) ∈ spectrum ℂ H →
        (Real.log C : EReal) ≤ U E ∧
        U E ≤ ((Real.log C + Real.log 24/(q : ℝ) : ℝ) : EReal) :=
  rationalSpectrum_potential_bounds

#print axioms proposition_A_5

#print axioms ExtendedHarper.weakRow_error_holomorphic
#print axioms ExtendedHarper.weakGap_midpoint_response
#print axioms ExtendedHarper.quadrantForce_twoEnergy_pair_all_flux
#print axioms ExtendedHarper.vacancy_nonzero_vertical_response
#print axioms ExtendedHarper.restoringGap_height_left_derivative
#print axioms ExtendedHarper.tendsto_squareProbability_integral
#print axioms ExtendedHarper.edges_lipschitz_of_trace
#print axioms ExtendedHarper.hopping_edges_lipschitz
#print axioms ExtendedHarper.count_norm_sandwich_of_trace
#print axioms ExtendedHarper.windingCoefficient_noncentral_energy_independent
#print axioms ExtendedHarper.rationalCharacteristic_central_add_wraps
#print axioms ExtendedHarper.rationalChambersWrapSum_norm_le
#print axioms ExtendedHarper.rationalChambersCentral_norm_le_on_block_zero

end ExtendedHarper
