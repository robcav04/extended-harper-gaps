# Map of the formalisation for readers of the paper

This map follows the paper section by section and gives, for each object and each
statement, the Lean declaration and the file where it is proved. Paths are relative to
`lean/ExtendedHarper/`. Line numbers refer to this version of the library.

Every numbered result of the paper is restated in `MainResults.lean` under its number
(`lemma_3_1`, `theorem_4_1`, ...), proved there by the library theorem given below, and
followed by `#print axioms`. The main theorem is `ExtendedHarper.extendedHarper_theorem_1_1`.
Every result depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
`ExtendedHarper/README.md` describes the files.

## Objects

| Paper | Lean |
|---|---|
| hopping strengths `a, b, c, d` (east, north, southeast, northeast) | `Hoppings` (Operator.lean:72) |
| straight magnetic hop `W_g` (symmetric gauge) | `magneticHop` (Operator.lean:65), phase `straightPhase` (Operator.lean:20) |
| magnetic Hamiltonian `H = Σ t_g (W_g + W_g*)` (2.1) | `hamiltonian` (Operator.lean:88) |
| Landau-gauge hop `e^{-iwg₁g₂} U^{g₁} V^{g₂}` | `landauHop` (LandauGauge.lean:35) |
| site spectral probability `ν_H` | `siteEnergyMeasure` (SiteMeasure.lean:86) |
| integrated density of states `F` | `integratedCount` (Statement.lean:26) |
| gap edges `E_N^-`, `E_N^+` | `leftEdge` (Statement.lean:29), `rightEdge` (Statement.lean:32) |
| filling `N = n₀ + m₀ α` | `filling` (Statement.lean:43) |
| midpoint angles `θ_ν` (1.2) | `markAngle` (Statement.lean:46), `Reflection.midpointAngle` (ReflectionPairs.lean:15) |
| test polynomial `𝒫` (1.1), printed form | `gapTestPolynomial` (GapTest.lean:22) |
| `𝒫` in closed form | `mark` (Statement.lean:38); in `x, y, CD`: `Reflection.restoredMark` (ReflectionPairs.lean:18) |
| bounded gap | `BoundedGap` (Statement.lean:51) |
| trace per site `τ`, magnetic algebra | `originTrace` (MagneticTrace.lean:17), `magneticAlgebra` (MagneticTrace.lean:123) |
| restoring path `C, D`, hops `H_s` (2.3) | `restoringC` (RestoringParameters.lean:10), `restoringD` (RestoringParameters.lean:13), `restoringHops` (RestoringParameters.lean:15) |
| eastward Jacobi operators `J_φ` | `eastwardJacobiOperator` (JacobiOperator.lean:130), bond `eastwardBond` (JacobiRows.lean:47), potential `eastwardSiteEnergy` (JacobiRows.lean:52) |
| southeast Jacobi operators (3.1) | `diagonalJacobiOperator` (DiagonalJacobi.lean:88), bond `diagonalBond` (DiagonalJacobi.lean:22) |
| rephased operator `J^♯` | `reflectedRow` (ReflectedOperator.lean:47) |
| effective matrix `B` (3.3) | `effectivePair` (EffectivePair.lean:47) |
| forward crossing `L(θ)` | `Reflection.markFactor` (IrrationalReflection.lean:46) |
| leading reflection coefficient `A` (3.2) | `leadingAmplitude` (LeadingCoefficient.lean:198) = `leadingNumerator` (LeadingCoefficient.lean:185) / `leadingDenominator` (LeadingCoefficient.lean:190) |
| group speed `v_*` | `responseVelocity` (ResponseWeakSeed.lean:30) |
| site resolvent `G_{J₀}` | `restoringMidpointGreen` (StandingWaveMidpointAsymptotic.lean:13) |
| plane site resolvent `G_H` | `planeRealGreen` (PlaneGreenDerivative.lean:15) |
| logarithmic potential `𝒰` | `siteLogPotential` (RationalVerticalLog.lean:44) (in gaps `gapLogPotential` (GapLogPotential.lean:14)) |
| Lyapunov exponent `𝓛_s` | `physicalDividedLyapunov` (FloorAssembly.lean:16) |
| quadrant weight `Q` | `printedQuadrantWeight` (QuadrantHeightPrinted.lean:12) |
| vacancy mode | `PlaneVacancyMode` (PlaneVacancy.lean:36) |
| Jitomirskaya–Marx couplings, regions II and III | `EHCouplings` (JMRegions.lean:11), `EHCouplings.regionII` (JMRegions.lean:17), `EHCouplings.regionIII` (JMRegions.lean:22) |

## §1.2 Main result: the gap test

- **Theorem 1.1** (The gap test). Main theorem `extendedHarper_theorem_1_1` (MainTheorem.lean:130) (statement
  `GapLaw` (Statement.lean:57), with `𝒫` in closed form). Printed form `extendedHarper_gap_test` (MainTheorem.lean:124) (statement
  `GapTest` (GapTest.lean:100), for every choice of a largest entry); the two forms are equivalent by
  `gapTest_iff_gapLaw` (GapTest.lean:111). Last sentence for connected components:
  `extendedHarper_bounded_component_label` (MainTheorem.lean:135). Assembly: `gapLaw_of_floor_and_seed` (SignTransport.lean:208),
  `gapLaw_of_opening_and_sign` (GapTestAssembly.lean:20).
- After Theorem 1.1: opposite pairs and `⌈h/2⌉` evaluations `gapTestPolynomial_firstHalf_iff` (GapLawExamples.lean:70);
  independence of the tied entry `gapTestPolynomial_eq_of_tie` (GapTest.lean:91); axial maximum and the
  transverse bond `gapTestPolynomial_east_transverse` (GapLawExamples.lean:41); `η = -1` read half a turn later
  `transverse_half_turn` (AxialMarks.lean:67); `r₀ = b` `north_axial_zero_middle` (AxialMarks.lean:59); `c ≠ d` vanishing only at the
  middle angle `east_axial_zero_middle` (AxialMarks.lean:42); axial square `axial_mark_eq_square_min` (GapLawExamples.lean:97),
  `axial_gap_open_iff_both_hoppings` (GapLawExamples.lean:119), `axial_single_band_if_missing_hop` (GapLawExamples.lean:154); example
  `(3, -1, 1, 0)` `diagonal_example_mark` (GapLawExamples.lean:181), `diagonal_example_complementary_gap` (GapLawExamples.lean:188).
- **Remark 1.2** (Relation to Han's theorem). `MainResults`: `remark_1_2_parameters`,
  `remark_1_2_closed_gap`, `remark_1_2_dual_resonance`. Scaling by `b`
  `han_eastward_normalization` (HanRemark.lean:22); `b < 0` `negativeScale_filling` (NegativeScale.lean:13); Han's parameters and the
  dual `han_example_parameters` (HanRemark.lean:53); golden flux in DC `goldenFlux_DC` (GoldenFlux.lean:93) (`goldenFlux_properties` (GoldenFlux.lean:15));
  `𝒫(π) = 0` `han_mark_pi` (HanRemark.lean:61); the closed gap `han_example_gap` (HanRemark.lean:67), `han_golden_gap` (HanRemark.lean:87); resonance,
  vanishing dual bond and mirror partner `han_dual_resonant_partner` (HanRemark.lean:141), from
  `cutPhase_resonant` (HanCutMirror.lean:13), `han_dual_cut` (HanRemark.lean:100), `eastwardCutPhase_reflect` (HanCutMirror.lean:73),
  `cut_two_independent_at_same_energy` (HanCutMirror.lean:108); independent half-rows `han_dual_halves_independent` (HanRemark.lean:116).

## §2 The density of states and the restoring path

### §2.1 The site spectral probability and the trace per site

- `UV = ωVU` `landauEastNorth` (LandauGauge.lean:86); straight hops in the Landau gauge `landauHop_eq_axial_zpow` (MagneticWalkGeometry.lean:53);
  change of gauge `landauGauge_intertwines` (LandauGauge.lean:51); triangle and square phases
  `magneticHalfTriangle_phase` (MagneticWalkGeometry.lean:147), `magneticUnitSquare_phase` (MagneticWalkGeometry.lean:159).
- (2.1) for continuous `Φ` `integral_siteEnergyMeasure_continuous` (SiteMeasure.lean:93); for bounded Borel `Φ`
  `borel_operator` (BorelCalculus.lean:135) (`borelCFC_spec` (BorelCalculus.lean:91), `borel_real_unique` (BorelUnique.lean:14), `borel_indicator_projection` (BorelIndicator.lean:16));
  `F(E) = ν_H(]-∞, E])` `integratedCount_eq_siteCDF` (SiteMeasure.lean:153).
- Reversed-phase translations commute with the hops `magneticHop_opposite_commute` (Covariance.lean:15) and with
  `H` `hamiltonian_opposite_commute` (Covariance.lean:29); the diagonal does not depend on the site
  `diagonal_eq_origin_of_opposite_commute` (Covariance.lean:83); `τ(Π) = 0 ⇒ Π = 0`
  `covariant_projection_eq_zero` (CovariantProjection.lean:12); full support `siteEnergyMeasure_Ioo_pos` (Covariance.lean:97).
- `F = N` between the edges and the edges lie in `σ(H)` `integratedCount_eq_inside_edges` (GapEdges.lean:203),
  `edges_boundedGap` (GapEdges.lean:258); conversely `boundedGap_eq_edges` (GapEdges.lean:62).
- `τ` is tracial `originTrace_cyclic` (MagneticTrace.lean:126) (closed walks `magneticWalk_origin_cyclic` (MagneticWalkGeometry.lean:167)).
- Stability of the filling in a gap (Kato) `eventually_integratedCount_movingEnergy_eq_kato` (MovingFermiCount.lean:14)
  (`eventually_integratedCount_eq` (FermiProjection.lean:180), `projectionBridge_intertwines` (GapRigidity.lean:21),
  `trace_eq_of_nearby_projections` (GapRigidity.lean:73)).

### §2.2 Jacobi operators and the restoring path

- `ν_H` is the phase mean of `ν_{J_φ}` `siteEnergyMeasure_eq_bind_rows` (JacobiSiteMeasure.lean:312); common spectrum
  `eastwardJacobi_spectrum_eq_plane` (DirectIntegralSpectrum.lean:286), `diagonalJacobi_spectrum_eq_plane` (DiagonalSpectrum.lean:94).
- Bond-modulus identity (2.2) `squaredBond_formula` (JacobiExchange.lean:11); closed-walk moments
  `eastwardRow_moments_swap` (JacobiExchange.lean:38); exchange `siteEnergyMeasure_eastward_exchange` (JacobiExchange.lean:55); the two
  diagonals `siteEnergyMeasure_diagonal_invariants` (JacobiExchange.lean:69); transposition and sign
  `siteEnergyMeasure_transposeHops` (RestoringSymmetries.lean:124), `siteEnergyMeasure_alternateHops` (RestoringSymmetries.lean:134).
- **Proposition 2.1** (Restoring the hops). `MainResults`: `proposition_2_1`,
  `proposition_2_1_site_probability`. `chosenRestoringPath_parameters` (ChosenRestoringPath.lean:111),
  `chosenRestoringPath_siteMeasure` (ChosenRestoringPath.lean:94); endpoint form used for Theorem 1.1 `restoring_endpoint` (RestoringSymmetries.lean:236);
  `C ≥ |D|`, `CD = cd`, `C + D = M`, `C > 0`: `restoringC_ge_abs` (RestoringParameters.lean:25), `restoringC_mul_D` (RestoringParameters.lean:31),
  `restoringC_add_D` (RestoringParameters.lean:36), `restoringC_pos` (RestoringParameters.lean:40).
- Root-modulus bound (2.4) `restoring_root_norm_le` (RestoringParameters.lean:92) (`MainResults`: `equation_2_4`).
- Layer stack `restoringLayerStack_character` (RestoringLayerStack.lean:64), `restoringStackHamiltonian_slice` (RestoringLayerStack.lean:197),
  `layerStack_hop_character` (HarmonicSetup.lean:28), `layerStack_hop_log_deriv` (HarmonicSetup.lean:37), `restoringStack_layer_commute` (LayerStackSymmetry.lean:31),
  `restoringStack_planar_commute` (LayerStackSymmetry.lean:53).

## §3 First reflection between free chains

### §3.1 One crossing for each chain spacing

- (3.1) and the symmetry at `φ = 0` `restoring_mirror_coefficients` (DiagonalJacobi.lean:118); free filling
  `restoring_zero_count_at_label` (FreeChainMomentum.lean:273); resonance `rowFreeEnergy_eq_at_resonance_iff` (HarmonicSchur.lean:35); midpoint
  step `harmonic_step_midpoint` (HarmonicSetup.lean:19); small distant detunings `harmonic_small_distant_detuning` (HarmonicSetup.lean:70);
  the two routes for `h = 2` `weakReflection_two_routes` (ReflectionFactors.lean:249), `weakReflection_two_detuning` (WeakReflectionExamples.lean:16),
  `weakReflection_two_common_numerator` (WeakReflectionExamples.lean:26), `weakReflection_two_binomials` (WeakReflectionExamples.lean:66).
- **Lemma 3.1** (Leading reflection coefficient). `MainResults`: `lemma_3_1`.
  `leadingReflectionCoefficient` (MainTheorem.lean:209). `A` is defined by the product formula (3.2):
  `leadingAmplitude` (LeadingCoefficient.lean:198); every ordering of the roots gives it `leadingAmplitude_eq_product` (LeadingCoefficient.lean:263).
  Step 1 `reflectedRow_spectrum_and_green` (ReflectedOperator.lean:97); Step 2
  `effectivePair_forward_eq_power_mul_quotient` (AmplitudeCofactor.lean:19), `forwardQuotient_free_denominator` (AmplitudeCofactor.lean:30),
  `forwardQuotient_free_eq_leadingAmplitude` (AmplitudeCofactor.lean:67), `effectivePair_forward_normalized_tendsto` (AmplitudeCofactor.lean:142);
  Step 3 `leadingNumerator_eq_paired` (LeadingCoefficient.lean:206), `Reflection.midpoint_factor_product` (ReflectionPairs.lean:92),
  `Reflection.midpoint_factor_product_ne_zero_iff` (ReflectionPairs.lean:110), `Reflection.paired_mark` (IrrationalReflection.lean:51); vanishing
  criterion `leadingAmplitude_ne_zero_iff` (LeadingCoefficient.lean:271).
- After Lemma 3.1: `|Δ_ν|` `detuning_product_norm` (ReflectionFactors.lean:41), `row_detuning_product` (ReflectionFactors.lean:60); full-period
  cofactor `= q` `cut_bond_product_primitive` (ReflectionFactors.lean:120); `L = (v/z)(1 + uz/z₊)(1 + uz/z₋)`
  `forward_double_factor` (ReflectionFactors.lean:111); `sL = sx(1 + z)` `one_factor_cancellation` (ReflectionFactors.lean:129).

### §3.2 Opening a gap with one reflected wave

- **Lemma 3.2** (Testing an energy and a point force). `MainResults`: `lemma_3_2_trial`,
  `lemma_3_2_reciprocity`. `rowTransferTrial_spectral_margin` (TransferTrial.lean:127); reciprocity (3.4)
  `rowPointForce_reciprocity` (TrialForce.lean:44).
- **Proposition 3.3** (Opening and central sign on the symmetric Jacobi operator).
  `MainResults`: `proposition_3_3`. `weakGap_openingAndCentralSign` (WeakGapCentreSign.lean:53). Centring equations (3.5)
  `centreGraph` (WeakGapCentreSign.lean:42); uniqueness `responseCrossing_graph_unique` (ResponseUniformDiagonal.lean:39); `O(s²)`
  `actualCrossing_graph_quadratic` (CrossingQuadraticGraph.lean:13); exclusion and sign `weakGap_centreMirrorMargin` (WeakGapWaveMargin.lean:750); filling
  (Step 5) `weakGap_count_at_label` (WeakGapFilling.lean:33), by weak convergence through the continuous calculus
  `integratedCount_tendsto_moving_of_free_continuous` (StandingWaveFilling.lean:25). The central sign for every restoring
  path `weakSignInputs` (WeakGapCentreSign.lean:100).

## §4 The logarithmic potential on the spectrum

- **Theorem 4.1** (Value on the spectrum). `MainResults`: `theorem_4_1`. `valueOnSpectrum` (ValueOnSpectrum.lean:14);
  on every restoring path `restoringFloor_all` (FloorClosedRegions.lean:154).
- Step 1: scalar Thouless formula `southeastThouless_real_integral` (ScalarThoulessIntegral.lean:101),
  `southeastThouless_real` (ScalarThoulessReal.lean:409); mean logarithmic bond `restoringCircleBond_log_mean` (JacobiCircleTransfer.lean:66);
  nonnegativity `physicalDividedLyapunov_nonneg` (FloorAssembly.lean:22).
- Step 2: the zero-exponent theorem of Jitomirskaya–Marx in the closed regions II and III,
  proved for their couplings (`jm_zeroExponent_closedRegions` (JMZeroExponent.lean:520), `MainResults`:
  `theorem_4_1_step_2`): real-phase formula for couplings whose bond has no real zero
  `jmCanonical_unscaled_nonsingular` (JMZeroExponent.lean:297) (from `jm_real_formula_of_nonzeroProduct` (JMDenseExtension.lean:226),
  `jmNonzeroProductFormula_of_positiveRegularDichotomy` (JMRealFormula.lean:196)
  and Avila's criterion `jmPositiveRegularDichotomy_actual` (JMAvilaAssembly.lean:371)); every coupling, bonds with zeros
  included, by approximation inside the region and joint continuity
  `jmCanonical_unscaled_eq_logC` (JMZeroExponent.lean:334), `jmShiftLyapunov_continuousAt` (JMDenseExtension.lean:129); the bond as a restoring
  bond `jmCanonical_bond_data` (JMZeroExponent.lean:97).
- Step 3: `physicalDivided_vanishing_of_closedRegions` (FloorClosedRegions.lean:123); case i (an axial hop survives)
  `jmAxial_north_vanishing_closed` (FloorClosedRegions.lean:19), region III `restoration_regionIII` (JMRegions.lean:63), sign gauge
  `axialUnitHops_siteEnergyMeasure` (AxialSignReduction.lean:203); case ii (parity sublattices) `jmParity_vanishing_closed` (FloorClosedRegions.lean:85),
  `jmParity_real_floor` (ParitySquareFloor.lean:151), region II `parityCouplings_regionII` (JMRegions.lean:74); uncoupled chains
  `freeSoutheast_spectral_zero_growth` (FloorBridge.lean:263).
- After Theorem 4.1: flux lift `eastwardJacobiOperator_add_one_flux` (FluxLift.lean:77); `C = ρ(|r₀|; cd)`
  `restoringC_eq_largest_root_radius` (ReflectionFactors.lean:218), `ρ` `rootRadius` (ReflectionFactors.lean:135), monotone `rootRadius_mono_abs` (ReflectionFactors.lean:138),
  `ρ(c + d; cd)` `rootRadius_diag` (ReflectionFactors.lean:152), root moduli `rootRadius_eq_max_norm` (ReflectionFactors.lean:179); the original
  lattice `originalLattice_floor` (OriginalFloorRadius.lean:12); axial root radii at most `sC` `jmAxialRadius_le` (AxialCouplingReduction.lean:17); the
  unit axial square `unitAxialSquare_chambers_eq_open_path_charpoly` (AxialChambersHeightExample.lean:880),
  `unitAxialSquare_chambers_height_periodLyapunov_real` (AxialChambersHeightExample.lean:627),
  `unitAxialSquare_siteLogPotential_eq_chambers_height_real` (AxialChambersHeightExample.lean:893),
  `unitAxialSquare_chambers_gap_unique_peak` (AxialChambersHeightExample.lean:469).

## §5 Restoring the hoppings

- (5.1) `gapLogPotential_hasDerivAt` (GapLogDerivative.lean:12), `planeRealGreen_hasDerivAt` (PlaneGreenDerivative.lean:34); `G_H` is the phase mean of
  `G_{J_φ}` `planeGreen_eq_southeast_phase_mean` (VerticalResponse.lean:134).
- **Proposition 5.1** (A vacancy and the change in gap height). `MainResults`:
  `proposition_5_1`. `restoringVacancy_height` (MainTheorem.lean:252) (`restoringVacancy_height_proposition` (VacancyHeight.lean:38)).
  Step 1 `gapSitePotential_unique_interior_max` (GapMaximum.lean:105), `upperSemicontinuous_siteLogPotential_path` (GapJointSemicontinuity.lean:130),
  `planeGreen_critical_branch` (GapCriticalBranch.lean:35); Step 3 `reverseField_power_origin_real` (ReverseFieldResponse.lean:46),
  `horizontal_axis_balance_resolvent_all_flux` (QuadrantPairing.lean:128), `vertical_axis_balance_resolvent_all_flux` (QuadrantPairing.lean:139),
  `restoringVelocity_source` (QuadrantResponse.lean:168); Step 4 (5.3) `quadrantResponse_eq_force_all_flux` (QuadrantAllFlux.lean:36),
  `quadrantForce_at_stationary_differentiated` (QuadrantAllFlux.lean:117); Step 5 `hasDerivAt_gapLogPotential_moving` (GapCriticalBranch.lean:73),
  `hasDerivAt_magnetic_trace_cfc_integrated` (TraceDerivative.lean:249), `restoringGap_height_derivative_all_flux` (HeightDerivative.lean:12).
- **Corollary 5.2** (Persistence). `MainResults`: `corollary_5_2`.
  `restoringGap_persistence` (MainTheorem.lean:286) (`gap_persists` (Persistence.lean:223), `gap_persists_log` (Persistence.lean:90)); the gap height is
  nondecreasing while the gap stays open, by the stability of the filling
  `logHeight_monotoneOn` (Persistence.lean:29).

## §6 A cancelled reflection and the list of gaps

- **Lemma 6.1** (A force at the centre of a symmetric Jacobi operator moves that site).
  `MainResults`: `lemma_6_1`. `mirror_resolvent_at_origin_ne_zero` (MirrorResponse.lean:125)
  (`central_response_ne_zero` (MirrorResponse.lean:63); for `J₀` `restoringMidpointGreen_re_ne_zero` (MirrorSignTransport.lean:38)).
- Full-strength sign identity (6.1) `restoringMirrorSign` (MainTheorem.lean:117) (`MainResults`: `equation_6_1`;
  `mirrorSign_transport` (SignTransport.lean:56), fixed energy `eventually_fixedEnergy_inside_same_edges` (MovingFermiCount.lean:159)); the tie
  example `tiedAxial_opposite_centre_sign` (TiedAxialExample.lean:70).
- **Proposition 6.2** (Closing of the gap). `MainResults`: `proposition_6_2`.
  `restoringGap_closing` (MainTheorem.lean:320) (`cancellation_edges_eq` (GapClosing.lean:29), `cancellation_both_signs_closedBounds` (LeadingCoefficient.lean:450),
  `cancellation_increase_chain` (LeadingCoefficient.lean:22), `cancellation_cross_strict` (LeadingCoefficient.lean:407)).
- Proof of Theorem 1.1. Step 1: `openingFromInputs` (SignTransport.lean:152), `gapLaw_closing` (GapClosing.lean:90). Step 2:
  `gapLaw_exhaustion_of_eastwardJacobiLabels` (GapLawAssembly.lean:57); gap labelling of Damanik–Fillman–Zhang
  `dfz_corollary_1_3_harper_circle` (JacobiGapLabeling.lean:34), from `dfz_corollary_1_3_continuous_circle` (DFZContinuousCircle.lean:80); unique
  invariant measure `eastwardCircle_invariant_probability_unique` (InvariantProbability.lean:26); distinct gaps
  `integratedCount_lt_for_distinct_boundedGaps` (GapLawAssembly.lean:33); unique label `filling_injective` (GapEdges.lean:110).

## Appendix A. Gap edges, decay, the vacancy, and finite-period estimates

### A.1 Weak-gap edges, site resolvent, decay, and the vacancy

- Propositions A.1, A.2 and Corollary A.3 with one centring solution of (3.5):
  `weakGap_appendix` (WeakGapAppendix.lean:16) (`MainResults`: `appendix_A_1_same_centre`).
- **Proposition A.1** (Both edges of the weak gap). `MainResults`: `proposition_A_1`.
  `weakGap_edges` (WeakGapEdges.lean:50) (statement `WeakEdgesAt` (ResponseWeakHeight.lean:97); comparison `edge_comparison_from_trials` (WeakGapEdges.lean:16);
  exclusion `nearEdge_exact_exclusion` (WeakGapWaveMargin.lean:1259)).
- **Proposition A.2** (Site resolvent and decay between the two edges). `MainResults`:
  `proposition_A_2`. `weakGap_response` (MainTheorem.lean:166) (statement `WeakResponseAt` (MainTheorem.lean:149); holomorphic branch
  `weakRow_error_holomorphic` (WeakRowHolomorphic.lean:13); Lyapunov estimate `lyapunov_uniform_of_graph` (WeakGapLyapunovGrowth.lean:199); the midpoint
  `weakGap_midpoint_response` (WeakGapMidpoint.lean:54)).
- **Corollary A.3** (The plane site resolvent and the vacancy). `MainResults`:
  `corollary_A_3_vacancy`, `corollary_A_3_plane`. `weakGap_vacancy` (ResponseWeakHeight.lean:141) (statement
  `WeakVacancyAt` (ResponseWeakHeight.lean:113)) and `weakGap_plane_interior` (WeakGapPlaneInterior.lean:97) (Cauchy estimate `interiorProfile_norm` (InteriorResponse.lean:13)).

### A.2 Strict growth of the gap height

- Two-energy identity `quadrantForce_twoEnergy_pair_all_flux` (QuadrantAllFlux.lean:72).
- **Corollary A.4** (Strict growth of the gap height). `MainResults`: `corollary_A_4`.
  `restoringGap_height_strict_derivative` (StrictHeight.lean:15) (`vacancy_nonzero_vertical_response` (VerticalResponse.lean:143); left
  derivative at `s = 1` `restoringGap_height_left_derivative` (HeightLeftDerivative.lean:9)).

### A.3 Large-square limit, edge continuity, and the rational-flux potential

- Large-square limit `tendsto_squareProbability_integral` (FiniteSquareLimit.lean:157).
- Lipschitz gap edges `edges_lipschitz_of_trace` (EdgeLipschitz.lean:256), `hopping_edges_lipschitz` (EdgeLipschitz.lean:270) (sandwich
  `count_norm_sandwich_of_trace` (EdgeLipschitz.lean:244), monotonicity `integratedCount_antitone` (EdgeLipschitz.lean:166)).
- **Proposition A.5** (Potential on the spectrum at rational flux). `MainResults`:
  `proposition_A_5`. `rationalSpectrum_potential_bounds` (MainTheorem.lean:340) (winding structure
  `windingCoefficient_noncentral_energy_independent` (RationalWindingCorners.lean:82), `rationalCharacteristic_central_add_wraps` (RationalWindingCorners.lean:100);
  upper bound `rationalChambersWrapSum_norm_le` (RationalBandBound.lean:36), `rationalChambersCentral_norm_le_on_block_zero` (RationalBandBound.lean:82),
  `rationalPlane_potential_upper_via_real_Haar` (RationalPotentialUpperReal.lean:11); lower bound
  `rationalChambersShiftedPolynomial_constant` (RationalPotentialLowerReal.lean:25), `rationalPlane_potential_lower_via_real_Haar` (RationalPotentialLowerReal.lean:91)).
