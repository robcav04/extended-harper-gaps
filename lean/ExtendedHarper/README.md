# The library `ExtendedHarper`

A Lean 4 formalisation (Lean v4.35.0-rc3, Mathlib `5e0c4e52`) of the paper's gap test for the
magnetic Hamiltonian with east, north, southeast and northeast hops. The root file
`ExtendedHarper.lean` imports every module. The main theorem is
`ExtendedHarper.extendedHarper_theorem_1_1` (in `MainTheorem.lean`); `MainResults.lean` lists
every result of the paper in the paper's order with its `#print axioms`, and `../MAP.md` maps
the paper to the declarations. No axiom is declared and no proof is left open; every result
depends only on `propext`, `Classical.choice` and `Quot.sound`.

Each line below is one file or a group of files: what it contains, and the part of the paper
it serves.

## Statements and assembly

| Files | Contents | Paper |
|---|---|---|
| `MainResults` | every result of the paper, numbered results under their numbers, one `#print axioms` each | all |
| `Statement` | the integrated density of states, gap edges, filling, midpoint angles, `mark`, bounded gaps, and the statement `GapLaw` | Theorem 1.1 |
| `GapTest` | the printed test polynomial (1.1) for each choice of a largest entry and the printed statement `GapTest`; `GapTest ↔ GapLaw` | Theorem 1.1 |
| `MainTheorem` | `extendedHarper_theorem_1_1`, `extendedHarper_gap_test`, `extendedHarper_bounded_component_label`, and the final forms of Lemma 3.1, Propositions 5.1, 6.2, A.2, A.5, Corollary 5.2 and (6.1) | Theorem 1.1, §§3–6, Appendix A |
| `SignTransport`, `GapTestAssembly`, `GapClosing`, `BoundedComponentLabel` | the proof of Theorem 1.1 from Theorem 4.1 and Proposition 3.3: sign transport, opening, closing, the component form | §6, proof of Theorem 1.1 |
| `GapLawAssembly` | exhaustion of the bounded gaps by the labels | §6.3 |

## §1 Examples and remarks

| Files | Contents | Paper |
|---|---|---|
| `GapLawExamples`, `AxialMarks` | opposite midpoint angles, ties, axial forms of the test, the axial square, the example `(3, -1, 1, 0)` | paragraphs after Theorem 1.1 |
| `HanRemark`, `HanCutMirror`, `GoldenFlux`, `NegativeScale` | Han's parameters, the closed gap at the golden flux, the dual cut and its mirror partner, `b < 0` | Remark 1.2 |

## §2.1 The Hamiltonian, the site spectral probability and the trace per site

| Files | Contents | Paper |
|---|---|---|
| `Operator` | the bounded magnetic Hamiltonian in the symmetric gauge | (2.1) |
| `LandauGauge`, `MagneticWalkGeometry` | Landau gauge, `UV = ωVU`, change of gauge, magnetic phases of walks | §2.1 |
| `MagneticTrace` | the trace per site on the magnetic algebra | §2.1 |
| `SiteMeasure` | the site spectral probability and `F(E) = ν_H(]-∞, E])` | (2.1) |
| `BorelApprox`, `BorelCalculus`, `BorelCalibration`, `BorelIndicator`, `BorelLimit`, `BorelReal`, `BorelStrong`, `BorelUnique`, `IntervalSpectralProjection` | the bounded Borel functional calculus and spectral projections (Mathlib has only the continuous calculus) | (2.1) |
| `Covariance`, `CovariantProjection` | reversed-phase translations, site independence, `τ(Π) = 0 ⇒ Π = 0`, full support | §2.1 |
| `GapEdges` | gap edges and bounded gaps | §2.1 |
| `FermiProjection`, `MovingFermiCount`, `GapRigidity` | stability of the filling in a gap (Kato's intertwiner) | §2.1 |
| `FluxSiteContinuity` | norm bounds for the hops and for `H`, and weak continuity of the site spectral probability in the flux | §2.1; Corollary 5.2 (bounded maximisers) |

## §2.2 Jacobi operators and the restoring path

| Files | Contents | Paper |
|---|---|---|
| `TransverseFourier`, `TransverseHops`, `DirectIntegralNorm` | the partial Fourier transform to rows | §2.2 |
| `JacobiRows`, `JacobiOperator`, `JacobiPhase` | the eastward Jacobi operators `J_φ` and their covariance | §2.2 |
| `DirectIntegralSpectrum`, `SpectralTrial`, `DiagonalCoordinates`, `DiagonalSpectrum`, `DiagonalJacobi` | the common spectrum of the rows; the southeast chains and the mirror row (3.1) | §2.2, §3.1 |
| `JacobiMoments`, `JacobiSiteMeasure`, `JacobiWalks`, `JacobiExchange` | `ν_H` as the phase mean of `ν_{J_φ}`, the bond-modulus identity (2.2) and the exchange | §2.2 |
| `RestoringParameters`, `RestoringSymmetries`, `RestoringEndpointCases`, `ChosenRestoringPath` | the restoring path, (2.3), the root-modulus bound (2.4), Proposition 2.1 | §2.2 |
| `RestoringLayerStack`, `LayerStackSymmetry`, `RestoringLiteralInterfaces`, `HarmonicSetup` | the layer stack; identities for the harmonic momenta | §2.2, §3.1 |

## §3 First reflection between free chains

| Files | Contents | Paper |
|---|---|---|
| `HarmonicRows`, `HarmonicSchur`, `ForwardDetuning`, `ForwardResponse`, `FreeChainMomentum` | row waves, harmonic momenta and detunings, the free filling | §3.1 |
| `ReflectedBond`, `ReflectedOperator`, `RowGauge`, `FinitePath`, `Reflection`, `IrrationalReflection` | the factor reflection and the rephased operator `J^♯` | Lemma 3.1, Step 1 |
| `EffectivePair`, `EndpointSchur`, `GuardCofactor`, `GuardLeakage`, `IntervalSchur`, `Tridiagonal`, `AmplitudeCofactor`, `AmplitudeParity`, `CrossingImplicit`, `CrossingQuadraticGraph` | the finite harmonic box, the effective matrix (3.3), the centring equations (3.5) | Lemma 3.1, Step 2; Proposition 3.3 |
| `LeadingCoefficient`, `ReflectionPairs`, `ReflectionFactors`, `WeakReflectionExamples`, `CancellationGeometry` | the leading reflection coefficient (3.2), its vanishing criterion, the factorisations after Lemma 3.1; the crossing argument of §6.2 | Lemma 3.1, Step 3; §3.1; §6.2 |
| `TransferTrial`, `TrialForce` | testing an energy and a point force | Lemma 3.2 |
| `WeakGapCentreSign`, `WeakGapWaveMargin`, `WeakGapCommonWaves`, `WeakGapFilling`, `StandingWaveFilling`, `StandingWaveTrials`, `StandingWaveCutoff`, `StandingWaveResolvent`, `StandingWaveMidpointAsymptotic`, `ExponentialTails`, `ExponentialSchur`, `WeakEdgesLocal`, `PhaseLiftEstimates`, `ComplexLift` | opening of the weak gap, the central sign, the filling (Step 5) | Proposition 3.3 |

## §4 The logarithmic potential on the spectrum

| Files | Contents | Paper |
|---|---|---|
| `ValueOnSpectrum`, `FloorAssembly`, `FloorBridge`, `FloorClosedRegions` | Theorem 4.1 and its three steps | Theorem 4.1 |
| `ScalarThouless`, `ScalarThoulessIntegral`, `ScalarThoulessLimit`, `ScalarThoulessReal`, `ReflectionTilings`, `OffRealTransferBound`, `RealBoundary` | the scalar Thouless formula for the southeast Jacobi operators | Theorem 4.1, Step 1 |
| `DividedTransfer`, `UndividedTransfer`, `UndividedLyapunov`, `JacobiCircleTransfer`, `JacobiCocycleProducts`, `JacobiCocycleEstimates`, `JacobiBondLogMean`, `JacobiBondGauge`, `JacobiRealRow`, `JacobiPeriodicGrowth` | transfer matrices, Lyapunov exponents, the mean logarithmic bond `log C` | Theorem 4.1, Step 1 |
| `JMZeroExponent`, `JMRegions`, `JMDenseExtension`, `JMRealFormula` | the zero-exponent theorem of Jitomirskaya–Marx in the closed regions II and III, for their couplings | Theorem 4.1, Step 2 |
| `AxialSignReduction`, `AxialCouplingReduction`, `ParityReduction`, `ParitySquareFloor`, `JMSpectralPullback`, `FluxLift` | placing the restoring path in the regions II and III | Theorem 4.1, Step 3 |
| `OriginalLatticeFloor`, `OriginalFloorRadius`, `AxialChambersHeightExample` | the original lattice, `C = ρ(|r₀|; cd)`, the unit axial square at rational flux | paragraphs after Theorem 4.1 |

## The Jitomirskaya–Marx and Avila theory (cited in Theorem 4.1, Step 2)

| Files | Contents | Paper |
|---|---|---|
| `JMAvilaAssembly`, `JMBoundedStrip`, `JMRegularActualTests`, `JMRegularPerturbations`, `JMRegularProjectorBound`, `JMRegularProjectorDamped`, `JMRegularProjectors`, `JMRegularRecenter`, `JMRegularTrace`, `JMProjectorLimit`, `JMParameterLogMean`, `JMParameterProjectorTests`, `JMShiftedFourierPerturbation`, `JMStripExponentialPerturbation`, `JMInvariantSplittingDichotomy`, `JMSplittingPositiveGrowth`, `JMDichotomyGauge`, `JMDichotomyResolvent` | Avila's criterion: positive regular growth gives an exponential dichotomy | JM Theorem 5.1 (real phase) |
| `JMAcceleration`, `JMSL2Acceleration`, `JMPhysicalAcceleration`, `JMNormalizationBridge`, `JMPeriodTrace`, `JMTraceRadius`, `JMTraceTruncation`, `JMLaurentEnvelope`, `JMMahlerEnvelope`, `JMFiniteSlopes`, `JMRegularityReduction`, `JMLargeShift`, `JMLargeShiftLyapunov`, `JMUniformRotationAverages` | quantised acceleration, large-shift asymptotes and the convex-slope inference | JM Theorem 5.1 (real phase) |
| `AnalyticJointLyapunovContinuity`, `AnalyticNonsingularContinuity`, `AnalyticShiftContinuity`, `AnalyticPositiveLyapunovContinuity`, `AnalyticNonsingularLDT`, `AnalyticPeriodicConvexGrowth`, `AnalyticPeriodicDetIntegrable`, `AnalyticDetSquareRoot`, `AnalyticDetSquareRootCocycle`, `AnalyticDetDoubleCover`, `AnalyticStripDetCover`, `AnalyticStripLogNormConvex`, `AnalyticFiniteProductProxy`, `AnalyticFourierApprox`, `AnalyticGrowthEndpointProxy`, `AnalyticAvalancheGapBridge`, `AnalyticAvalanchePositiveApproximation`, `ConvexShiftDerivativeBridge`, `CompactPhaseIntegral` | joint continuity of the Lyapunov exponent for analytic cocycles, also with determinant zeros | JM Theorems 1.2 and 2.19 |
| `AvalancheDetNormalization`, `AvalancheGapArithmetic`, `AvalancheGapBridge`, `AvalancheInductionChain`, `AvalancheIteration`, `AvalancheLengthRounding`, `AvalancheLongScaleStep`, `AvalancheMean`, `AvalanchePrinciple`, `AvalancheRationalTerminal`, `AvalancheScaleInduction`, `AvalancheScaleSeed`, `AvalancheScaleStep`, `AvalancheScaleWindow`, `AvalancheSingularSplit`, `AvalancheTripleBlocks`, `AvalancheWindowArithmetic`, `ShiftedAvalancheStep` | the avalanche principle and the Bourgain–Jitomirskaya scale induction | JM, Section 2 |
| `CocycleLyapunov`, `CocycleNormalizedExponent` | the Lyapunov exponent of a `2 × 2` cocycle along the rotation, and its normalisation by the determinant | JM, Section 2 |
| `CocycleLevelPolynomials`, `CocycleOneStep`, `CocyclePolynomialDegree`, `NormalizedGrowthLevelSet`, `PhasePolynomial`, `NearRationalPhases`, `ScaleContinuedFraction`, `RotationHarmonicBlocks`, `RotationPacking`, `RotationSmallDivisors`, `OrbitFejer`, `OrbitFourierTail`, `FejerDeviationScales` | large-deviation estimates along the irrational rotation | JM, Section 2 |
| `StripAnalyticEnergy`, `StripAnalyticLocalEnergy`, `StripFourierEstimate`, `StripGreenEstimate`, `HorizontalSubmean`, `VerticalSubmeanConvex`, `TransferCircleFourier`, `TransferHilbertEnergy`, `TransferInverseBound`, `TransferStripFourier`, `ShiftedJacobiGrowth`, `ShiftedLargeDeviation`, `PeriodRadiusContinuity` | subharmonic and Fourier estimates on strips for the complexified transfer | JM, Section 2 |

## §5 Restoring the hoppings

| Files | Contents | Paper |
|---|---|---|
| `GapLogPotential`, `GapLogDerivative`, `PlaneGreenDerivative`, `RationalVerticalLog` | the logarithmic potential `𝒰` and (5.1) | §5 |
| `GapMaximum`, `GapJointSemicontinuity`, `GapCriticalBranch`, `PlaneVacancy`, `VacancyRankOne`, `VacancyHeight` | the unique interior maximum and the vacancy mode | Proposition 5.1, Steps 1–2 |
| `QuadrantWeights`, `QuadrantWeightedOperator`, `QuadrantResponse`, `QuadrantAxisBalance`, `QuadrantPairing`, `QuadrantSourceIdentity`, `QuadrantHeightPrinted`, `QuadrantAllFlux`, `ReverseFieldResponse`, `PlaneWeightedShift`, `VerticalResponse` | midpoint weights, axis balance, the weighted lattice equation (5.3), the quadrant identity (5.2) | Proposition 5.1, Steps 3–4 |
| `TraceDerivative`, `PolynomialApprox`, `RestoringGapTrace`, `HeightDerivative`, `IrrationalOrdinaryRowGrowth` | the trace derivative in `log s` | Proposition 5.1, Step 5 |
| `Persistence`, `GapPersistence` | persistence of the gap at fixed filling | Corollary 5.2 |

## §6 A cancelled reflection and the list of gaps

| Files | Contents | Paper |
|---|---|---|
| `MirrorResponse`, `MirrorSignTransport`, `TiedAxialExample` | the central response, the sign transport (6.1), the tie example | Lemma 6.1, §6.1 |
| `JacobiGapLabeling`, `DFZContinuousCircle`, `InvariantProbability`, `SchwartzmanCircle`, `EastwardSuspensionDrift` | gap labelling of the eastward Jacobi operators (Damanik–Fillman–Zhang, Corollary 1.3) | §6.3 |
| `ContinuousCircleJacobi`, `ContinuousCircleJacobiIDS`, `ContinuousCircleCutBlocks`, `ContinuousCircleDFZCaseOne`, `ContinuousCircleDFZCaseTwo`, `ContinuousCircleDFZCutIncrement`, `ContinuousCircleDFZPhase`, `ContinuousCircleDFZSuspend`, `ContinuousCircleNoCutOscillation`, `CircleCutRecurrence`, `CircleSuspensionGluing`, `ProjectiveLiftComparison` | the DFZ suspension and oscillation argument for continuous circle samplings | §6.3 (DFZ) |
| `JacobiAveragedMoments`, `JacobiCofinalOscillation`, `JacobiCutBlockOscillation`, `JacobiCutBlockSpectrum`, `JacobiDirichletLift`, `JacobiFiniteCutCounts`, `JacobiFiniteEmpirical`, `JacobiGapColumns`, `JacobiLabelModulus`, `JacobiPointwiseIDS`, `JacobiPrincipalAngle`, `JacobiProjective`, `JacobiStepLift`, `JacobiSturmCount`, `JacobiSturmLDL`, `JacobiSturmRecurrence`, `JacobiSuspension`, `JacobiSuspensionPhase`, `JacobiUnstableData`, `JacobiZeroNodeLift`, `JacobiZeroNodeSturm`, `FiniteJacobiMoments`, `FiniteJacobiRows` | finite Jacobi matrices, Sturm counts, lifts and the pointwise density of states | §6.3 (DFZ) |

## Appendix A

| Files | Contents | Paper |
|---|---|---|
| `WeakGapAppendix` | Propositions A.1, A.2 and Corollary A.3 with one centring solution | A.1 |
| `WeakGapEdges`, `WeakGapEndpointCutoff`, `WeakGapEndpointAverage`, `WeakGapEdgeScale`, `WeakGapCarrier`, `WeakGapCarrierLift`, `WeakGapAngleChart`, `WeakGapStateDeterminant` | both edges of the weak gap | Proposition A.1 |
| `WeakGapResponseDiagonal`, `WeakGapLyapunovGrowth`, `WeakGapMidpoint`, `WeakRowHolomorphic`, `WeakRowHolomorphicCore`, `RowResponse`, `ResponseComplexBranch`, `ResponseComplexRemainder`, `ResponseComplexSchur`, `ResponseCone`, `ResponseGapResolvent`, `ResponseGrowthScale`, `ResponseLiftBounds`, `ResponseLyapunovGauge`, `ResponseRetainedDefect`, `ResponseSourceProfile`, `ResponseSpliceError`, `ResponseUniformDiagonal`, `ResponseUniformGrowth`, `ResponseUniformWaves`, `ResponseWaveBasis`, `ResponseWeakSeed` | the site resolvent and decay between the edges | Proposition A.2 |
| `ResponseWeakHeight`, `VacancyMode`, `WeakGapPlaneInterior`, `InteriorResponse` | the plane site resolvent and the vacancy | Corollary A.3 |
| `StrictHeight`, `HeightLeftDerivative` | strict growth of the gap height | Corollary A.4 |
| `FiniteSquare`, `FiniteSquareOperator`, `FiniteSquareMoments`, `FiniteSquareLimit`, `FiniteMinMax`, `FiniteSpectralTrace` | the large-square limit | A.3 |
| `EdgeLipschitz`, `SmoothCutoff` | Lipschitz continuity of the gap edges | A.3 |
| `RationalBandBound`, `RationalPotentialUpper`, `RationalPotentialUpperReal`, `RationalPotentialLower`, `RationalPotentialLowerReal`, `RationalPrintedRealLog`, `RationalJensen`, `RationalCircleMeans`, `RationalAxialBounds`, `RationalEastBounds`, `RationalEastCircuit`, `RationalWindingCorners`, `RationalWindingExpansion`, `RationalWindingPeriods`, `RationalMagneticBlock`, `RationalBlockFourier`, `RationalBlockSymmetries`, `RationalBlockWraps`, `RationalCellFourier`, `RationalCellHops`, `RationalCellWrap`, `RationalBlochEigenvalues`, `RationalBlochIntertwining`, `RationalBlochLog`, `RationalBlochMatrix`, `RationalBlochMeasure`, `RationalBlochMoments`, `RationalBlochSpectrum`, `RationalPlaneSpectrum`, `RationalPhysicalTransfer`, `RationalFluxApproximation`, `PeriodicBondHolonomy`, `PeriodicJacobiJensen`, `PeriodicJacobiTwist`, `PeriodicPhysicalBloch`, `PeriodicTwistDeterminant` | the potential on the spectrum at rational flux: magnetic blocks, Bloch fibres, winding expansion, Jensen bounds | Proposition A.5 (and the rational example after Theorem 4.1) |
