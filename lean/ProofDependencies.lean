import Lean

/-! Inspect the checked project proof bodies, including private helpers.
Run after building: `lake env lean --run ProofDependencies.lean`.
This checks wiring, not whether an argument matches the text. -/

open Lean

private def ownerModule (env : Environment) (modules : Array Name) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind fun i => modules[i.toNat]?).getD .anonymous

structure BodyGraph where
  parent : Std.HashMap Name Name
  directTypeReferences : Std.HashMap Name (Array Name)
  unavailableBody : Array Name

private def bodyGraph (env : Environment) (root : Name) : BodyGraph := Id.run do
  let modules := env.header.moduleNames
  let mut todo := #[root]
  let mut i := 0
  let mut parent : Std.HashMap Name Name := ({} : Std.HashMap Name Name).insert root root
  let mut directTypes : Std.HashMap Name (Array Name) := {}
  let mut unavailable := #[]
  while i < todo.size do
    let here := todo[i]!
    i := i + 1
    match env.find? here with
    | none => unavailable := unavailable.push here
    | some info =>
      directTypes := directTypes.insert here info.type.getUsedConstants
      match info.value? (allowOpaque := true) with
      | none =>
        if info.isTheorem || info.hasValue (allowOpaque := true) then
          unavailable := unavailable.push here
      | some body =>
        for next in body.getUsedConstants do
          if (`ExtendedHarper).isPrefixOf (ownerModule env modules next) && !parent.contains next then
            parent := parent.insert next here
            todo := todo.push next
  return ⟨parent,directTypes,unavailable⟩

private def pathTo (graph : BodyGraph) (root target : Name) : Option (List Name) := Id.run do
  if !graph.parent.contains target then
    return none
  let mut path := [target]
  let mut node := target
  for _ in [:graph.parent.size] do
    if node == root then
      return some path
    let some p := graph.parent[node]? | return none
    path := p :: path
    node := p
  return none

private def checkRoute (env : Environment) (root : Name) (targets : List String)
    (retired : List String := []) : IO Bool := do
  let graph := bodyGraph env root
  if !graph.unavailableBody.isEmpty then
    IO.eprintln s!"Unloaded project proof bodies: {graph.unavailableBody}"
  let mut ok := graph.unavailableBody.isEmpty
  for query in targets do
    let selected := graph.parent.toList.map Prod.fst |>.filter fun n =>
      n.toString == query || n.toString.endsWith ("." ++ query)
    match selected with
    | [target] =>
      match pathTo graph root target with
      | some path =>
        IO.println (String.intercalate " -> " (path.map Name.toString))
      | none =>
        IO.eprintln s!"Broken predecessor path: {root} to {target}"
        ok := false
    | [] =>
      IO.eprintln s!"No body path: {root} to {query}"
      ok := false
    | _ =>
      IO.eprintln s!"Ambiguous target {query}: {selected}"
      ok := false
  for query in retired do
    if graph.parent.toList.any (fun (n,_) => n.toString.endsWith ("." ++ query)) then
      IO.eprintln s!"Unexpected old body dependency: {root} to {query}"
      ok := false
    else
      IO.println s!"Absent from project proof bodies: {root} -> {query}"
  return ok

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let (mod, checks) :=
    if args == ["--tilings-only"] then
      (`ExtendedHarper.ReflectionTilings,
        [(`ExtendedHarper.Reflection.manuscript_signed_tiling_product,
          ["tilingMatrix_expand_leibniz"])])
    else
      (`ExtendedHarper, [
        (`ExtendedHarper.extendedHarper_theorem_1_1, [
          "gapLaw_opening", "gapLaw_closing", "dfz_corollary_1_3_harper_circle"]),
        (`ExtendedHarper.extendedHarper_gapLaw_and_distinct_gap_counts, [
          "extendedHarper_theorem_1_1", "integratedCount_lt_for_distinct_boundedGaps"]),
        (`ExtendedHarper.extendedHarper_bounded_component_label, [
          "extendedHarper_theorem_1_1", "boundedResolventComponent_has_edges",
          "connectedComponentIn_eq_Ioo"]),
        (`ExtendedHarper.restoringLayerStack_realizes, ["restoringLayerStack_character"]),
        (`ExtendedHarper.gapSitePotential_endpoint_limit, ["siteLogPotential_eq_hard_iInf"]),
        (`ExtendedHarper.gapLaw_of_eastwardJacobiLabels, ["integratedCount_eq_inside_edges"]),
        (`ExtendedHarper.edges_boundedGap, ["integratedCount_eq_inside_edges"]),
        (`ExtendedHarper.edges_shift_bound_of_count_comparison, ["quantileSets_nonempty_bddBelow"]),
        (`ExtendedHarper.leftEdge_le_rightEdge, ["quantileSets_nonempty_bddBelow"]),
        (`ExtendedHarper.zero_operator_quantile_edges, ["originalFloor_zero_siteEnergyMeasure"]),
        (`ExtendedHarper.unitAxialSquare_chambers_height_periodLyapunov, [
          "unitAxialSquare_chambers_height_periodLyapunov_real", "axialChambersHeight_integrable"]),
        (`ExtendedHarper.unitAxialSquare_siteLogPotential_eq_chambers_height_real, [
          "axialChambersHeight_integrable"]),
        (`ExtendedHarper.labelled_exclusion_between_tuned, [
          "rowSkew_partner_comparison", "norm_freeStandingWave_le_one"]),
        (`ExtendedHarper.labelled_midpoint_signed_asymptotic, [
          "rowSkew_partner_comparison", "norm_freeStandingWave_le_one"]),
        (`ExtendedHarper.edges_norm_comparison, ["sum_squareEigenvalue_pow"]),
        (`ExtendedHarper.sum_squareEigenvalue_pow,
          ["sum_eigenvalues_pow_eq_diagonal", "finiteSquareOperator_pow_diagonal"]),
        (`ExtendedHarper.compressedRow_sum_power, ["sum_eigenvalues_pow_eq_diagonal"]),
        (`ExtendedHarper.gapLaw_opening, [
          "tilingMatrix_expand_leibniz", "intervalReciprocalColumns_injective", "pairDiagonal_energy_derivative_bound", "guardedWalk_hasDerivAt_series",
          "pairCrossing_uniform_complex_bound", "restoringGap_open_on_entire_positive_path",
          "restoringGap_height_derivative_printed", "gapSitePotential_endpoint_limit",
          "restoringVacancy_height_proposition", "planeVacancy_unique_unitForce", "siteLogPotential_eq_hard_iInf",
          "hasDerivAt_magnetic_trace_cfc_integrated", "integrated_identity_hasDerivAt",
          "intervalSpectralProjection_mean", "rationalPlane_Thouless_real_via_orbits",
          "periodicOrbit_Thouless_real", "jm_tendsto_at_zero_of_convex_nonzeroShift_limits",
          "physical_jm_continuousAt", "jm_theorem_2_19_fixedStrip", "analytic_nonsingular_continuousAt",
          "analyticStripDetCover_normalize", "analyticDetDoubleCover_measurePreserving",
          "analytic_nonsingular_large_deviation", "analytic_finiteProduct_normalizedLog_proxy_all",
          "positive_finiteGrowth_approximation_of_matrix_proxy", "analyticDet_integrable_log_norm_addCircle",
          "rationalPlane_logPotential_tendsto_real", "rationalPlane_potential_lower_via_real_Haar",
          "rationalPlane_potential_upper_via_real_Haar",
          "rationalPlane_logPotential_real_Haar", "boundaryTorus_det_ae_ne_zero",
          "restoringLogHeightAt_eq_southeastRow",
          "southeastRowLyapunov_Thouless_real", "restoringPlainCircleTransfer_mean_diff"]),
        (`ExtendedHarper.gapLaw_closing, ["signedCurveProduct_both_signs", "restoringLeadingAmplitude_both_signs_closedBounds",
          "restoringCancellation_edges_eq", "leftEdge_le_rightEdge", "restoringMirrorSign_transport",
          "weak_restoring_tuned_width_and_midpoint_sign"]),
        (`ExtendedHarper.eastwardJacobiLabels, ["dfz_corollary_1_3_continuous_circle",
          "dfz_continuousCircle_case_one", "continuousCircleDrift_count_bound_terminal",
          "jacobiFinite_sturm_count_zero_nodes", "dirichletGlobalLift_continuousOn_all",
          "tendsto_continuousCircleEmpirical", "dfz_continuousCircle_case_two",
          "irrationalPhaseCircle_exists_cutBlocks", "longitudinalRotation_add",
          "compressedRow_sum_power", "continuousCircleDFZ_cut_increment_eq_count_of_gap",
          "jacobiCutBlockInvariantLift_increment_eq_count",
          "jacobiFinite_cut_eigenvalue_ne_of_notMem_spectrum",
          "dfz_cut_block_telescope", "jacobiFinite_eigenvalue_count_cut"])])
  let env ← importModules #[{module := mod}] {} (level := .private)
  let env := env.setExporting false
  let mut ok := true
  for (root, targets) in checks do
    let retired :=
      if root == `ExtendedHarper.gapLaw_opening then
        ["tilingMatrix_expand", "rationalPlane_Thouless_real",
          "tendsto_at_center_of_convex_shift_limits",
          "shiftedLyapunov_nonzeroShift_continuousAt_of_pos", "shifted_normalized_large_deviation",
          "rationalPlane_potential_upper"]
      else if root == `ExtendedHarper.eastwardJacobiLabels then
        ["tendsto_rowAveragedEmpirical", "tendsto_rowAveragedEmpiricalAbove",
          "exists_generic_eastwardEnergy", "integratedCount_label_boundedGap"]
      else if root == `ExtendedHarper.gapLaw_closing then
        ["restoringCancellation_closes_interior"]
      else []
    let next ← checkRoute env root targets retired
    ok := ok && next
  return if ok then 0 else 1
