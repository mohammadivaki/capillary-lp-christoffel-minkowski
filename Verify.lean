import CapillaryLp

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `CapillaryLp`, including
private declarations. The dependency checks below are separate from the axiom audit.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "CapillaryLp.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `CapillaryLp
  for path in (← System.FilePath.walkDir "CapillaryLp") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`CapillaryLp).isPrefixOf m

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => isProjectModule env.header.moduleNames[i.toNat]!

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

/- Follow project dependencies through types and proof terms. Stop at library imports. -/
private partial def dependencies (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  if !inProject env n then return seen.insert n
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  for d in ci.getUsedConstantsAsSet do
    result := dependencies env d result
  return result

/- Trace bodies separately. A theorem mentioned only in the type of another
declaration does not count as a proof of an intermediate step. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

private def proofPaths : List (Name × List Name) := [
  (`CapillaryLp.theorem_1_1_by_lln17, [
    `CapillaryLp.DiskSpace.exists_surface_by_lln,
    `CapillaryLp.section_6_initial_power,
    `CapillaryLp.psi_power_bounds,
    `CapillaryLp.Wide.OnCap.unique_af,
    `CapillaryLp.Wide.prescribed_unique_af,
    `CapillaryLp.Solves.unique_one,
    `CapillaryLp.Wide.AdmissibleOnCap.extend,
    `CapillaryLp.Wide.onCap_iff,
    `CapillaryLp.DiskSpace.section_6_lln,
    `CapillaryLp.DiskSpace.LLN.continuation_from_one,
    `CapillaryLp.DiskSpace.LLN.degree_of_initial,
    `CapillaryLp.LLN.compute,
    `CapillaryLp.LLN.Homotopy.initial_index,
    `CapillaryLp.LLN.linear_sign,
    `CapillaryLp.LLN.Homotopy.no_boundary_zero,
    `CapillaryLp.LLN.Homotopy.invariant,
    `CapillaryLp.LLN.Homotopy.exists_zero]),
  (`CapillaryLp.DiskSpace.exists_surface_by_lln, [
    `CapillaryLp.DiskSpace.section_6_lln,
    `CapillaryLp.LLN.Computation.solution,
    `CapillaryLp.WeakSupport.smooth_rep,
    `CapillaryLp.Solves.surface_solution]),
  (`CapillaryLp.DiskSpace.LLN.degree_of_initial, [
    `CapillaryLp.Solves.unique_one,
    `CapillaryLp.DiskSpace.FamilySystem.initial_iso,
    `CapillaryLp.LLN.compute]),
  (`CapillaryLp.DiskSpace.LLN.continuation_from_one, [
    `CapillaryLp.DiskSpace.LLN.common_shift,
    `CapillaryLp.DiskSpace.LLN.uniform_iso,
    `CapillaryLp.DiskSpace.LLN.coefficients_closed,
    `CapillaryLp.DiskSpace.LLN.auxiliary_iso,
    `CapillaryLp.DiskSpace.LLN.S_solve,
    `CapillaryLp.DiskSpace.LLN.T_solve,
    `CapillaryLp.DiskSpace.LLN.coefficient_exists,
    `CapillaryLp.DiskSpace.LLN.A_elliptic,
    `CapillaryLp.DiskSpace.LLN.A_derivative,
    `CapillaryLp.DiskSpace.LLN.stereoTrace_robin,
    `CapillaryLp.DiskSpace.LLN.J_reflect,
    `CapillaryLp.DiskSpace.LLN.P_reflect,
    `CapillaryLp.DiskSpace.LLN.K_compact,
    `CapillaryLp.DiskSpace.Operators.margin_exists,
    `CapillaryLp.DiskSpace.Operators.Margin.interior,
    `CapillaryLp.section_6_estimates,
    `CapillaryLp.DiskSpace.FamilySystem.initial_iso,
    `CapillaryLp.DiskSpace.FamilySystem.has_deriv,
    `CapillaryLp.LLN.derivative_formula]),
  (`CapillaryLp.LLN.Homotopy.initial_index, [
    `CapillaryLp.LLN.derivative_formula,
    `CapillaryLp.LLN.normalized_iso,
    `Dynamics.leraySchauderIndex_eq_linear_of_hasFDerivAt,
    `Dynamics.leraySchauderIndex_excision,
    `CapillaryLp.LLN.linear_sign]),
  (`CapillaryLp.LLN.Homotopy.exists_zero, [
    `CapillaryLp.LLN.Homotopy.invariant,
    `CapillaryLp.LLN.Homotopy.admissible,
    `CapillaryLp.LLN.K_continuousOn,
    `CapillaryLp.LLN.fixed_iff,
    `Dynamics.leraySchauderIndex_homotopy,
    `Dynamics.exists_fixedPoint_of_leraySchauderIndex_ne_zero]),
  (`CapillaryLp.DiskSpace.LLN.uniform_iso, [
    `CapillaryLp.DiskSpace.LLN.eventual_injective,
    `CapillaryLp.DiskSpace.LLN.Oblique.estimate_three,
    `CapillaryLp.DiskSpace.LLN.Oblique.estimate_four,
    `CapillaryLp.DiskSpace.LLN.second_reference,
    `CapillaryLp.DiskSpace.LLN.fourth_of_injective,
    `CapillaryLp.DiskSpace.LLN.comparison_compact,
    `CapillaryLp.LLN.compact_perturbation]),
  (`CapillaryLp.DiskSpace.LLN.K_compact, [
    `CapillaryLp.DiskSpace.LLN.S₁_remainder_regular,
    `CapillaryLp.DiskSpace.LLN.S₂_remainder_regular,
    `CapillaryLp.DiskSpace.LLN.uniform_boundary_cancellation,
    `CapillaryLp.DiskSpace.LLN.power_compact_closure]),
  (`CapillaryLp.theorem_1_1_by_degree, [
    `CapillaryLp.DiskSpace.surface_by_degree,
    `CapillaryLp.DiskSpace.section_6_degree,
    `CapillaryLp.DiskSpace.Frozen.continuation,
    `CapillaryLp.DiskSpace.Frozen.degree_of_initial,
    `CapillaryLp.Index.Reference.Frozen.degree,
    `CapillaryLp.Index.Reduction.initial_index,
    `CapillaryLp.Index.Reduction.invariant,
    `CapillaryLp.Index.Reduction.exists_zero]),
  (`CapillaryLp.DiskSpace.Frozen.continuation, [
    `CapillaryLp.DiskSpace.Frozen.step_compact,
    `CapillaryLp.DiskSpace.Frozen.boundary_identity,
    `CapillaryLp.DiskSpace.Frozen.interior_identity,
    `CapillaryLp.DiskSpace.Frozen.System.invertible,
    `CapillaryLp.DiskSpace.Frozen.Restriction.inverse_compact,
    `CapillaryLp.DiskSpace.Frozen.power_compact,
    `CapillaryLp.Index.Reference.extend_step,
    `CapillaryLp.WeakSupport.smooth_rep,
    `CapillaryLp.DiskSpace.Level.solution]),
  (`CapillaryLp.theorem_1_1_by_continuity, [
    `CapillaryLp.Wide.AdmissibleOnCap.extend,
    `CapillaryLp.Wide.onCap_iff,
    `CapillaryLp.Wide.cap_equation_iff,
    `CapillaryLp.admissible_surface,
    `CapillaryLp.existence,
    `CapillaryLp.Cap.capillary,
    `CapillaryLp.SurfaceSolution.unique_even,
    `CapillaryLp.CapillarySurface.recover,
    `CapillaryLp.Solves.unique_one,
    `CapillaryLp.Solves.unique]),
  (`CapillaryLp.theorem_1_1_on_cap, [
    `CapillaryLp.theorem_1_1_by_lln17]),
  (`CapillaryLp.theorem_1_1_surface, [
    `CapillaryLp.DiskSpace.surface_by_lln,
    `CapillaryLp.SurfaceSolution.unique_af]),
  (`CapillaryLp.theorem_1_1_graph, [
    `CapillaryLp.theorem_1_1,
    `CapillaryLp.graph_iff_realizes]),
  (`CapillaryLp.theorem_1_1, [
    `CapillaryLp.DiskSpace.surface_by_lln,
    `CapillaryLp.graph_iff_realizes,
    `CapillaryLp.SurfaceSolution.graph,
    `CapillaryLp.SurfaceSolution.unique_af]),
  (`CapillaryLp.section_6_estimates, [
    `CapillaryLp.Wide.theorem_3_11_reflection,
    `CapillaryLp.DataPath.radius_bound,
    `CapillaryLp.DataPath.lemma_4_1,
    `CapillaryLp.WeakSupport.solves,
    `CapillaryLp.theorem_5_1,
    `CapillaryLp.RankEquation.cap,
    `CapillaryLp.EK.uniform_estimate,
    `CapillaryLp.WeakSupport.smooth_rep]),
  (`CapillaryLp.Wide.theorem_3_11_reflection, [
    `CapillaryLp.Wide.lemma_3_1_integral,
    `CapillaryLp.Double.positive_height,
    `CapillaryLp.Double.selection_with_exponents,
    `CapillaryLp.Double.limit_contradiction,
    `CapillaryLp.lemma_3_1_integral,
    `CapillaryLp.Solves.moment_comparison,
    `CapillaryLp.pairing_model,
    `CapillaryLp.Solves.moment_holder,
    `CapillaryLp.lemma_3_3,
    `CapillaryLp.ratio_maximum,
    `CapillaryLp.proposition_3_2,
    `CapillaryLp.Steiner.no_horizontal_limit]),
  (`CapillaryLp.Steiner.no_horizontal_limit, [
    `CapillaryLp.Steiner.lemma_3_7,
    `CapillaryLp.Steiner.area_vanish_by_tubes,
    `CapillaryLp.Steiner.area_pos_of_interior,
    `CapillaryLp.Steiner.interior_in_span,
    `CapillaryLp.Steiner.corollary_3_9_polytope,
    `CapillaryLp.Steiner.angleRatio_limit,
    `CapillaryLp.Steiner.CapBounds.weights,
    `CapillaryLp.Steiner.CapBounds.exclude_zero,
    `CapillaryLp.Steiner.CapBounds.limit,
    `CapillaryLp.Steiner.area_limsup_closed,
    `CapillaryLp.Steiner.area_liminf_open,
    `CapillaryLp.Steiner.lemma_3_8,
    `CapillaryLp.Steiner.top_support_by_polytopes,
    `CapillaryLp.Steiner.lemma_3_10,
    `CapillaryLp.Steiner.belt_compare,
    `CapillaryLp.Steiner.belt_limits]),
  (`CapillaryLp.DataPath.radius_bound, [
    `CapillaryLp.DataPath.first,
    `CapillaryLp.DataPath.radius_one,
    `CapillaryLp.DataPath.interior_bound,
    `CapillaryLp.DataPath.boundary_bound,
    `CapillaryLp.TraceEstimate.interior,
    `CapillaryLp.TraceEstimate.boundary,
    `CapillaryLp.trace_controls_hessian]),
  (`CapillaryLp.TraceEstimate.interior, [
    `CapillaryLp.TraceEstimate.upper,
    `CapillaryLp.TraceEstimate.trace_inequality,
    `CapillaryLp.TraceEstimate.commute,
    `CapillaryLp.TraceEstimate.spherical_commute,
    `CapillaryLp.TraceEstimate.tau_laplace,
    `CapillaryLp.TraceEstimate.laplace_expansion,
    `CapillaryLp.TraceEstimate.laplace_support,
    `CapillaryLp.TraceEstimate.lower,
    `CapillaryLp.TraceEstimate.laplace_inequality,
    `CapillaryLp.TraceEstimate.root_compare,
    `CapillaryLp.TraceEstimate.second_W,
    `CapillaryLp.TraceEstimate.centered_power,
    `CapillaryLp.TraceEstimate.power_product,
    `CapillaryLp.TraceEstimate.root_trace]),
  (`CapillaryLp.TraceEstimate.boundary, [
    `CapillaryLp.TraceEstimate.nabla_mu,
    `CapillaryLp.TraceEstimate.tau_cross,
    `CapillaryLp.TraceEstimate.covTau_codazzi,
    `CapillaryLp.TraceEstimate.conormal_identity,
    `CapillaryLp.TraceEstimate.tangent_slots,
    `CapillaryLp.RankEquation.robin_frame,
    `CapillaryLp.RankEquation.RimFrame.robin_principal,
    `CapillaryLp.RankEquation.RimFrame.diagonal_sum,
    `CapillaryLp.RankEquation.RimFrame.slot_sum,
    `CapillaryLp.TraceEstimate.trace_diagonal,
    `CapillaryLp.TraceEstimate.conormal_projector,
    `CapillaryLp.TraceEstimate.rootDirection_eq,
    `CapillaryLp.TraceEstimate.derivative_of_root,
    `CapillaryLp.TraceEstimate.derivative_inequality,
    `CapillaryLp.TraceEstimate.trace_conormal_derivative,
    `CapillaryLp.TraceEstimate.root_trace,
    `CapillaryLp.TraceEstimate.conormal_minor,
    `CapillaryLp.TraceEstimate.minor_power,
    `CapillaryLp.TraceEstimate.minor_maclaurin]),
  (`CapillaryLp.DataPath.boundary_bound, [
    `CapillaryLp.TraceEstimate.boundary,
    `CapillaryLp.TraceEstimate.conormal_lower,
    `CapillaryLp.TraceEstimate.conormal_radius_lower,
    `CapillaryLp.TraceEstimate.conormal_substitution,
    `CapillaryLp.TraceEstimate.prescribed_bounds,
    `CapillaryLp.DataPath.conormal_data,
    `CapillaryLp.TraceEstimate.prescribed_conormal]),
  (`CapillaryLp.RankEquation.cap, [
    `CapillaryLp.RankEquation.viscosity_inequality,
    `CapillaryLp.RankEquation.root_eigen,
    `CapillaryLp.RankEquation.linear_eq,
    `CapillaryLp.RankEquation.sphericalHessian_eq,
    `CapillaryLp.RankEquation.gradient_norm,
    `CapillaryLp.RankEquation.spherical_viscosity,
    `CapillaryLp.RankEquation.spherical_barrier_exists,
    `CapillaryLp.RankEquation.SphericalBarrier.no_test,
    `CapillaryLp.RankEquation.conormal_tensor,
    `CapillaryLp.RankEquation.conormal_tangent,
    `CapillaryLp.RankEquation.normalCoefficient_pos,
    `CapillaryLp.RankEquation.euler,
    `CapillaryLp.RankEquation.differentiated_boundary,
    `CapillaryLp.RankEquation.adapted_frame,
    `CapillaryLp.RankEquation.RimFrame.contraction,
    `CapillaryLp.RankEquation.RimFrame.mixed_zero,
    `CapillaryLp.RankEquation.RimFrame.tau_diagonal,
    `CapillaryLp.RankEquation.RimFrame.null_direction,
    `CapillaryLp.RankEquation.differentiated_sum,
    `CapillaryLp.RankEquation.conormal_sum,
    `CapillaryLp.RankEquation.euler_sum,
    `CapillaryLp.RankEquation.conormal_quotient,
    `CapillaryLp.RankEquation.tangent_derivative_nonneg,
    `CapillaryLp.RankEquation.conormal_identity,
    `CapillaryLp.RankEquation.log_rhs_iff,
    `CapillaryLp.RankEquation.log_prescription_iff,
    `CapillaryLp.RankEquation.sphericalRhs_rim,
    `CapillaryLp.RankEquation.parallel_conormal,
    `CapillaryLp.semidefinite_schur,
    `CapillaryLp.RankEquation.strong_minimum,
    `CapillaryLp.positive_point,
    `CapillaryLp.RankEquation.radial_derivative_nonneg,
    `CapillaryLp.RankEquation.parallel_null,
    `CapillaryLp.RankEquation.hopf_contradiction,
    `CapillaryLp.RankEquation.hopf_geodesic,
    `CapillaryLp.RankEquation.parallel_derivative,
    `CapillaryLp.Meridian.geodesic,
    `CapillaryLp.Meridian.tangent_parallel]),
  (`CapillaryLp.DiskSpace.FamilySystem.initial_iso, [
    `CapillaryLp.DiskSpace.lemma_6_1,
    `CapillaryLp.DiskSpace.LinearizedIso.on_models,
    `CapillaryLp.DiskSpace.Background.full_inverse,
    `CapillaryLp.DiskSpace.Background.full_second,
    `CapillaryLp.DiskSpace.Background.full_fourth,
    `CapillaryLp.DiskSpace.linear_four,
    `CapillaryLp.DiskSpace.RobinPair.full_isomorphism,
    `CapillaryLp.DiskSpace.RobinPair.full_fredholm,
    `CapillaryLp.DiskSpace.RobinPair.compact_shift,
    `CapillaryLp.DiskSpace.RobinPair.shifted_inverse,
    `CapillaryLp.DiskSpace.RobinPair.shifted_solution,
    `CapillaryLp.DiskSpace.Background.shifted_reflection,
    `CapillaryLp.DiskSpace.Background.shifted_unique,
    `CapillaryLp.DiskSpace.Background.shifted_even,
    `CapillaryLp.DiskSpace.RobinPair.stereo_boundary,
    `CapillaryLp.DiskSpace.LLN.inwardRobin_surjective,
    `CapillaryLp.DiskSpace.LLN.inward_oblique,
    `CapillaryLp.DiskSpace.LLN.stereoPull_mu,
    `CapillaryLp.LLN.fredholm_zero,
    `CapillaryLp.LLN.FredholmZero.isInvertible,
    `CapillaryLp.linear_kernel,
    `CapillaryLp.DiskSpace.InitialSphere.variation,
    `CapillaryLp.DiskSpace.InitialSphere.contract,
    `CapillaryLp.DiskSpace.InitialSphere.stereo,
    `CapillaryLp.DiskSpace.LLN.hessian_lift_chart,
    `CapillaryLp.DiskSpace.LLN.stereoTrace_robin]),
  (`CapillaryLp.existence, [
    `CapillaryLp.interpolate_continuation,
    `CapillaryLp.DiskSpace.Continuation.all,
    `CapillaryLp.DiskSpace.Continuation.local_exists,
    `CapillaryLp.DiskSpace.RegularInput.branch,
    `CapillaryLp.DiskSpace.Continuation.closed,
    `CapillaryLp.DiskSpace.bounded_subsequence,
    `CapillaryLp.DiskSpace.level_limit,
    `CapillaryLp.DataPath.radius_bound,
    `CapillaryLp.DataPath.holder,
    `CapillaryLp.EK.uniform_estimate,
    `CapillaryLp.DiskSpace.Level.solution,
    `CapillaryLp.DiskSpace.Level.smooth,
    `CapillaryLp.rank_equation,
    `CapillaryLp.RankEquation.cap]),
  (`CapillaryLp.Wide.gauss_diffeomorphism, [
    `CapillaryLp.Wide.normal_bijective,
    `CapillaryLp.Wide.inverse_smooth]),
  (`CapillaryLp.Wide.theorem_2_4, [
    `CapillaryLp.Wide.chart_offset_inj_principal,
    `CapillaryLp.Wide.chart_offset_deriv,
    `CapillaryLp.Wide.offset_inner,
    `CapillaryLp.Wide.offset_injective_of_angle,
    `CapillaryLp.Wide.normal_inj,
    `CapillaryLp.Wide.offset_shifted_support,
    `CapillaryLp.Wide.cut_above,
    `CapillaryLp.Wide.mem_of_cap_support,
    `CapillaryLp.Wide.shifted_decomposition,
    `CapillaryLp.Wide.shifted_contact_above,
    `CapillaryLp.Wide.offset_closure,
    `CapillaryLp.Wide.offset_support_add,
    `CapillaryLp.Wide.enlarged_support_add,
    `CapillaryLp.Wide.eq_of_cap_support,
    `CapillaryLp.Wide.cutBody_eq_enlarged]),
  (`CapillaryLp.theorem_2_4_surface, [
    `CapillaryLp.Wide.theorem_2_4,
    `CapillaryLp.Wide.cutBall_acute]),
  (`CapillaryLp.theorem_2_9, [
    `CapillaryLp.CapillaryGraph.dist_bound,
    `CapillaryLp.CapillaryGraph.cone_subset,
    `CapillaryLp.GraphSegment.integral,
    `CapillaryLp.GraphSegment.abs_sub,
    `CapillaryLp.GraphSegment.dist_bound,
    `CapillaryLp.GraphSegment.disk_subset,
    `CapillaryLp.GraphSegment.radial]),
  (`CapillaryLp.theorem_2_9_surface, [
    `CapillaryLp.GraphSlope.dist_bound,
    `CapillaryLp.GraphSlope.cone_subset,
    `CapillaryLp.GraphSegment.integral,
    `CapillaryLp.GraphSegment.abs_sub,
    `CapillaryLp.GraphSegment.dist_bound,
    `CapillaryLp.GraphSegment.disk_subset,
    `CapillaryLp.GraphSegment.radial]),
  (`CapillaryLp.Wide.lemma_2_6, [
    `CapillaryLp.Wide.surface_layer,
    `CapillaryLp.Wide.integrate_layer]),
  (`CapillaryLp.Wide.alexandrov_fenchel_eq_iff, [
    `CapillaryLp.Wide.capillaryVolume_eq,
    `CapillaryLp.af_homothety_iff]),
  (`CapillaryLp.Steiner.lemma_3_8, [
    `CapillaryLp.Steiner.poly_area,
    `CapillaryLp.Steiner.poly_support,
    `CapillaryLp.Steiner.cone_image]),
  (`CapillaryLp.Steiner.corollary_3_9, [
    `CapillaryLp.Steiner.top_support]),
  (`CapillaryLp.Steiner.lemma_3_10, [
    `CapillaryLp.Steiner.positive_span,
    `CapillaryLp.Steiner.component_support_bounds,
    `CapillaryLp.Steiner.support_near_by_symmetry]),
  (`CapillaryLp.Wide.lemma_4_1, [
    `CapillaryLp.lemma_4_1_surface]),
  (`CapillaryLp.Wide.proposition_4_2, [
    `CapillaryLp.proposition_4_2_surface,
    `CapillaryLp.SmoothPath.estimates]),
  (`CapillaryLp.Wide.theorem_5_1, [
    `CapillaryLp.theorem_5_1,
    `CapillaryLp.rank_equation,
    `CapillaryLp.RankEquation.cap_of_log,
    `CapillaryLp.RankEquation.leastRadius_eigen,
    `CapillaryLp.RankEquation.conormal_sum,
    `CapillaryLp.RankEquation.conormal_log_phi,
    `CapillaryLp.RankEquation.log_phi_iff]),
  (`CapillaryLp.DiskSpace.lemma_6_1_start, [
    `CapillaryLp.section_6_initial_power,
    `CapillaryLp.DiskSpace.lemma_6_1_frechet,
    `CapillaryLp.DiskSpace.Background.frechet_full,
    `CapillaryLp.DiskSpace.Background.full_inverse,
    `CapillaryLp.DiskSpace.Background.full_second,
    `CapillaryLp.DiskSpace.Background.full_fourth,
    `CapillaryLp.DiskSpace.linear_four,
    `CapillaryLp.DiskSpace.RobinPair.full_isomorphism,
    `CapillaryLp.DiskSpace.RobinPair.full_fredholm,
    `CapillaryLp.DiskSpace.RobinPair.compact_shift,
    `CapillaryLp.DiskSpace.RobinPair.shifted_inverse,
    `CapillaryLp.DiskSpace.RobinPair.shifted_solution,
    `CapillaryLp.DiskSpace.Background.shifted_reflection,
    `CapillaryLp.DiskSpace.Background.shifted_unique,
    `CapillaryLp.DiskSpace.Background.shifted_even,
    `CapillaryLp.DiskSpace.RobinPair.stereo_boundary,
    `CapillaryLp.DiskSpace.LLN.inwardRobin_surjective,
    `CapillaryLp.DiskSpace.LLN.inward_oblique,
    `CapillaryLp.DiskSpace.LLN.stereoPull_mu,
    `CapillaryLp.LLN.fredholm_zero,
    `CapillaryLp.LLN.FredholmZero.isInvertible,
    `CapillaryLp.linear_kernel]),
  (`CapillaryLp.Wide.theorem_3_4, [
    `CapillaryLp.Wide.theorem_3_4_barrier,
    `CapillaryLp.Wide.lemma_3_1_integral,
    `CapillaryLp.Rotation.height_le_radius,
    `CapillaryLp.theorem_2_9]),
  (`CapillaryLp.DiskSpace.section_6_fourth, [
    `CapillaryLp.DiskSpace.section_6_system,
    `CapillaryLp.DiskSpace.Operators.domain_open,
    `CapillaryLp.DiskSpace.Operators.margin_exists,
    `CapillaryLp.DiskSpace.FamilySystem.has_deriv,
    `CapillaryLp.DiskSpace.FamilySystem.bijective,
    `CapillaryLp.DiskSpace.SimpleFamily.branch]),
  (`CapillaryLp.Wide.prescribed_unique_af, [
    `CapillaryLp.Wide.power_equal,
    `CapillaryLp.Wide.key_inequalities,
    `CapillaryLp.Wide.cross_capillaryVolume,
    `CapillaryLp.Wide.cross_pairing_capillary,
    `CapillaryLp.Wide.power_scale,
    `CapillaryLp.Wide.power_comparison,
    `CapillaryLp.Wide.pairing_lower_bound,
    `CapillaryLp.Wide.cross_holder,
    `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg,
    `CapillaryLp.pairing_af_even,
    `CapillaryLp.Wide.solution_scale_one,
    `CapillaryLp.Wide.support_determines]),
  (`CapillaryLp.Index.Reference.Frozen.degree, [
    `CapillaryLp.Index.Reference.Frozen.reduce,
    `CapillaryLp.Index.Reduction.index_one])]

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  for (n, expected) in proofPaths do
    let some ci := env.find? n | throwError "Missing result {n}"
    unless ci.isTheorem && inProject env n do throwError "{n} is not a project theorem"
    let parallel := [`CapillaryLp.Wide.theorem_2_4, `CapillaryLp.theorem_2_4_surface].contains n
    let graph := [`CapillaryLp.theorem_2_9, `CapillaryLp.theorem_2_9_surface].contains n
    let path := if parallel || graph then proofTerms env n else dependencies env n
    if parallel then
      for d in [`CapillaryLp.Wide.offset_projection, `CapillaryLp.Wide.shifted_gap,
          `CapillaryLp.Wide.upper_part] do
        if path.contains d then throwError "Unexpected dependency of {n} on {d}"
    for d in expected do
      if (env.find? d).isNone then
        logError m!"Unknown declaration {d}"
      else unless path.contains d do
        logError m!"No dependency from {n} to {d}"
    if [`CapillaryLp.theorem_1_1, `CapillaryLp.theorem_1_1_graph,
        `CapillaryLp.theorem_1_1_surface, `CapillaryLp.theorem_1_1_on_cap,
        `CapillaryLp.theorem_1_1_by_lln17].contains n then
      for d in [`CapillaryLp.DiskSpace.exists_surface_by_lln,
          `CapillaryLp.DiskSpace.LLN.continuation_from_one, `CapillaryLp.Wide.prescribed_unique_af,
          `CapillaryLp.section_6_estimates, `CapillaryLp.DiskSpace.FamilySystem.initial_iso,
          `CapillaryLp.Steiner.CapBounds.limit,
          `CapillaryLp.TraceEstimate.tau_laplace,
          `CapillaryLp.TraceEstimate.conormal_identity,
          `CapillaryLp.TraceEstimate.conormal_lower,
          `CapillaryLp.RankEquation.spherical_viscosity,
          `CapillaryLp.RankEquation.conormal_identity,
          `CapillaryLp.RankEquation.parallel_conormal,
          `CapillaryLp.DataPath.lemma_4_1,
          `CapillaryLp.TraceEstimate.conormal_substitution,
          `CapillaryLp.theorem_5_1,
          `CapillaryLp.RankEquation.conormal_sum,
          `CapillaryLp.RankEquation.conormal_log_phi,
          `CapillaryLp.DiskSpace.lemma_6_1,
          `CapillaryLp.DiskSpace.RobinPair.full_fredholm,
          `CapillaryLp.DiskSpace.LLN.inward_oblique,
          `CapillaryLp.DiskSpace.InitialSphere.stereo,
          `CapillaryLp.Wide.cross_capillaryVolume] do
        unless path.contains d do logError m!"No dependency from {n} to {d}"
      for d in [`CapillaryLp.growth_maximum, `CapillaryLp.uniform_height, `CapillaryLp.pole_lower,
          `CapillaryLp.exists_maxRadius, `CapillaryLp.MaxRadius.interior, `CapillaryLp.MaxRadius.boundary,
          `CapillaryLp.Wide.prescribed_unique, `CapillaryLp.Wide.power_equality,
          `CapillaryLp.Wide.power_upper, `CapillaryLp.Wide.young_holder,
          `CapillaryLp.unique_area, `CapillaryLp.Solves.unique, `CapillaryLp.pairing_young,
          `CapillaryLp.DiskSpace.FamilySystem.bijective, `CapillaryLp.theorem_1_1_by_continuity,
          `CapillaryLp.theorem_1_1_by_degree] do
        if (env.find? d).isNone then throwError "Unknown declaration {d}"
        if path.contains d then logError m!"Unexpected dependency from {n} to {d}"
      -- The continuity proof may enter only through the construction of the initial solution.
      let rest := dependencies env n (({} : NameSet).insert `CapillaryLp.DiskSpace.section_6_lln)
      if rest.contains `CapillaryLp.existence then
        logError m!"{n} uses existence outside the initial step of Section 6"
  let lln := dependencies env `CapillaryLp.DiskSpace.LLN.continuation_from_one
  for n in [`CapillaryLp.existence, `CapillaryLp.admissible_surface,
      `CapillaryLp.DiskSpace.section_6_system, `CapillaryLp.DiskSpace.Operators.Margin.unique,
      `CapillaryLp.DiskSpace.Frozen.continuation, `CapillaryLp.Index.Reference.extend_step,
      `CapillaryLp.DiskSpace.LLN.ShiftTheorem, `CapillaryLp.DiskSpace.LLN.commonShift_of_classical] do
    if (env.find? n).isNone then throwError "Unknown declaration {n}"
    if lln.contains n then throwError "LLN17 continuation depends on {n}"
  let continuation := dependencies env `CapillaryLp.DiskSpace.Frozen.continuation
  for n in [`CapillaryLp.existence, `CapillaryLp.admissible_surface,
      `CapillaryLp.DiskSpace.section_6_system, `CapillaryLp.DiskSpace.Operators.Margin.unique] do
    if continuation.contains n then throwError "Degree continuation depends on {n}"
  for d in [`CapillaryLp.GraphSegment.dist_bound, `CapillaryLp.GraphSegment.radial] do
    unless (proofTerms env d).contains `CapillaryLp.GraphSegment.integral do
      throwError "Missing segment integral in {d}"
  logInfo m!"Traced {proofPaths.length} proofs."
  logInfo "Theorem 2.4 uses principal directions, supporting normals and equality of support functions."
  logInfo "Both formulations of Theorem 2.9 use the integral estimates from the boundary and the origin."
  logInfo "All four formulations use the reflection, trace, strict convexity, LLN17 and Alexandrov–Fenchel arguments."
  logInfo "Both degree arguments start from existence at q = 1."
  logInfo "The LLN17 continuation uses the proved uniform isomorphism and is independent of the affine degree argument."

/- Check the proof of Theorem 1.1 and the three applications in Section 6.
Removing the named result must interrupt the path to its calculation. -/
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let main := proofTerms env `CapillaryLp.theorem_1_1
  let applications : List (Name × Name × List Name) := [
    (`CapillaryLp.section_6_estimates, `CapillaryLp.DataPath.lemma_4_1, [
      `CapillaryLp.DataPath.radius_one,
      `CapillaryLp.TraceEstimate.trace_inequality,
      `CapillaryLp.TraceEstimate.trace_diagonal,
      `CapillaryLp.TraceEstimate.trace_conormal_derivative,
      `CapillaryLp.TraceEstimate.conormal_radius_lower,
      `CapillaryLp.TraceEstimate.conormal_substitution]),
    (`CapillaryLp.WeakSupport.solves, `CapillaryLp.theorem_5_1, [
      `CapillaryLp.RankEquation.leastRadius_eigen,
      `CapillaryLp.RankEquation.adapted_frame,
      `CapillaryLp.RankEquation.differentiated_sum,
      `CapillaryLp.RankEquation.conormal_sum,
      `CapillaryLp.RankEquation.euler_sum,
      `CapillaryLp.RankEquation.conormal_quotient,
      `CapillaryLp.RankEquation.conormal_log_phi,
      `CapillaryLp.RankEquation.hopf_geodesic]),
    (`CapillaryLp.DiskSpace.FamilySystem.initial_iso, `CapillaryLp.DiskSpace.lemma_6_1, [
      `CapillaryLp.DiskSpace.Background.shifted_reflection,
      `CapillaryLp.DiskSpace.Background.shifted_unique,
      `CapillaryLp.DiskSpace.Background.shifted_even,
      `CapillaryLp.DiskSpace.LLN.inward_oblique,
      `CapillaryLp.DiskSpace.RobinPair.full_fredholm,
      `CapillaryLp.LLN.fredholm_zero,
      `CapillaryLp.LLN.FredholmZero.isInvertible,
      `CapillaryLp.DiskSpace.Background.full_fourth])]
  for (root, pivot, targets) in applications do
    let path := proofTerms env root
    unless main.contains root && path.contains pivot do
      throwError "Missing proof dependency through {root} and {pivot}"
    let rest := proofTerms env root (({} : NameSet).insert pivot)
    for d in targets do
      unless main.contains d && path.contains d do
        throwError "Missing proof of {d} in the application of {pivot}"
      if rest.contains d then
        throwError "A proof path from {root} to {d} bypasses {pivot}"
    logInfo m!"Checked {root} through {pivot} in the proof of Theorem 1.1."
  let initial := proofTerms env `CapillaryLp.DiskSpace.FamilySystem.initial_iso
  for d in [`CapillaryLp.DiskSpace.Background.stereo_second,
      `CapillaryLp.DiskSpace.Background.initial_fredholm,
      `CapillaryLp.DiskSpace.Background.upgrade_second,
      `CapillaryLp.DiskSpace.HomogeneousIso.full] do
    if initial.contains d then throwError "Unexpected homogeneous reduction through {d}"
  let rank := proofTerms env `CapillaryLp.theorem_5_1
  if rank.contains `CapillaryLp.RankEquation.conormalMatrix_eq then
    throwError "Unexpected specialization before the tangential sum"

#print axioms CapillaryLp.theorem_1_1
#print axioms CapillaryLp.theorem_1_1_by_lln17
#print axioms CapillaryLp.DiskSpace.section_6_lln
#print axioms CapillaryLp.DiskSpace.LLN.continuation_from_one
#print axioms CapillaryLp.DiskSpace.LLN.uniform_iso
#print axioms CapillaryLp.DiskSpace.LLN.K_compact
#print axioms CapillaryLp.LLN.Homotopy.initial_index

#print axioms CapillaryLp.theorem_1_1_by_degree
#print axioms CapillaryLp.DiskSpace.Frozen.continuation

#print axioms CapillaryLp.theorem_1_1_on_cap
#print axioms CapillaryLp.Wide.theorem_2_4
#print axioms CapillaryLp.theorem_2_4_surface
#print axioms CapillaryLp.Wide.lemma_2_6
#print axioms CapillaryLp.theorem_2_9
#print axioms CapillaryLp.theorem_2_9_surface
#print axioms CapillaryLp.Wide.lemma_3_1
#print axioms CapillaryLp.Wide.proposition_3_2
#print axioms CapillaryLp.Wide.lemma_3_3
#print axioms CapillaryLp.Wide.theorem_3_4
#print axioms CapillaryLp.Steiner.theorem_3_5
#print axioms CapillaryLp.Steiner.lemma_3_6
#print axioms CapillaryLp.Steiner.lemma_3_7
#print axioms CapillaryLp.Steiner.lemma_3_8
#print axioms CapillaryLp.Steiner.corollary_3_9
#print axioms CapillaryLp.Steiner.lemma_3_10
#print axioms CapillaryLp.Wide.theorem_3_11
#print axioms CapillaryLp.DataPath.lemma_4_1
#print axioms CapillaryLp.Wide.lemma_4_1
#print axioms CapillaryLp.Wide.proposition_4_2
#print axioms CapillaryLp.theorem_5_1
#print axioms CapillaryLp.Wide.theorem_5_1
#print axioms CapillaryLp.DiskSpace.RobinPair.full_fredholm
#print axioms CapillaryLp.DiskSpace.lemma_6_1
#print axioms CapillaryLp.DiskSpace.lemma_6_1_frechet
#print axioms CapillaryLp.DiskSpace.section_6_fourth
#print axioms CapillaryLp.Wide.prescribed_unique_af

/- Check Theorem 1.1 with the hypotheses on Φ and the two equations written out.
   The support is also the maximum over Γ in the corresponding unit direction. -/
section
open Set CapillaryLp CapillaryLp.Wide
open scoped RealInnerProductSpace ContDiff

variable {n k : ℕ} {p θ : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin (n+1))

example (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (h₀ : 0 < θ) (hπ : θ < Real.pi/2) (Φ : V → ℝ)
    (hs : ContDiffOn ℝ ∞ Φ (unitCap n θ))
    (hf : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (he : ∀ q ∈ unitCap n θ, Φ (horizontalReflection q) = Φ q)
    (hc : ∀ q ∈ unitCap n θ, ∀ a,
      0 ≤ capTau θ (fun x => Φ x ^ (-(1/(p+k-1)))) q a a)
    (hb : ∀ q ∈ unitCap n θ ∩ ground n,
      capConormal θ (fun x => Φ x ^ (-(1/(p+k-1)))) q ≤
        Real.cot θ * Φ q ^ (-(1/(p+k-1)))) :
    ∃! Γ : Set V, MapsTo horizontalReflection Γ Γ ∧
      ∃ (K : ConvexBody V) (ν : V → V), CapillarySurface θ Γ K ν ∧
        (∀ q ∈ Γ ∩ ground n, ⟪ν q,vertical n⟫ = Real.cos θ) ∧
        BijOn (translatedNormal θ ν) Γ (unitCap n θ) ∧
        let s := capSupport θ Γ ν
        ContDiffOn ℝ ∞ s (unitCap n θ) ∧
        (∀ q ∈ unitCap n θ, IsGreatest ((fun z => ⟪z,q + Real.cos θ • vertical n⟫) '' Γ) (s q)) ∧
        (∀ q ∈ unitCap n θ, ∃ h : (capTensor θ s q).IsHermitian,
          Matrix.eigenEsymm (raised (capMetric θ q) (capTensor θ s q)) (raised_symm _ h) k =
            s q ^ (p-1) * Φ q) ∧
        (∀ q ∈ unitCap n θ ∩ ground n, capConormal θ s q = Real.cot θ * s q) := by
  have ha := of_acute (θ:=θ) ⟨h₀,hπ⟩
  obtain ⟨Γ,⟨heven,K,ν,hΓ,hEq⟩,hu⟩ :=
    theorem_1_1_by_lln17 (Φ:=Φ) hk hkn hp hpk h₀ hπ ⟨hs,hf,he,hc,hb⟩
  refine ⟨Γ,⟨heven,K,ν,hΓ,hΓ.angle,translated_normal_bijective hΓ ha,
      support_smooth hΓ ha,fun _ hq => (support_max hΓ ha hq).1,hEq.equation,hEq.robin⟩,?_⟩
  rintro Λ ⟨hl,P,N,hΛ,_,_,_,_,hE,hR⟩
  exact hu Λ ⟨hl,P,N,hΛ,hE,hR⟩

end

/- Check that each declaration listed in formalization.yaml is defined in the stated file. -/
run_cmd do
  let env ← getEnv
  let map ← IO.FS.readFile "formalization.yaml"
  let mut count : Nat := 0
  for entry in (map.splitOn "      - name: ").drop 1 do
    let fields := entry.splitOn "\""
    let some name := fields[1]? | throwError "Missing declaration in formalization.yaml"
    let some path := fields[3]? | throwError "Missing source path for {name}"
    let some i := env.getModuleIdxFor? name.toName | throwError "Unknown declaration {name}"
    let mod := env.header.moduleNames[i.toNat]!
    unless path == (mod.toString.replace "." "/") ++ ".lean" do
      throwError "{name} belongs to {mod}, please check {path}"
    count := count + 1
  unless count > 0 do throwError "No entries in formalization.yaml"
  logInfo m!"Verified {count} declaration references in formalization.yaml."
