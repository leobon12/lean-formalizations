import ThickPoints
import Mathlib.Util.AssertNoSorry

/-! Release audit of the formalization of *Critical percolation of thick points in every dimension at least three*: Theorems 1.1, 1.2, 10.1,
11.1 and 12.1, Corollaries 9.1 and 9.2, display (1.2) and the two formulas for the threshold, some results on the way, and every declaration
of the included project modules. Every `#print axioms` report must list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- Theorem 1.1, (1.2) and the paragraph after it.
assert_no_sorry ThickPoints.Proofs.alphaC_bounds
#print axioms ThickPoints.Proofs.alphaC_bounds
assert_no_sorry ThickPoints.Proofs.critical_connectivity
#print axioms ThickPoints.Proofs.critical_connectivity
assert_no_sorry ThickPoints.Proofs.four_suprema
#print axioms ThickPoints.Proofs.four_suprema
assert_no_sorry ThickPoints.Proofs.max_uniform_slope
#print axioms ThickPoints.Proofs.max_uniform_slope
assert_no_sorry ThickPoints.Proofs.approximation
#print axioms ThickPoints.Proofs.approximation
assert_no_sorry ThickPoints.Proofs.box_crossings
#print axioms ThickPoints.Proofs.box_crossings
assert_no_sorry ThickPoints.Proofs.supersets
#print axioms ThickPoints.Proofs.supersets

-- The two formulas for the threshold.
assert_no_sorry ThickPoints.Proofs.first_formula
#print axioms ThickPoints.Proofs.first_formula
assert_no_sorry ThickPoints.Proofs.first_formula_kernel
#print axioms ThickPoints.Proofs.first_formula_kernel
assert_no_sorry ThickPoints.Proofs.second_formula
#print axioms ThickPoints.Proofs.second_formula

-- Theorems 1.2 and 12.1, the plane.
assert_no_sorry ThickPoints.Proofs.alphaC_two
#print axioms ThickPoints.Proofs.alphaC_two
assert_no_sorry ThickPoints.Proofs.alphaC_strictMono
#print axioms ThickPoints.Proofs.alphaC_strictMono
assert_no_sorry ThickPoints.Proofs.geometry_of_level_sets
#print axioms ThickPoints.Proofs.geometry_of_level_sets
assert_no_sorry ThickPoints.Proofs.no_embedded_disk
#print axioms ThickPoints.Proofs.no_embedded_disk
assert_no_sorry ThickPoints.Proofs.strict_comparison
#print axioms ThickPoints.Proofs.strict_comparison
assert_no_sorry ThickPoints.Proofs.critical_dimension_one
#print axioms ThickPoints.Proofs.critical_dimension_one
assert_no_sorry ThickPoints.Proofs.planar_disconnection
#print axioms ThickPoints.Proofs.planar_disconnection
assert_no_sorry ThickPoints.Proofs.planar_negative_levels
#print axioms ThickPoints.Proofs.planar_negative_levels

-- Theorem 11.1.
assert_no_sorry ThickPoints.Proofs.graphs_in_thick_sets
#print axioms ThickPoints.Proofs.graphs_in_thick_sets
assert_no_sorry ThickPoints.Proofs.alphaC_order
#print axioms ThickPoints.Proofs.alphaC_order

-- Theorem 10.1.
assert_no_sorry ThickPoints.Proofs.lfppExponent_spec
#print axioms ThickPoints.Proofs.lfppExponent_spec
assert_no_sorry ThickPoints.Proofs.distance_exponents
#print axioms ThickPoints.Proofs.distance_exponents
assert_no_sorry ThickPoints.Proofs.alphaC_add_lfppExponent
#print axioms ThickPoints.Proofs.alphaC_add_lfppExponent
assert_no_sorry ThickPoints.Proofs.point_to_point
#print axioms ThickPoints.Proofs.point_to_point
assert_no_sorry ThickPoints.Proofs.point_to_point_exponent
#print axioms ThickPoints.Proofs.point_to_point_exponent
assert_no_sorry ThickPoints.Proofs.distance_exponents_kernel
#print axioms ThickPoints.Proofs.distance_exponents_kernel
assert_no_sorry ThickPoints.Proofs.point_to_point_kernel
#print axioms ThickPoints.Proofs.point_to_point_kernel
assert_no_sorry ThickPoints.Proofs.lfppExponent_eq_setCharge
#print axioms ThickPoints.Proofs.lfppExponent_eq_setCharge

-- Corollaries 9.1 and 9.2, Lemma 2.2.
assert_no_sorry ThickPoints.Proofs.endpoint_strengths
#print axioms ThickPoints.Proofs.endpoint_strengths
assert_no_sorry ThickPoints.Proofs.endpoint_strengths_fixed
#print axioms ThickPoints.Proofs.endpoint_strengths_fixed
assert_no_sorry ThickPoints.Proofs.endpoint_strengths_kernel
#print axioms ThickPoints.Proofs.endpoint_strengths_kernel
assert_no_sorry ThickPoints.Proofs.endpoint_strengths_fixed_kernel
#print axioms ThickPoints.Proofs.endpoint_strengths_fixed_kernel
assert_no_sorry ThickPoints.Proofs.exists_field_of_bands
#print axioms ThickPoints.Proofs.exists_field_of_bands
assert_no_sorry ThickPoints.Proofs.exists_field_of_bands_kernel
#print axioms ThickPoints.Proofs.exists_field_of_bands_kernel
assert_no_sorry ThickPoints.Proofs.typical_chaos_points
#print axioms ThickPoints.Proofs.typical_chaos_points

-- Tests of the definitions: the field, the threshold, the kernels and the fields H_n, path lengths, the exponent, the chaos.
#print axioms ThickPoints.ST.exists_isLogField
#print axioms ThickPoints.ST.slope_addConst
#print axioms ThickPoints.ST.alphaC_eq
#print axioms ThickPoints.ST.isBandKernel_ballKernel
#print axioms ThickPoints.ST.exists_curve_min
#print axioms ThickPoints.ST2.exists_bands
#print axioms ThickPoints.ST2.passageDist_eq_weightedDistanceIn
#print axioms ThickPoints.ST2.passageDist_pos_lt_top
#print axioms ThickPoints.IsLFPPExponent.unique
#print axioms ThickPoints.ST2.exists_isChaos
#print axioms ThickPoints.coveringDim_eq_bot_iff

-- Results proved on the way: Lemma 2.1, Lemma 2.2, the slope and its kernel independence, Proposition 4.4, the routes, Lemma 7.1,
-- Proposition 7.2, the threshold is the slope, Lebesgue's covering theorem, the strict comparison.
#print axioms ThickPoints.Jn.F8
#print axioms ThickPoints.Jn.F9b
#print axioms ThickPoints.Jn.S1
#print axioms ThickPoints.Jn.P15
#print axioms ThickPoints.Jn.G12
#print axioms ThickPoints.Jn.E6b
#print axioms ThickPoints.Jn.P4a
#print axioms ThickPoints.Jn.P5
#print axioms ThickPoints.Jn.P14
#print axioms ThickPoints.Jn.D7
#print axioms ThickPoints.Jn.M18

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`ThickPoints, `SupercriticalLQGUniqueness, `PositiveQMetric, `LQGMetric, `HigherDimLQGMetric, `QuantumZipper,
    `NonposCharge, `AlmostSureLFPP, `LBMHigherDim, `ParameterizedWalk, `SupercriticalConformalCovariance, `GMCTilings,
    `BouRabeeGwynne, `HigherDimLFPP, `StrongConfluence, `LQGDimension, `SupercriticalLFPPAS, `AllChargeCovariance,
    `GaussianLQG, `ConformalDimension, `ReflectedWalk, `HigherDimLFPPAS, `SmallGammaGeodesics, `HigherDimLQGContinuity,
    `MinkowskiContent, `InteractingSLE, `BR1Bridges, `NV1Evidence, `SLUFieldSupport, `SLUMetricAPI, `SLUMetricAPI2,
    `SLUSupport]
  let mut roots : Array Name := #[]
  for m in moduleNames, data in env.header.moduleData do
    if included.any (·.isPrefixOf m) then
      for n in data.constNames do
        if env.getModuleIdxFor? n |>.any (moduleNames[·.toNat]! == m) then roots := roots.push n
  if roots.isEmpty then throwError "No included declarations found"
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    match ci with
    | .axiomInfo _ =>
      axioms := axioms.insert n
      unless allowed.contains n do
        throwError "Disallowed axiom reachable from included declarations: {n}"
    | _ => pure ()
    for c in ci.type.getUsedConstants do
      unless seen.contains c do pending := pending.push c
    if let some v := ci.value? (allowOpaque := true) then
      for c in v.getUsedConstants do
        unless seen.contains c do pending := pending.push c
  logInfo m!"CRITICAL_THICK_POINT_PERCOLATION_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
