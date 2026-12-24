import SubcriticalLimit
import Mathlib.Util.AssertNoSorry

/-! Release audit of the formalization of *Critical exponential metrics in higher dimensions: Euclidean topology and the subcritical
limit*: Theorems A and B in every dimension d ≥ 3, the existence and uniqueness of the metrics, the main results on the way, and every
declaration of the included project modules. Every `#print axioms` report must list only axioms among `propext`, `Classical.choice` and
`Quot.sound`. -/
set_option autoImplicit false

-- Theorem A and Theorem B.
assert_no_sorry SubcriticalLimit.Proofs.critical_topology
#print axioms SubcriticalLimit.Proofs.critical_topology
assert_no_sorry SubcriticalLimit.Proofs.subcritical_limit
#print axioms SubcriticalLimit.Proofs.subcritical_limit

-- The metric with median one exists for every 0 < ζ ≤ c, and any two are almost surely equal.
assert_no_sorry SubcriticalLimit.ST.exists_isMedianMetric
#print axioms SubcriticalLimit.ST.exists_isMedianMetric
assert_no_sorry SubcriticalLimit.ST.isMedianMetric_unique
#print axioms SubcriticalLimit.ST.isMedianMetric_unique

-- The family of Theorem B is unique; (1.3) with the critical metric itself; (1.4) with the supremum over ζ; each fixed parameter.
#print axioms SubcriticalLimit.ST.modification_unique
#print axioms SubcriticalLimit.ST.limit_to_critical
#print axioms SubcriticalLimit.ST.modulus_literal
#print axioms SubcriticalLimit.ST.fixed_parameter

-- Results proved on the way: Lemma 2.1, Lemma 2.2, Lemma 4.1, Corollary 4.3, the modulus for a family of parameters, Lemma 10.1.
#print axioms SubcriticalLimit.Mx.osc_given_statement
#print axioms SubcriticalLimit.Mx.height
#print axioms SubcriticalLimit.Br.bridge_visits
#print axioms SubcriticalLimit.Br.tail_sum_uniform'
#print axioms SubcriticalLimit.A11.tail_sum
#print axioms SubcriticalLimit.A15.main
#print axioms SubcriticalLimit.Cn2.N2

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`SubcriticalLimit, `ChargeContinuity, `StrongConfluence, `AllChargeCovariance,
    `NonposCharge, `PositiveQMetric, `MinkowskiContent, `ConformalDimension, `LBMHigherDim, `GMCTilings,
    `ParameterizedWalk, `BouRabeeGwynne, `ReflectedWalk, `HigherDimLQGMetric, `HigherDimLQGContinuity, `HigherDimLFPP,
    `LQGMetric, `QuantumZipper, `LQGDimension, `GaussianLQG, `InteractingSLE, `SmallGammaGeodesics,
    `SupercriticalLQGUniqueness, `SupercriticalConformalCovariance, `SLUSupport, `SLUMetricAPI, `SLUMetricAPI2,
    `SLUFieldSupport, `BR1Bridges, `NV1Evidence]
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := moduleNames[idx.toNat]!
    if included.any (·.isPrefixOf m) then
      roots := roots.push n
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
  logInfo m!"CRITICAL_METRIC_SUBCRITICAL_LIMIT_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
