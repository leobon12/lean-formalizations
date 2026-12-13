import LocalMeasureNonexistence.Frozen.Theorem12
import LocalMeasureNonexistence.Frozen.RepIndep
import Mathlib.Util.AssertNoSorry

/-! Release audit of the local-measure nonexistence formalization (every d ≥ 2): the two sealed frozen theorems, their
providers, the frozen definitions they use, and every declaration of the included project modules. Every
`#print axioms` report must list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- Theorem 1.2 and its corollary: for d ≥ 2 and 0 < Q < √(2d), a measurable assignment of measures to admissible
-- distributions on domains that is local (2) and Q-covariant (3) is either almost surely zero for every admissible
-- field on every domain, or almost surely infinite on every nonempty open set (exactly one of the two); if it is
-- almost surely locally finite, it is zero.
assert_no_sorry LocalMeasureNonexistence.theorem12
#print axioms LocalMeasureNonexistence.theorem12

-- §1: the reference field Ĥ = H + C does not depend on the representative H of the log-correlated field.
assert_no_sorry LocalMeasureNonexistence.repIndep
#print axioms LocalMeasureNonexistence.repIndep

-- The providers the two anchors are `by exact`.
assert_no_sorry LocalMeasureNonexistence.Provider.theorem12
assert_no_sorry LocalMeasureNonexistence.Provider.repIndep

-- The frozen definitions used by the statements.
#print LocalMeasureNonexistence.Domain
#print LocalMeasureNonexistence.hatHLaw
#print LocalMeasureNonexistence.IsAdmissible

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`LocalMeasureNonexistence, `PositiveQMetric, `MinkowskiContent, `ConformalDimension, `LBMHigherDim, `GMCTilings,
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
  let mut seen : NameSet := {}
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
    pending := pending ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      pending := pending ++ v.getUsedConstants
  logInfo m!"LOCAL_MEASURE_NONEXISTENCE_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
