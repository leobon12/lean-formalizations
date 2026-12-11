import PositiveQMetric
import Mathlib.Util.AssertNoSorry

/-! Release audit of the positive-Q metric formalization (Theorem 1.2 in full, every d ≥ 3): the two sealed frozen
theorems, the frozen definitions they use, and every declaration of the included project modules. Every
`#print axioms` report must list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- Theorem 1.2: for d ≥ 3, ξ > 0 and a fixed mollifier, if Q(ξ) > 0 then Q(ξ) is a finite real number q,
-- a_ε = ε^{1−ξq+o(1)} with a_{rε}/a_ε → r^{1−ξq} (1.8), there is a normalized strong assignment D at (ξ, q) (Definition 1.1,
-- (1.6)) to which the rescaled LFPP metrics converge in probability jointly with h (1.7), unique up to a deterministic
-- constant on one event for every continuous Weyl perturbation (1.9), with one complete geodesic component, bounded
-- sets Euclidean-bounded and finite internal distances in connected open sets.
assert_no_sorry PositiveQMetric.STMTREC.theorem12
#print axioms PositiveQMetric.STMTREC.theorem12

-- (2.9) and the sentence after it: the upper exponent is one finite real number, for every parameter set.
assert_no_sorry PositiveQMetric.STMTREC.upperExponent_finite
#print axioms PositiveQMetric.STMTREC.upperExponent_finite

-- The frozen definitions used by the statements.
#print PositiveQMetric.STMTREC.upperExponent
#print PositiveQMetric.STMTREC.IsStrongAssignment

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`PositiveQMetric, `MinkowskiContent, `ConformalDimension, `LBMHigherDim, `GMCTilings,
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
  logInfo m!"POSITIVE_Q_METRIC_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
