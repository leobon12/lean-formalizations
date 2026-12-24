import ChargeContinuity
import Mathlib.Util.AssertNoSorry

/-! Release audit of the formalization of *Almost sure continuity of log-correlated metrics in the Weyl parameter*: the Main theorem,
Corollary 8.3 and Corollary 9.2 in every dimension d ≥ 2, the main results on the way, and every declaration of the included project
modules. Every `#print axioms` report must list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- The Main theorem, and Corollary 8.3 on the whole axis.
assert_no_sorry ChargeContinuity.Proofs.continuous_modification
#print axioms ChargeContinuity.Proofs.continuous_modification
assert_no_sorry ChargeContinuity.Proofs.continuousAt_values
#print axioms ChargeContinuity.Proofs.continuousAt_values

-- Corollary 9.2: the canonical metrics satisfy Definition 1.1, they exist with the normalization (N), and they have a continuous
-- modification; Corollary 8.3 for them.
assert_no_sorry ChargeContinuity.Proofs.canonical_isMetricAssignment
#print axioms ChargeContinuity.Proofs.canonical_isMetricAssignment
assert_no_sorry ChargeContinuity.Proofs.exists_canonical_normalized
#print axioms ChargeContinuity.Proofs.exists_canonical_normalized
assert_no_sorry ChargeContinuity.Proofs.canonical_continuous_modification
#print axioms ChargeContinuity.Proofs.canonical_continuous_modification
assert_no_sorry ChargeContinuity.Proofs.canonical_continuousAt_values
#print axioms ChargeContinuity.Proofs.canonical_continuousAt_values

-- The continuous modification is unique; (L) and (R) are convergence in the topology of closed epigraphs.
#print axioms ChargeContinuity.ST.modification_unique
#print axioms ChargeContinuity.ST.lscConverges_iff
#print axioms ChargeContinuity.ST.lscContinuous_iff

-- Results proved on the way: Lemma 1.2, Proposition 3.1, Proposition 5.2, Proposition 6.1, Proposition 7.1, Theorem 7.2.
#print axioms ChargeContinuity.Sep.lemma12_annuli
#print axioms ChargeContinuity.Sep.lemma12_balls
#print axioms ChargeContinuity.Close.c11
#print axioms ChargeContinuity.Close.p6
#print axioms ChargeContinuity.Close.q10
#print axioms ChargeContinuity.Close.prop7_1
#print axioms ChargeContinuity.Close.thm7_2

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`ChargeContinuity, `StrongConfluence, `AllChargeCovariance, `NonposCharge,
    `PositiveQMetric, `MinkowskiContent, `ConformalDimension, `LBMHigherDim, `GMCTilings, `ParameterizedWalk,
    `BouRabeeGwynne, `ReflectedWalk, `HigherDimLQGMetric, `HigherDimLQGContinuity, `HigherDimLFPP, `LQGMetric,
    `QuantumZipper, `LQGDimension, `GaussianLQG, `InteractingSLE, `SmallGammaGeodesics, `SupercriticalLQGUniqueness,
    `SupercriticalConformalCovariance, `SLUSupport, `SLUMetricAPI, `SLUMetricAPI2, `SLUFieldSupport, `BR1Bridges,
    `NV1Evidence]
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
  logInfo m!"CHARGE_PARAMETER_CONTINUITY_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
