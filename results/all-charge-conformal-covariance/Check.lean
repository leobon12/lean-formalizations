import AllChargeCovariance
import Mathlib.Util.AssertNoSorry

/-! Release audit of the formalization of *Conformal covariance of exponential metrics at every set-to-set charge*: Theorem 1.1 of the
paper in every dimension d ≥ 2, the results on which its hypotheses rest (the metric exists and is unique up to a constant), the main
results on the way, and every declaration of the included project modules. Every `#print axioms` report must list only axioms among
`propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- Theorem 1.1 for d ≥ 3, every ψ > 0 and every sign of the charge: (4), (5), (6), the domain metric exists and is unique, and the
-- transformed field is locally admissible.
assert_no_sorry AllChargeCovariance.Proofs.coordinate_change
#print axioms AllChargeCovariance.Proofs.coordinate_change

-- Theorem 1.1 for d = 2 and every ψ > 0.
assert_no_sorry AllChargeCovariance.Proofs.coordinate_change_plane
#print axioms AllChargeCovariance.Proofs.coordinate_change_plane

-- The hypothesis on the metric is satisfied for every ψ > 0, and the metric is unique up to a deterministic factor (d ≥ 3).
assert_no_sorry AllChargeCovariance.ST.exists_isStrongMetric
#print axioms AllChargeCovariance.ST.exists_isStrongMetric
#print axioms AllChargeCovariance.ST.isStrongMetric_unique

-- Results proved on the way: Liouville's theorem, covariance under orthogonal maps, certificates of the metric for every sign of
-- the charge, and the bound at small scales for the transformed metric.
#print axioms AllChargeCovariance.Moebius.liouville_theorem
#print axioms AllChargeCovariance.Rot.orthogonal_covariance
#print axioms AllChargeCovariance.Cer.targetE
#print axioms AllChargeCovariance.Few.fewFar

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`AllChargeCovariance, `NonposCharge, `LFPPSmallDisorder, `SmallParameterAllDim, `CriticalCase, `LocalMeasureNonexistence, `PositiveQMetric, `MinkowskiContent, `ConformalDimension, `LBMHigherDim, `GMCTilings,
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
  logInfo m!"ALL_CHARGE_CONFORMAL_COVARIANCE_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
