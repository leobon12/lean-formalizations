import NonposCharge
import Mathlib.Util.AssertNoSorry

/-! Release audit of the formalization of *Existence and uniqueness of LQG metrics at nonpositive charge* (d ≥ 3): Theorems A
and B of the paper, the version for the sharp cutoffs from which Theorem A is derived, the main results on the way, and every
declaration of the included project modules. Every `#print axioms` report must list only axioms among `propext`,
`Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- Theorem A: the charge q exists, does not depend on the kernel or on the solid targets; for q ≤ 0 there is a unique normalized
-- strong assignment, every other one is a deterministic multiple, and the rescaled approximations and crossings converge.
assert_no_sorry NonposCharge.Proofs.TheoremA
#print axioms NonposCharge.Proofs.TheoremA

-- Theorem B: singular points, the component, completeness for q = 0, escape to infinity for q < 0, continua, polar sets.
assert_no_sorry NonposCharge.Proofs.TheoremB
#print axioms NonposCharge.Proofs.TheoremB

-- Theorem 1.10: existence and uniqueness of the strong exponential metric for the field pinned by the unit sphere.
assert_no_sorry NonposCharge.Proofs.main_theorem
#print axioms NonposCharge.Proofs.main_theorem

-- Results proved on the way: comparability of the normalizers, and rigidity of coupled scale families.
#print axioms NonposCharge.Proofs.normalizers_comparable
#print axioms NonposCharge.Proofs.rigidity

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`NonposCharge, `LFPPSmallDisorder, `SmallParameterAllDim, `CriticalCase, `LocalMeasureNonexistence, `PositiveQMetric, `MinkowskiContent, `ConformalDimension, `LBMHigherDim, `GMCTilings,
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
  logInfo m!"NONPOSITIVE_CHARGE_METRIC_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
