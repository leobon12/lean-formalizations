import CriticalCase
import Mathlib.Util.AssertNoSorry

/-! Release audit of the critical-case formalization (γ = √(2d), every d ≥ 2): the two sealed frozen theorems, their
providers, and every declaration of the included project modules. Every `#print axioms` report must list only axioms
among `propext`, `Classical.choice` and `Quot.sound`.

Both theorems are proved for every strong exponential metric at Q = √(2d). No such continuous metric is constructed in
Lean, so they are conditional on an existence result for the critical metric; see `README.md` in this folder. -/
set_option autoImplicit false

-- Minkowski content, Theorem 1.1 at γ = √(2d) (white-noise form): almost surely the critical derivative approximations
-- converge vaguely to a locally finite measure M, and the rescaled covering numbers of D_{h̄+f} by closed or open balls
-- converge to c · e^{γ(F+f)} M on every bounded Borel continuity set, for all continuous f at once.
assert_no_sorry CriticalCase.MK.theorem11_crit
#print axioms CriticalCase.MK.theorem11_crit
assert_no_sorry CriticalCase.Provider.MK.theorem11_crit

-- Conformal dimension, Theorem 1.2 at γ = γ_c = √(2d) (Q = √(2d)): almost surely Cdim(ℝ^d, D_h) = d, and for each fixed
-- p > d, almost surely some metric quasisymmetric to D_h has zero p-dimensional Hausdorff measure.
assert_no_sorry CriticalCase.CD.theorem12_crit
#print axioms CriticalCase.CD.theorem12_crit
assert_no_sorry CriticalCase.Provider.CD.theorem12_crit

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`CriticalCase, `ConformalDimension, `MinkowskiContent, `HigherDimLQGMetric,
    `HigherDimLQGContinuity, `HigherDimLFPP, `LQGMetric, `LQGDimension, `GaussianLQG, `QuantumZipper, `LBMHigherDim,
    `GMCTilings, `ParameterizedWalk, `BouRabeeGwynne, `ReflectedWalk, `InteractingSLE]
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
  logInfo m!"CRITICAL_CASE_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
