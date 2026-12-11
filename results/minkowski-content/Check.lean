import MinkowskiContent.AllTargets
import Mathlib.Util.AssertNoSorry

/-! Release audit of the Minkowski-content formalization (subcritical case 0 < γ < √(2d), every d ≥ 2): the sealed frozen
Theorem 1.1, the two frozen covering numbers it uses, and every declaration of the included project modules. Every
`#print axioms` report must list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- Theorem 1.1: for every d ≥ 2, 0 < γ < √(2d), every ξ > 0 and every strong exponential metric at (ξ, d/γ + γ/2), there
-- is a deterministic c ∈ (0, ∞) such that, almost surely, simultaneously for every continuous f and every bounded Borel
-- set A with µ_{h+f}(∂A) = 0, ε^{γ/ξ} N_ε(A; D_{h+f}) → c µ_{h+f}(A) as ε ↓ 0, for closed and for open balls.
assert_no_sorry MinkowskiContent.theorem11
#print axioms MinkowskiContent.theorem11

-- The frozen covering numbers (closed and open balls of radius ε, centres anywhere).
#print MinkowskiContent.coverNum
#print MinkowskiContent.openCoverNum

-- The measure: e^{γ f} times the canonical (sphere-average) Gaussian multiplicative chaos of h.
#print LBMHigherDim.gmcAddFun

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`MinkowskiContent, `ConformalDimension, `LBMHigherDim, `GMCTilings, `ParameterizedWalk,
    `BouRabeeGwynne, `ReflectedWalk, `HigherDimLQGMetric, `HigherDimLQGContinuity, `HigherDimLFPP, `LQGMetric,
    `QuantumZipper, `LQGDimension, `GaussianLQG, `InteractingSLE]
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
  logInfo m!"MINKOWSKI_CONTENT_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
