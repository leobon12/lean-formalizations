import GMCTilings
import GMCTilings.Frozen.Theorem11Statement
import GMCTilings.Frozen.Theorem11
import GMCTilings.NonVacuity.Theorem11Hyps
import Mathlib.Util.AssertNoSorry

/-! Release audit of the GMC-sampled tilings formalization: the sealed frozen Theorem 1.1, its non-vacuity theorem, and
every declaration of the included project modules. Every `#print axioms` report must list only axioms among `propext`,
`Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

#print GMCTilings.Theorem11Statement
#print GMCTilings.theorem11
assert_no_sorry GMCTilings.theorem11
#print axioms GMCTilings.theorem11
#check GMCTilings.NV.theorem11_hypotheses_satisfiable_of_inRange
assert_no_sorry GMCTilings.NV.theorem11_hypotheses_satisfiable_of_inRange
#print axioms GMCTilings.NV.theorem11_hypotheses_satisfiable_of_inRange

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`GMCTilings, `ParameterizedWalk, `BouRabeeGwynne, `ReflectedWalk, `HigherDimLQGMetric,
    `HigherDimLFPP, `LQGMetric, `QuantumZipper, `LQGDimension, `GaussianLQG]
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
  logInfo m!"GMC_SAMPLED_TILINGS_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
