import ConformalDimension.AllTargets
import Mathlib.Util.AssertNoSorry

/-! Release audit of the conformal-dimension formalization (subcritical case 0 < γ < √(2d), every d ≥ 2): the six
sealed frozen theorems, the frozen definitions they use, and every declaration of the included project modules. Every
`#print axioms` report must list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- Theorem 1.2: for every d ≥ 2, 0 < γ < √(2d), every ξ > 0 and every strong exponential metric at (ξ, d/γ + γ/2),
-- almost surely Cdim(ℝ^d, D_h) = d; for each fixed p > d, almost surely some metric δ_p makes the identity
-- (ℝ^d, D_h) → (ℝ^d, δ_p) quasisymmetric with H^p_{δ_p}(ℝ^d) = 0.
assert_no_sorry ConformalDimension.theorem12
#print axioms ConformalDimension.theorem12

-- Corollary 1.3: every weak subcritical exponential metric, d ≥ 3 (Contreras Hip–Zhuang class), and every weak
-- γ-LQG metric in the plane, 0 < γ < 2.
assert_no_sorry ConformalDimension.corollary13
#print axioms ConformalDimension.corollary13
assert_no_sorry ConformalDimension.corollary13_planar
#print axioms ConformalDimension.corollary13_planar

-- Corollary 1.4, planar part: the γ-LQG metric of Gwynne–Miller, 0 < γ < 2. (The γ-LQG sphere is not covered.)
assert_no_sorry ConformalDimension.corollary14_planar
#print axioms ConformalDimension.corollary14_planar

-- Non-vacuity: the paper's metrics satisfy the hypotheses of Theorem 1.2, for d ≥ 3 and for d = 2.
assert_no_sorry ConformalDimension.strong_nonempty_ge_three
#print axioms ConformalDimension.strong_nonempty_ge_three
assert_no_sorry ConformalDimension.strong_nonempty_two
#print axioms ConformalDimension.strong_nonempty_two

-- The frozen definitions used by the statements.
#print ConformalDimension.confDim
#print ConformalDimension.IsQuasisymmetric
#print ConformalDimension.MetricOn

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`ConformalDimension, `LBMHigherDim, `GMCTilings, `ParameterizedWalk, `BouRabeeGwynne,
    `ReflectedWalk, `HigherDimLQGMetric, `HigherDimLQGContinuity, `HigherDimLFPP, `LQGMetric, `QuantumZipper,
    `LQGDimension, `GaussianLQG, `InteractingSLE]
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
  logInfo m!"CONFORMAL_DIMENSION_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
