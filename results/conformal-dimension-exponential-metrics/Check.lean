import ConformalDimension.AllTargets
import CriticalCase.Frozen.CD.Theorem12Crit
import Mathlib.Util.AssertNoSorry

/-! Release audit of the conformal-dimension formalization, every d ≥ 2: the six sealed frozen theorems of the
subcritical case 0 < γ < √(2d), the frozen definitions they use, the sealed frozen Theorem 1.2 of the critical case
γ = √(2d) and its provider, and every declaration of the included project modules. Every `#print axioms` report must
list only axioms among `propext`, `Classical.choice` and `Quot.sound`.

The critical theorem is proved for every strong exponential metric at Q = √(2d). No such continuous metric is
constructed in Lean, so it is conditional on an existence result for the critical metric; see `README.md` in this
folder. -/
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

-- Critical case, Theorem 1.2 at γ = γ_c = √(2d) (Q = √(2d)), conditional on the existence of the critical metric:
-- for every ξ > 0 and every strong exponential metric at (ξ, √(2d)), almost surely Cdim(ℝ^d, D_h) = d, and for each
-- fixed p > d, almost surely some metric quasisymmetric to D_h has zero p-dimensional Hausdorff measure.
assert_no_sorry CriticalCase.CD.theorem12_crit
#print axioms CriticalCase.CD.theorem12_crit
assert_no_sorry CriticalCase.Provider.CD.theorem12_crit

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
  let included : List Name := [`ConformalDimension, `CriticalCase, `LBMHigherDim, `GMCTilings, `ParameterizedWalk,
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
  logInfo m!"CONFORMAL_DIMENSION_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
