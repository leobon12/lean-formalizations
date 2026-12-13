import LFPPSmallDisorder.Frozen.Theorem11
import Mathlib.Util.AssertNoSorry

/-! Release audit of the LFPP small-disorder formalization (every d ≥ 2): the sealed frozen theorem, its provider, the main
results proved on the way, and every declaration of the included project modules. Every `#print axioms` report must list only
axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- Theorem 1.1: one k : ℕ → ℝ is, for every d ≥ 2 and every admissible mollifier, the coefficient (1.7) of ξ^{4/3} in the
-- exponent of the lower median of the LFPP distance; 0.19967021 (d − 1)^{2/3} < k d ≤ C∞ (d − 1)^{2/3} (1.8); and
-- k d / (d − 1)^{2/3} → C∞ = 3 π^{2/3} / 2^{7/3} (1.9).
assert_no_sorry LFPPSmallDisorder.theorem11
#print axioms LFPPSmallDisorder.theorem11
assert_no_sorry LFPPSmallDisorder.Provider.theorem11

-- Results proved on the way: k₂ > 0.19967021; Theorem HESS (SD (5.10)); SD Proposition 5.1; the lower half of (1.9);
-- the Route U upper bound with the factor m^{2/3}.
#print axioms LFPPSmallDisorder.P_LE_kappa_two_lower
#print axioms LFPPSmallDisorder.P_H8_thmHESS
#print axioms LFPPSmallDisorder.P_P5e_prop51
#print axioms LFPPSmallDisorder.P_P5d_liminf_kappa_ge
#print axioms LFPPSmallDisorder.P_U11_meanMaxAction_heat_le

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`LFPPSmallDisorder, `LocalMeasureNonexistence, `PositiveQMetric, `MinkowskiContent, `ConformalDimension, `LBMHigherDim, `GMCTilings,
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
  logInfo m!"LFPP_SMALL_DISORDER_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
