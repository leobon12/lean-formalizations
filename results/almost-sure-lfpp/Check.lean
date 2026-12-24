import AlmostSureLFPP
import Mathlib.Util.AssertNoSorry

/-! Release audit of the formalization of *Almost sure convergence of Liouville first passage percolation: All positive couplings, all signs
of the charge and all d ≥ 2*: the Theorem of page 1 and Corollary 1.1 in full, the main results on the way, and every declaration of the
included project modules. Every `#print axioms` report must list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- The Theorem of page 1, and the charge.
assert_no_sorry AlmostSureLFPP.Proofs.lfpp_tendsto_ae
#print axioms AlmostSureLFPP.Proofs.lfpp_tendsto_ae
assert_no_sorry AlmostSureLFPP.Proofs.lfppCharge_eq
#print axioms AlmostSureLFPP.Proofs.lfppCharge_eq
assert_no_sorry AlmostSureLFPP.Proofs.lfppCharge_eq_setCharge
#print axioms AlmostSureLFPP.Proofs.lfppCharge_eq_setCharge
assert_no_sorry AlmostSureLFPP.Proofs.lfppCharge_plane
#print axioms AlmostSureLFPP.Proofs.lfppCharge_plane

-- Corollary 1.1: uniqueness up to a factor, the normalized limits, the compact convolution, the heat kernel, the sharp cutoff.
assert_no_sorry AlmostSureLFPP.Proofs.isLQGMetric_unique
#print axioms AlmostSureLFPP.Proofs.isLQGMetric_unique
assert_no_sorry AlmostSureLFPP.Proofs.exists_normalizedBy
#print axioms AlmostSureLFPP.Proofs.exists_normalizedBy
assert_no_sorry AlmostSureLFPP.Proofs.normalizedBy_unique
#print axioms AlmostSureLFPP.Proofs.normalizedBy_unique
assert_no_sorry AlmostSureLFPP.Proofs.convolution_converges
#print axioms AlmostSureLFPP.Proofs.convolution_converges
assert_no_sorry AlmostSureLFPP.Proofs.heat_converges
#print axioms AlmostSureLFPP.Proofs.heat_converges
assert_no_sorry AlmostSureLFPP.Proofs.sharp_converges
#print axioms AlmostSureLFPP.Proofs.sharp_converges

-- The jointly continuous versions exist.
assert_no_sorry AlmostSureLFPP.Proofs.exists_isHeatConvolution
#print axioms AlmostSureLFPP.Proofs.exists_isHeatConvolution
assert_no_sorry AlmostSureLFPP.Proofs.exists_hasJointSharpField
#print axioms AlmostSureLFPP.Proofs.exists_hasJointSharpField

-- Tests of the definitions: polygonal paths, the median, the law of the field, the epigraph topology, the normalization.
#print axioms AlmostSureLFPP.ST.lfppDist_eq_polygonal
#print axioms AlmostSureLFPP.ST.aEps_pos
#print axioms AlmostSureLFPP.ST.aEps_eq
#print axioms AlmostSureLFPP.ST.map_eq_normLGFLaw
#print axioms AlmostSureLFPP.ST.continuous_mollify_joint
#print axioms AlmostSureLFPP.ST.lscConverges_iff
#print axioms AlmostSureLFPP.ST.isNormalizedBy_shell_iff
#print axioms AlmostSureLFPP.ST.ofPlane_bijective

-- Results proved on the way: many good scales, the first comparison, one step of the contraction, the comparison with factor 1 + u, the
-- identification of the limits for d ≥ 3 and d = 2, the unique median.
#print axioms AlmostSureLFPP.Skel.fin_many
#print axioms AlmostSureLFPP.Fst.main
#print axioms AlmostSureLFPP.Ctr.main
#print axioms AlmostSureLFPP.Skel.fin_b8
#print axioms AlmostSureLFPP.Skel.fin_c1
#print axioms AlmostSureLFPP.Bor.main
#print axioms AlmostSureLFPP.Skel.fin_c2
#print axioms AlmostSureLFPP.Mun.main

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`AlmostSureLFPP, `SupercriticalLQGUniqueness, `PositiveQMetric, `LQGMetric,
    `HigherDimLQGMetric, `QuantumZipper, `NonposCharge, `ParameterizedWalk, `SupercriticalConformalCovariance,
    `LBMHigherDim, `GMCTilings, `BouRabeeGwynne, `HigherDimLFPP, `StrongConfluence, `LQGDimension,
    `SupercriticalLFPPAS, `AllChargeCovariance, `GaussianLQG, `ReflectedWalk, `ConformalDimension, `HigherDimLFPPAS,
    `SmallGammaGeodesics, `HigherDimLQGContinuity, `MinkowskiContent, `SLUSupport, `SLUFieldSupport, `NV1Evidence,
    `SLUMetricAPI2, `InteractingSLE, `BR1Bridges, `SLUMetricAPI]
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
  logInfo m!"ALMOST_SURE_LFPP_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
