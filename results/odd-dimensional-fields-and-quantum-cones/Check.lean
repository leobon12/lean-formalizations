import OddDimQuantumCones
import GMCTilings.Cone.Discharged
import Mathlib.Util.AssertNoSorry

/-! Release audit of the formalization of *Odd-Dimensional Fields and Quantum Cones*: the nine main results, the theorems of the earlier
libraries which they use, the main results on the way, and every declaration of the included project modules. Every `#print axioms` report
must list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- Theorem A; (2.4) and (2.5), that is Lemma 4.2 and Corollary 4.3; Theorems B and C.
assert_no_sorry OddDimQuantumCones.Proofs.theoremA
#print axioms OddDimQuantumCones.Proofs.theoremA
assert_no_sorry OddDimQuantumCones.Proofs.transferFunction_eq
#print axioms OddDimQuantumCones.Proofs.transferFunction_eq
assert_no_sorry OddDimQuantumCones.Proofs.corollary43
#print axioms OddDimQuantumCones.Proofs.corollary43
assert_no_sorry OddDimQuantumCones.Proofs.theoremB
#print axioms OddDimQuantumCones.Proofs.theoremB
assert_no_sorry OddDimQuantumCones.Proofs.theoremC
#print axioms OddDimQuantumCones.Proofs.theoremC

-- Theorem 7.1, Proposition 7.2, Theorem 7.3, Corollary 7.4.
assert_no_sorry OddDimQuantumCones.Proofs.theorem71
#print axioms OddDimQuantumCones.Proofs.theorem71
assert_no_sorry OddDimQuantumCones.Proofs.proposition72
#print axioms OddDimQuantumCones.Proofs.proposition72
assert_no_sorry OddDimQuantumCones.Proofs.theorem73
#print axioms OddDimQuantumCones.Proofs.theorem73
assert_no_sorry OddDimQuantumCones.Proofs.corollary74
#print axioms OddDimQuantumCones.Proofs.corollary74

-- Forms with weaker hypotheses: (2.3) for every d ≥ 3 and around every point, Theorems B and C for every d ≥ 2, the cone for every d ≥ 3.
assert_no_sorry GMCTilings.map_twoSidedWienerLaw_maPath
#print axioms GMCTilings.map_twoSidedWienerLaw_maPath
assert_no_sorry LBMHigherDim.map_sphPath
#print axioms LBMHigherDim.map_sphPath
assert_no_sorry LBMHigherDim.isFirstPassageLimit_coneRadialLaw
#print axioms LBMHigherDim.isFirstPassageLimit_coneRadialLaw
assert_no_sorry GMCTilings.Cone.exists_isAlphaQuantumCone_final
#print axioms GMCTilings.Cone.exists_isAlphaQuantumCone_final
assert_no_sorry LBMHigherDim.tendsto_tvDist_zoom
#print axioms LBMHigherDim.tendsto_tvDist_zoom

-- Wiener integrals: existence and uniqueness.
#print axioms OddDimQuantumCones.exists_isWienerIntegral
#print axioms OddDimQuantumCones.IsWienerIntegral.ae_eq

-- Results proved on the way: (1.7), the derivatives and the regularity of the moving average, linear systems, the bound in Corollary 7.4.
#print axioms OddDimQuantumCones.Tf.integral_qd_mul_cexp
#print axioms OddDimQuantumCones.Kd.contDiff_Sd_odd
#print axioms OddDimQuantumCones.Hk.holder_kernelConv_all
#print axioms OddDimQuantumCones.Vk.no_ms_deriv
#print axioms OddDimQuantumCones.Lt.lti_decomp
#print axioms OddDimQuantumCones.Br.abs_secondMoment_sub_le

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`OddDimQuantumCones, `LBMHigherDim, `GMCTilings, `ParameterizedWalk,
    `HigherDimLQGMetric, `HigherDimLFPP, `BouRabeeGwynne, `ReflectedWalk, `LQGMetric, `QuantumZipper, `LQGDimension,
    `GaussianLQG]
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
  logInfo m!"ODD_DIM_QUANTUM_CONES_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
