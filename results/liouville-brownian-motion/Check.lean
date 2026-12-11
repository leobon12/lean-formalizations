import LBMHigherDim
import Mathlib.Util.AssertNoSorry

/-! Release audit of the Liouville Brownian motion formalization (Bertacco–Gwynne, arXiv:2501.15936v2): the 25 sealed
target theorems (LBM for every subcritical γ in every d ≥ 2, Theorems A–E, the cone clock and the planar cone
identification), two further sealed anchors, and every declaration of the included project modules. Every
`#print axioms` report must list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- LBM for every d ≥ 2 and every γ ∈ (0, √(2d)): properties (a1)–(a10) of §5.
assert_no_sorry LBMHigherDim.lbm_a1
#print axioms LBMHigherDim.lbm_a1
assert_no_sorry LBMHigherDim.lbm_a2
#print axioms LBMHigherDim.lbm_a2
assert_no_sorry LBMHigherDim.lbm_a3
#print axioms LBMHigherDim.lbm_a3
assert_no_sorry LBMHigherDim.lbm_a3_moll
#print axioms LBMHigherDim.lbm_a3_moll
assert_no_sorry LBMHigherDim.lbm_a3_gs
#print axioms LBMHigherDim.lbm_a3_gs
assert_no_sorry LBMHigherDim.lbm_a3_mart
#print axioms LBMHigherDim.lbm_a3_mart
assert_no_sorry LBMHigherDim.lbm_a4
#print axioms LBMHigherDim.lbm_a4
assert_no_sorry LBMHigherDim.lbm_a5
#print axioms LBMHigherDim.lbm_a5
assert_no_sorry LBMHigherDim.lbm_a6
#print axioms LBMHigherDim.lbm_a6
assert_no_sorry LBMHigherDim.lbm_a7
#print axioms LBMHigherDim.lbm_a7
assert_no_sorry LBMHigherDim.lbm_a7_canonical
#print axioms LBMHigherDim.lbm_a7_canonical
assert_no_sorry LBMHigherDim.lbm_a8
#print axioms LBMHigherDim.lbm_a8
assert_no_sorry LBMHigherDim.lbm_a9
#print axioms LBMHigherDim.lbm_a9
assert_no_sorry LBMHigherDim.lbm_a10
#print axioms LBMHigherDim.lbm_a10

-- Theorem A, and the radial process of the planar field.
assert_no_sorry LBMHigherDim.theoremA
#print axioms LBMHigherDim.theoremA
assert_no_sorry LBMHigherDim.lgfRadialLaw_two
#print axioms LBMHigherDim.lgfRadialLaw_two
assert_no_sorry LBMHigherDim.sphPath_law_two
#print axioms LBMHigherDim.sphPath_law_two

-- Theorem B (spectral dimension, every d ≥ 2) and its heat-kernel form.
assert_no_sorry LBMHigherDim.theoremB
#print axioms LBMHigherDim.theoremB
assert_no_sorry LBMHigherDim.theoremB_kernel
#print axioms LBMHigherDim.theoremB_kernel

-- Theorems C and D, and the existence of the quantum cone (even d ≥ 2).
assert_no_sorry LBMHigherDim.theoremC
#print axioms LBMHigherDim.theoremC
assert_no_sorry LBMHigherDim.exists_isAlphaQuantumCone_even
#print axioms LBMHigherDim.exists_isAlphaQuantumCone_even
assert_no_sorry LBMHigherDim.theoremD
#print axioms LBMHigherDim.theoremD

-- The cone clock (Proposition L6.8), Theorem E (corrected form) and the planar cone identification (Theorem F).
assert_no_sorry LBMHigherDim.coneClock
#print axioms LBMHigherDim.coneClock
assert_no_sorry LBMHigherDim.theoremE
#print axioms LBMHigherDim.theoremE
assert_no_sorry LBMHigherDim.theoremF
#print axioms LBMHigherDim.theoremF

-- Two further sealed anchors used by the guide: the Wiener law and the canonical chaos.
assert_no_sorry LBMHigherDim.isBrownian_euclideanWienerLaw
#print axioms LBMHigherDim.isBrownian_euclideanWienerLaw
assert_no_sorry LBMHigherDim.isGMCOf_canonGMC
#print axioms LBMHigherDim.isGMCOf_canonGMC

-- The odd-dimensional cone limits behind Theorems C and D (every d ≥ 2).
assert_no_sorry LBMHigherDim.isFirstPassageLimit_coneRadialLaw
#print axioms LBMHigherDim.isFirstPassageLimit_coneRadialLaw
assert_no_sorry LBMHigherDim.tendsto_tvDist_zoom
#print axioms LBMHigherDim.tendsto_tvDist_zoom

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`LBMHigherDim, `GMCTilings, `ParameterizedWalk, `BouRabeeGwynne, `ReflectedWalk,
    `HigherDimLQGMetric, `HigherDimLFPP, `LQGMetric, `QuantumZipper, `LQGDimension, `GaussianLQG]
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
  logInfo m!"LIOUVILLE_BROWNIAN_MOTION_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
