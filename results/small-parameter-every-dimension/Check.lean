import SmallParameterAllDim
import Mathlib.Util.AssertNoSorry

/-! Release audit of the small-parameter every-dimension formalization: the 76 sealed frozen theorems of the two papers
(F: first-order fluctuations, Theorems 1.1, 1.2 and Corollary 8.2; G: transverse geodesics, Theorems A, B and C), the
21 frozen definitions they use, and every declaration of the included project modules. Every `#print axioms` report must
list only axioms among `propext`, `Classical.choice` and `Quot.sound`. -/
set_option autoImplicit false

-- Paper F, Theorem 1.1 (every d ≥ 2): almost surely through all real γ ↓ 0 with the rate O(γ^β) for every β < β_d ((1.8)–(1.9)); in every Lp with the rate ((1.8), (1.10)); the limit law N(0, v_d) ((1.11)); v₂ = 3/8.
assert_no_sorry SmallParameterAllDim.theorem11_as
#print axioms SmallParameterAllDim.theorem11_as
assert_no_sorry SmallParameterAllDim.theorem11_lp
#print axioms SmallParameterAllDim.theorem11_lp
assert_no_sorry SmallParameterAllDim.theorem11_law
#print axioms SmallParameterAllDim.theorem11_law
assert_no_sorry SmallParameterAllDim.firstOrderVar_two
#print axioms SmallParameterAllDim.firstOrderVar_two

-- Paper F, Theorem 1.2 (planar compact sets): almost surely and in every Lp ((1.12)).
assert_no_sorry SmallParameterAllDim.theorem12_as
#print axioms SmallParameterAllDim.theorem12_as
assert_no_sorry SmallParameterAllDim.theorem12_lp
#print axioms SmallParameterAllDim.theorem12_lp

-- Paper F, Corollary 8.2 (opposite-face normalization, every d ≥ 2): almost surely and in every Lp, with q_d < 0.
assert_no_sorry SmallParameterAllDim.corollary82_as
#print axioms SmallParameterAllDim.corollary82_as
assert_no_sorry SmallParameterAllDim.corollary82_lp
#print axioms SmallParameterAllDim.corollary82_lp

-- Paper F, companions: non-vacuity of the hypotheses, the segment pairing H_d (Lemma 2.1), and the independence of the choice of the common-field family.
assert_no_sorry SmallParameterAllDim.nonvacuity
#print axioms SmallParameterAllDim.nonvacuity
assert_no_sorry SmallParameterAllDim.segPairing_spec
#print axioms SmallParameterAllDim.segPairing_spec
assert_no_sorry SmallParameterAllDim.commonField_indist
#print axioms SmallParameterAllDim.commonField_indist
assert_no_sorry SmallParameterAllDim.IsCommonFieldFamilyS.mono
#print axioms SmallParameterAllDim.IsCommonFieldFamilyS.mono
assert_no_sorry SmallParameterAllDim.indist_small
#print axioms SmallParameterAllDim.indist_small

-- Paper F, sanity lemmas for the frozen definitions.
assert_no_sorry SmallParameterAllDim.segPairing_zero
#print axioms SmallParameterAllDim.segPairing_zero
assert_no_sorry SmallParameterAllDim.segLenPairing_self
#print axioms SmallParameterAllDim.segLenPairing_self
assert_no_sorry SmallParameterAllDim.betaD_two
#print axioms SmallParameterAllDim.betaD_two
assert_no_sorry SmallParameterAllDim.betaD_of_three_le
#print axioms SmallParameterAllDim.betaD_of_three_le
assert_no_sorry SmallParameterAllDim.jFun_zero
#print axioms SmallParameterAllDim.jFun_zero
assert_no_sorry SmallParameterAllDim.xiGamma_pos
#print axioms SmallParameterAllDim.xiGamma_pos
assert_no_sorry SmallParameterAllDim.exists_isParam
#print axioms SmallParameterAllDim.exists_isParam
assert_no_sorry SmallParameterAllDim.isParam_iff_caseSplit
#print axioms SmallParameterAllDim.isParam_iff_caseSplit
assert_no_sorry SmallParameterAllDim.isCommonFieldFamilyS_of
#print axioms SmallParameterAllDim.isCommonFieldFamilyS_of
assert_no_sorry SmallParameterAllDim.jFun_integrable
#print axioms SmallParameterAllDim.jFun_integrable
assert_no_sorry SmallParameterAllDim.unitSphereProb_isProb
#print axioms SmallParameterAllDim.unitSphereProb_isProb
assert_no_sorry SmallParameterAllDim.zero_mem_cubeFace
#print axioms SmallParameterAllDim.zero_mem_cubeFace
assert_no_sorry SmallParameterAllDim.e₁_mem_cubeFace
#print axioms SmallParameterAllDim.e₁_mem_cubeFace
assert_no_sorry SmallParameterAllDim.faceDist_euclid
#print axioms SmallParameterAllDim.faceDist_euclid
assert_no_sorry SmallParameterAllDim.isMedianOne_of_isLowerMedianOne
#print axioms SmallParameterAllDim.isMedianOne_of_isLowerMedianOne

-- Paper G, Theorem A (every d ≥ 2): almost sure existence and uniqueness of the geodesic; (1.6) moments; (1.7) small height; (1.8) tight separation; negative moments; (1.9) tails; (1.10) limit laws; the exponent selection remark.
assert_no_sorry SmallParameterAllDim.STG.geodesic_ae_unique
#print axioms SmallParameterAllDim.STG.geodesic_ae_unique
assert_no_sorry SmallParameterAllDim.STG.moment_bound
#print axioms SmallParameterAllDim.STG.moment_bound
assert_no_sorry SmallParameterAllDim.STG.small_height
#print axioms SmallParameterAllDim.STG.small_height
assert_no_sorry SmallParameterAllDim.STG.tight_separation_upper
#print axioms SmallParameterAllDim.STG.tight_separation_upper
assert_no_sorry SmallParameterAllDim.STG.tight_separation_lower
#print axioms SmallParameterAllDim.STG.tight_separation_lower
assert_no_sorry SmallParameterAllDim.STG.neg_moments
#print axioms SmallParameterAllDim.STG.neg_moments
assert_no_sorry SmallParameterAllDim.STG.upper_tail_limsup
#print axioms SmallParameterAllDim.STG.upper_tail_limsup
assert_no_sorry SmallParameterAllDim.STG.upper_tail_liminf
#print axioms SmallParameterAllDim.STG.upper_tail_liminf
assert_no_sorry SmallParameterAllDim.STG.limit_laws_upper
#print axioms SmallParameterAllDim.STG.limit_laws_upper
assert_no_sorry SmallParameterAllDim.STG.limit_laws_lower
#print axioms SmallParameterAllDim.STG.limit_laws_lower
assert_no_sorry SmallParameterAllDim.STG.exponent_selection_lt
#print axioms SmallParameterAllDim.STG.exponent_selection_lt
assert_no_sorry SmallParameterAllDim.STG.exponent_selection_gt
#print axioms SmallParameterAllDim.STG.exponent_selection_gt

-- Paper G, Theorem A in the γ-parameterization.
assert_no_sorry SmallParameterAllDim.STG.moment_bound_gamma
#print axioms SmallParameterAllDim.STG.moment_bound_gamma
assert_no_sorry SmallParameterAllDim.STG.small_height_gamma
#print axioms SmallParameterAllDim.STG.small_height_gamma
assert_no_sorry SmallParameterAllDim.STG.tight_separation_gamma_upper
#print axioms SmallParameterAllDim.STG.tight_separation_gamma_upper
assert_no_sorry SmallParameterAllDim.STG.tight_separation_gamma_lower
#print axioms SmallParameterAllDim.STG.tight_separation_gamma_lower
assert_no_sorry SmallParameterAllDim.STG.neg_moments_gamma
#print axioms SmallParameterAllDim.STG.neg_moments_gamma
assert_no_sorry SmallParameterAllDim.STG.upper_tail_gamma_limsup
#print axioms SmallParameterAllDim.STG.upper_tail_gamma_limsup
assert_no_sorry SmallParameterAllDim.STG.upper_tail_gamma_liminf
#print axioms SmallParameterAllDim.STG.upper_tail_gamma_liminf
assert_no_sorry SmallParameterAllDim.STG.limit_laws_gamma_upper
#print axioms SmallParameterAllDim.STG.limit_laws_gamma_upper
assert_no_sorry SmallParameterAllDim.STG.limit_laws_gamma_lower
#print axioms SmallParameterAllDim.STG.limit_laws_gamma_lower

-- Paper G, Theorem B: the exponent bound (1.11).
assert_no_sorry SmallParameterAllDim.STG.exponent_bound
#print axioms SmallParameterAllDim.STG.exponent_bound

-- Paper G, Theorem C: tightness of the rescaled path (1.12), longitudinal vanishing (1.13), path limit laws (1.14), and existence of subsequential limit laws.
assert_no_sorry SmallParameterAllDim.STG.path_tightness
#print axioms SmallParameterAllDim.STG.path_tightness
assert_no_sorry SmallParameterAllDim.STG.longitudinal_vanishing
#print axioms SmallParameterAllDim.STG.longitudinal_vanishing
assert_no_sorry SmallParameterAllDim.STG.path_limit_laws_upper
#print axioms SmallParameterAllDim.STG.path_limit_laws_upper
assert_no_sorry SmallParameterAllDim.STG.path_limit_laws_lower
#print axioms SmallParameterAllDim.STG.path_limit_laws_lower
assert_no_sorry SmallParameterAllDim.STG.subseqLawLimit_exists
#print axioms SmallParameterAllDim.STG.subseqLawLimit_exists
assert_no_sorry SmallParameterAllDim.STG.subseqLawLimit_exists_gamma
#print axioms SmallParameterAllDim.STG.subseqLawLimit_exists_gamma

-- Paper G, companions: non-vacuity, one pair of constants for all clauses, and the equivalence of each split pair of anchors with the paper's single statement.
assert_no_sorry SmallParameterAllDim.STG.hypotheses_nonempty
#print axioms SmallParameterAllDim.STG.hypotheses_nonempty
assert_no_sorry SmallParameterAllDim.STG.gamma_param_nonempty
#print axioms SmallParameterAllDim.STG.gamma_param_nonempty
assert_no_sorry SmallParameterAllDim.STG.shared_constants_of_split
#print axioms SmallParameterAllDim.STG.shared_constants_of_split
assert_no_sorry SmallParameterAllDim.STG.shared_constants_gamma_of_split
#print axioms SmallParameterAllDim.STG.shared_constants_gamma_of_split
assert_no_sorry SmallParameterAllDim.STG.SplitEquiv.tight_separation_split
#print axioms SmallParameterAllDim.STG.SplitEquiv.tight_separation_split
assert_no_sorry SmallParameterAllDim.STG.SplitEquiv.tight_separation_gamma_split
#print axioms SmallParameterAllDim.STG.SplitEquiv.tight_separation_gamma_split
assert_no_sorry SmallParameterAllDim.STG.SplitEquiv.upper_tail_split
#print axioms SmallParameterAllDim.STG.SplitEquiv.upper_tail_split
assert_no_sorry SmallParameterAllDim.STG.SplitEquiv.upper_tail_gamma_split
#print axioms SmallParameterAllDim.STG.SplitEquiv.upper_tail_gamma_split
assert_no_sorry SmallParameterAllDim.STG.SplitEquiv.limit_laws_split
#print axioms SmallParameterAllDim.STG.SplitEquiv.limit_laws_split
assert_no_sorry SmallParameterAllDim.STG.SplitEquiv.limit_laws_gamma_split
#print axioms SmallParameterAllDim.STG.SplitEquiv.limit_laws_gamma_split
assert_no_sorry SmallParameterAllDim.STG.SplitEquiv.path_limit_laws_split
#print axioms SmallParameterAllDim.STG.SplitEquiv.path_limit_laws_split
assert_no_sorry SmallParameterAllDim.STG.SplitEquiv.exponent_selection_split
#print axioms SmallParameterAllDim.STG.SplitEquiv.exponent_selection_split

-- Paper G, sanity lemmas for the frozen definitions.
assert_no_sorry SmallParameterAllDim.STG.e₁_eq_single
#print axioms SmallParameterAllDim.STG.e₁_eq_single
assert_no_sorry SmallParameterAllDim.STG.inner_e₁_eq_coord
#print axioms SmallParameterAllDim.STG.inner_e₁_eq_coord
assert_no_sorry SmallParameterAllDim.STG.norm_e₁
#print axioms SmallParameterAllDim.STG.norm_e₁
assert_no_sorry SmallParameterAllDim.STG.maxDev_straightPath
#print axioms SmallParameterAllDim.STG.maxDev_straightPath
assert_no_sorry SmallParameterAllDim.STG.maxDev_pos_of_infDist_pos
#print axioms SmallParameterAllDim.STG.maxDev_pos_of_infDist_pos
assert_no_sorry SmallParameterAllDim.STG.rescaledPath_straightPath
#print axioms SmallParameterAllDim.STG.rescaledPath_straightPath
assert_no_sorry SmallParameterAllDim.STG.longDev_straightPath
#print axioms SmallParameterAllDim.STG.longDev_straightPath
assert_no_sorry SmallParameterAllDim.STG.isSubseqLawLimit_const
#print axioms SmallParameterAllDim.STG.isSubseqLawLimit_const

-- The 21 frozen definitions used by the statements.
assert_no_sorry SmallParameterAllDim.segPairing
assert_no_sorry SmallParameterAllDim.segLenPairing
assert_no_sorry SmallParameterAllDim.jFun
assert_no_sorry SmallParameterAllDim.cConst
assert_no_sorry SmallParameterAllDim.firstOrderVar
assert_no_sorry SmallParameterAllDim.betaD
assert_no_sorry SmallParameterAllDim.IsParam
assert_no_sorry SmallParameterAllDim.IsLowerMedianOne
assert_no_sorry SmallParameterAllDim.cubeFace
assert_no_sorry SmallParameterAllDim.faceDist
assert_no_sorry SmallParameterAllDim.IsFaceMedianOne
assert_no_sorry SmallParameterAllDim.qFace
assert_no_sorry SmallParameterAllDim.IsCommonFieldFamily
assert_no_sorry SmallParameterAllDim.IsCommonFieldFamilyS
assert_no_sorry SmallParameterAllDim.NV
assert_no_sorry SmallParameterAllDim.STG.straightPath
assert_no_sorry SmallParameterAllDim.STG.maxDev
assert_no_sorry SmallParameterAllDim.STG.rescaledPath
assert_no_sorry SmallParameterAllDim.STG.longDev
assert_no_sorry SmallParameterAllDim.STG.aXi
assert_no_sorry SmallParameterAllDim.STG.IsSubseqLawLimit

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`SmallParameterAllDim, `HigherDimLQGMetric, `HigherDimLQGContinuity, `HigherDimLFPP,
    `LQGMetric, `QuantumZipper, `LQGDimension, `GaussianLQG, `SmallGammaGeodesics, `ConformalDimension,
    `PositiveQMetric]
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
  logInfo m!"SMALL_PARAMETER_ALL_DIM_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
