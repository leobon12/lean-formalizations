import ParameterizedWalk
import ParameterizedWalkGMC
import Mathlib.Util.AssertNoSorry

/-! Release audit of the parameterized-walk formalization: the five sealed theorems of the draft of 9 November 2026,
the 108 numbered entries of the revised paper of 7 December 2026 (namespace `ParameterizedWalk.Paper`), and every
declaration of the included project modules. Every `#print axioms` report must list only axioms among `propext`,
`Classical.choice` and `Quot.sound`.

One printed claim is NOT proved: claim (i) of Remark 6.3 ("it is possible that X^n_{T^n} = ∞ with positive
probability"). It is the proposition `ParameterizedWalk.Paper.remark_6_3_claim_i_target`, which is only stated; the
entry `remark_6_3` proves claims (ii)–(iv) of the remark. -/
set_option autoImplicit false

-- Phase 1: Theorems 1.8, 1.9, 1.10 (now 1.11), 1.13 and 1.14 of the draft of 9 November 2026, sealed frozen anchors.
assert_no_sorry ParameterizedWalk.walkConvergence_finiteTilings
#print axioms ParameterizedWalk.walkConvergence_finiteTilings
assert_no_sorry ParameterizedWalk.walkConvergence_infiniteTilings
#print axioms ParameterizedWalk.walkConvergence_infiniteTilings
assert_no_sorry ParameterizedWalk.walkCoupling_shapeCondition
#print axioms ParameterizedWalk.walkCoupling_shapeCondition
assert_no_sorry ParameterizedWalk.linftyConvergence_finiteTilings
#print axioms ParameterizedWalk.linftyConvergence_finiteTilings
assert_no_sorry ParameterizedWalk.linftyConvergence_infiniteTilings
#print axioms ParameterizedWalk.linftyConvergence_infiniteTilings

-- Phase 2: the 108 numbered entries of the revised paper (definitions and notations are checked for `sorry` too).
-- Definition 1.1 (p. 3; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.definition_1_1
#print axioms ParameterizedWalk.Paper.definition_1_1
-- Remark 1.2 (p. 3; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_1_2
#print axioms ParameterizedWalk.Paper.remark_1_2
-- Definition 1.3 (p. 4; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.definition_1_3
#print axioms ParameterizedWalk.Paper.definition_1_3
-- Remark 1.4 (p. 4; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_1_4
#print axioms ParameterizedWalk.Paper.remark_1_4
-- Remark 1.5 (p. 4; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_1_5
#print axioms ParameterizedWalk.Paper.remark_1_5
-- Definition 1.6 (p. 5; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.definition_1_6
#print axioms ParameterizedWalk.Paper.definition_1_6
-- Definition 1.7 (p. 5; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.definition_1_7
#print axioms ParameterizedWalk.Paper.definition_1_7
-- Theorem 1.8 (p. 5; PROVED)
assert_no_sorry ParameterizedWalk.Paper.theorem_1_8
#print axioms ParameterizedWalk.Paper.theorem_1_8
-- Theorem 1.9 (p. 5; PROVED)
assert_no_sorry ParameterizedWalk.Paper.theorem_1_9
#print axioms ParameterizedWalk.Paper.theorem_1_9
-- Remark 1.10 (p. 5; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_1_10
#print axioms ParameterizedWalk.Paper.remark_1_10
-- Theorem 1.11 (p. 6; PROVED)
assert_no_sorry ParameterizedWalk.Paper.theorem_1_11
#print axioms ParameterizedWalk.Paper.theorem_1_11
-- Remark 1.12 (p. 6; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_1_12
#print axioms ParameterizedWalk.Paper.remark_1_12
-- Theorem 1.13 (p. 6; PROVED)
assert_no_sorry ParameterizedWalk.Paper.theorem_1_13
#print axioms ParameterizedWalk.Paper.theorem_1_13
-- Theorem 1.14 (p. 6; PROVED)
assert_no_sorry ParameterizedWalk.Paper.theorem_1_14
#print axioms ParameterizedWalk.Paper.theorem_1_14
-- Proposition 2.1 (p. 7; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_2_1
#print axioms ParameterizedWalk.Paper.proposition_2_1
-- Notation 2.2 (p. 8; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.notation_2_2
#print axioms ParameterizedWalk.Paper.notation_2_2
-- Proposition 2.3 (p. 8; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_2_3
#print axioms ParameterizedWalk.Paper.proposition_2_3
-- Proposition 2.4 (p. 8; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_2_4
#print axioms ParameterizedWalk.Paper.proposition_2_4
-- Proposition 2.5 (p. 8; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_2_5
#print axioms ParameterizedWalk.Paper.proposition_2_5
-- Notation 2.6 (p. 9; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.notation_2_6
#print axioms ParameterizedWalk.Paper.notation_2_6
-- Definition 2.7 (p. 9; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.definition_2_7
#print axioms ParameterizedWalk.Paper.definition_2_7
-- Definition 2.8 (p. 9; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.definition_2_8
#print axioms ParameterizedWalk.Paper.definition_2_8
-- Proposition 2.9 (p. 9; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_2_9
#print axioms ParameterizedWalk.Paper.proposition_2_9
-- Lemma 2.10 (p. 9; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_2_10
#print axioms ParameterizedWalk.Paper.lemma_2_10
-- Definition 2.11 (p. 11; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.definition_2_11
#print axioms ParameterizedWalk.Paper.definition_2_11
-- Notation 2.12 (p. 11; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.notation_2_12
#print axioms ParameterizedWalk.Paper.notation_2_12
-- Notation 2.13 (p. 11; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.notation_2_13
#print axioms ParameterizedWalk.Paper.notation_2_13
-- Lemma 2.14 (p. 11; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_2_14
#print axioms ParameterizedWalk.Paper.lemma_2_14
-- Proposition 2.15 (p. 12; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_2_15
#print axioms ParameterizedWalk.Paper.proposition_2_15
-- Definition 2.16 (p. 12; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.definition_2_16
#print axioms ParameterizedWalk.Paper.definition_2_16
-- Proposition 2.17 (p. 13; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_2_17
#print axioms ParameterizedWalk.Paper.proposition_2_17
-- Lemma 2.18 (p. 13; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_2_18
#print axioms ParameterizedWalk.Paper.lemma_2_18
-- Lemma 2.19 (p. 14; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_2_19
#print axioms ParameterizedWalk.Paper.lemma_2_19
-- Lemma 2.20 (p. 15; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_2_20
#print axioms ParameterizedWalk.Paper.lemma_2_20
-- Lemma 2.21 (p. 15; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_2_21
#print axioms ParameterizedWalk.Paper.lemma_2_21
-- Proposition 3.1 (p. 16; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_3_1
#print axioms ParameterizedWalk.Paper.proposition_3_1
-- Proposition 3.2 (p. 17; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_3_2
#print axioms ParameterizedWalk.Paper.proposition_3_2
-- Lemma 3.3 (p. 19; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_3_3
#print axioms ParameterizedWalk.Paper.lemma_3_3
-- Lemma 3.4 (p. 19; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_3_4
#print axioms ParameterizedWalk.Paper.lemma_3_4
-- Notation 3.5 (p. 20; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.notation_3_5
#print axioms ParameterizedWalk.Paper.notation_3_5
-- Proposition 3.6 (p. 20; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_3_6
#print axioms ParameterizedWalk.Paper.proposition_3_6
-- Corollary 3.7 (p. 21; PROVED)
assert_no_sorry ParameterizedWalk.Paper.corollary_3_7
#print axioms ParameterizedWalk.Paper.corollary_3_7
-- Corollary 3.8 (p. 21; PROVED)
assert_no_sorry ParameterizedWalk.Paper.corollary_3_8
#print axioms ParameterizedWalk.Paper.corollary_3_8
-- Proposition 3.9 (p. 22; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_3_9
#print axioms ParameterizedWalk.Paper.proposition_3_9
-- Proposition 3.10 (p. 22; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_3_10
#print axioms ParameterizedWalk.Paper.proposition_3_10
-- Definition 3.11 (p. 24; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.definition_3_11
#print axioms ParameterizedWalk.Paper.definition_3_11
-- Lemma 3.12 (p. 24; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_3_12
#print axioms ParameterizedWalk.Paper.lemma_3_12
-- Lemma 3.13 (p. 25; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_3_13
#print axioms ParameterizedWalk.Paper.lemma_3_13
-- Proposition 3.14 (p. 25; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_3_14
#print axioms ParameterizedWalk.Paper.proposition_3_14
-- Remark 3.15 (p. 25; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_3_15
#print axioms ParameterizedWalk.Paper.remark_3_15
-- Proposition 4.1 (p. 26; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_4_1
#print axioms ParameterizedWalk.Paper.proposition_4_1
-- Proposition 4.2 (p. 29; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_4_2
#print axioms ParameterizedWalk.Paper.proposition_4_2
-- Remark 4.3 (p. 30; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_4_3
#print axioms ParameterizedWalk.Paper.remark_4_3
-- Lemma 5.1 (p. 30; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_5_1
#print axioms ParameterizedWalk.Paper.lemma_5_1
-- Proposition 5.2 (p. 32; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_5_2
#print axioms ParameterizedWalk.Paper.proposition_5_2
-- Lemma 5.3 (p. 33; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_5_3
#print axioms ParameterizedWalk.Paper.lemma_5_3
-- Theorem 5.4 (p. 33; PROVED)
assert_no_sorry ParameterizedWalk.Paper.theorem_5_4
#print axioms ParameterizedWalk.Paper.theorem_5_4
-- Theorem 5.5 (p. 36; PROVED)
assert_no_sorry ParameterizedWalk.Paper.theorem_5_5
#print axioms ParameterizedWalk.Paper.theorem_5_5
-- Theorem 5.6 (p. 37; PROVED)
assert_no_sorry ParameterizedWalk.Paper.theorem_5_6
#print axioms ParameterizedWalk.Paper.theorem_5_6
-- Remark 5.7 (p. 37; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_5_7
#print axioms ParameterizedWalk.Paper.remark_5_7
-- Remark 6.1 (p. 39; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_6_1
#print axioms ParameterizedWalk.Paper.remark_6_1
-- Proposition 6.2 (p. 39; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_6_2
#print axioms ParameterizedWalk.Paper.proposition_6_2
-- Remark 6.3 (p. 39; PARTIAL)
assert_no_sorry ParameterizedWalk.Paper.remark_6_3
#print axioms ParameterizedWalk.Paper.remark_6_3
-- Remark 6.4 (p. 39; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_6_4
#print axioms ParameterizedWalk.Paper.remark_6_4
-- Proposition 6.5 (p. 40; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_6_5
#print axioms ParameterizedWalk.Paper.proposition_6_5
-- Lemma 6.6 (p. 40; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_6_6
#print axioms ParameterizedWalk.Paper.lemma_6_6
-- Corollary 6.7 (p. 41; PROVED)
assert_no_sorry ParameterizedWalk.Paper.corollary_6_7
#print axioms ParameterizedWalk.Paper.corollary_6_7
-- Lemma 6.8 (p. 41; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_6_8
#print axioms ParameterizedWalk.Paper.lemma_6_8
-- Proposition 6.9 (p. 41; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_6_9
#print axioms ParameterizedWalk.Paper.proposition_6_9
-- Lemma 6.10 (p. 42; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_6_10
#print axioms ParameterizedWalk.Paper.lemma_6_10
-- Corollary 6.11 (p. 42; PROVED)
assert_no_sorry ParameterizedWalk.Paper.corollary_6_11
#print axioms ParameterizedWalk.Paper.corollary_6_11
-- Lemma 6.12 (p. 43; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_6_12
#print axioms ParameterizedWalk.Paper.lemma_6_12
-- Theorem 7.1 (p. 45; PROVED)
assert_no_sorry ParameterizedWalk.Paper.theorem_7_1
#print axioms ParameterizedWalk.Paper.theorem_7_1
-- Lemma 7.2 (p. 46; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_7_2
#print axioms ParameterizedWalk.Paper.lemma_7_2
-- Lemma 7.3 (p. 46; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_7_3
#print axioms ParameterizedWalk.Paper.lemma_7_3
-- Lemma 7.4 (p. 46; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_7_4
#print axioms ParameterizedWalk.Paper.lemma_7_4
-- Remark 7.5 (p. 49; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_7_5
#print axioms ParameterizedWalk.Paper.remark_7_5
-- Proposition 8.1 (p. 50; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_8_1
#print axioms ParameterizedWalk.Paper.proposition_8_1
-- Remark 8.2 (p. 50; PROVED)
assert_no_sorry ParameterizedWalk.Paper.remark_8_2
#print axioms ParameterizedWalk.Paper.remark_8_2
-- Lemma 8.3 (p. 50; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_8_3
#print axioms ParameterizedWalk.Paper.lemma_8_3
-- Lemma 8.4 (p. 51; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_8_4
#print axioms ParameterizedWalk.Paper.lemma_8_4
-- Lemma 8.5 (p. 51; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_8_5
#print axioms ParameterizedWalk.Paper.lemma_8_5
-- Proposition 8.6 (p. 51; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_8_6
#print axioms ParameterizedWalk.Paper.proposition_8_6
-- Lemma 8.7 (p. 52; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_8_7
#print axioms ParameterizedWalk.Paper.lemma_8_7
-- Lemma 8.8 (p. 52; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_8_8
#print axioms ParameterizedWalk.Paper.lemma_8_8
-- Proposition 8.9 (p. 54; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_8_9
#print axioms ParameterizedWalk.Paper.proposition_8_9
-- Proposition 8.10 (p. 54; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_8_10
#print axioms ParameterizedWalk.Paper.proposition_8_10
-- Lemma 9.1 (p. 55; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_1
#print axioms ParameterizedWalk.Paper.lemma_9_1
-- Lemma 9.2 (p. 55; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_2
#print axioms ParameterizedWalk.Paper.lemma_9_2
-- Lemma 9.3 (p. 56; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_3
#print axioms ParameterizedWalk.Paper.lemma_9_3
-- Lemma 9.4 (p. 56; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_4
#print axioms ParameterizedWalk.Paper.lemma_9_4
-- Lemma 9.5 (p. 56; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_5
#print axioms ParameterizedWalk.Paper.lemma_9_5
-- Lemma 9.6 (p. 56; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_6
#print axioms ParameterizedWalk.Paper.lemma_9_6
-- Proposition 9.7 (p. 57; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_9_7
#print axioms ParameterizedWalk.Paper.proposition_9_7
-- Lemma 9.8 (p. 58; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_8
#print axioms ParameterizedWalk.Paper.lemma_9_8
-- Lemma 9.9 (p. 58; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_9
#print axioms ParameterizedWalk.Paper.lemma_9_9
-- Lemma 9.10 (p. 59; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_10
#print axioms ParameterizedWalk.Paper.lemma_9_10
-- Corollary 9.11 (p. 60; PROVED)
assert_no_sorry ParameterizedWalk.Paper.corollary_9_11
#print axioms ParameterizedWalk.Paper.corollary_9_11
-- Corollary 9.12 (p. 60; PROVED)
assert_no_sorry ParameterizedWalk.Paper.corollary_9_12
#print axioms ParameterizedWalk.Paper.corollary_9_12
-- Corollary 9.13 (p. 60; PROVED)
assert_no_sorry ParameterizedWalk.Paper.corollary_9_13
#print axioms ParameterizedWalk.Paper.corollary_9_13
-- Lemma 9.14 (p. 60; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_14
#print axioms ParameterizedWalk.Paper.lemma_9_14
-- Lemma 9.15 (p. 61; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_15
#print axioms ParameterizedWalk.Paper.lemma_9_15
-- Lemma 9.16 (p. 62; PROVED)
assert_no_sorry ParameterizedWalk.Paper.lemma_9_16
#print axioms ParameterizedWalk.Paper.lemma_9_16
-- Notation 9.17 (p. 62; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.notation_9_17
#print axioms ParameterizedWalk.Paper.notation_9_17
-- Notation 9.18 (p. 62; DEFINED)
assert_no_sorry ParameterizedWalk.Paper.notation_9_18
#print axioms ParameterizedWalk.Paper.notation_9_18
-- Proposition 9.19 (p. 62; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_9_19
#print axioms ParameterizedWalk.Paper.proposition_9_19
-- Proposition 9.20 (p. 62; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_9_20
#print axioms ParameterizedWalk.Paper.proposition_9_20
-- Proposition 9.21 (p. 63; PROVED)
assert_no_sorry ParameterizedWalk.Paper.proposition_9_21
#print axioms ParameterizedWalk.Paper.proposition_9_21

-- Remark 6.3, claim (i): stated as a proposition and not proved. Its equivalence with a deterministic statement about
-- energy minimisers is proved.
#check @ParameterizedWalk.Paper.remark_6_3_claim_i_target
assert_no_sorry ParameterizedWalk.Paper.remark_6_3_claim_i_target_iff_deterministic
#print axioms ParameterizedWalk.Paper.remark_6_3_claim_i_target_iff_deterministic

/-! Every declaration of the included project modules reaches only the three standard axioms. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let included : List Name := [`ParameterizedWalk, `ParameterizedWalkGMC, `GMCTilings, `LBMHigherDim, `BouRabeeGwynne,
    `ReflectedWalk, `HigherDimLQGMetric, `HigherDimLFPP, `LQGMetric, `QuantumZipper, `LQGDimension, `GaussianLQG]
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
  logInfo m!"PARAMETERIZED_WALK_AUDIT declarations={roots.size}; reachable={seen.size}; axioms={axioms.toList}"
