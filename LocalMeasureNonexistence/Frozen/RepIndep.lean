-- FROZEN_ANCHOR_PREFIX_BEGIN
import LocalMeasureNonexistence.Frozen.HatHLaw
import HigherDimLQGMetric.Frozen.IsWholeSpaceLGF
import Mathlib.Probability.Independence.Basic
import LocalMeasureNonexistence.Frozen.Provider.RepIndep

/-!
# Frozen theorem: `LocalMeasureNonexistence.repIndep`

Anchor of the statement surface of the local-measure nonexistence formalization (manifest
`LocalMeasureNonexistence/Frozen/frozen-anchors.json`; ruling LM1 of `planning/RULINGS.md`; drafted by ST-LM at the
orchestrator's request after the statement audits AUD-STLM-1 (D2: "freeze REP-INDEP as a theorem anchor in the same landing as
`hatHLaw`") and AUD-STLM-2 (N1), `planning/audits/`). Provider: `LocalMeasureNonexistence.Frozen.Provider.RepIndep` (reserved
export `LocalMeasureNonexistence.Provider.repIndep`).

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, p. 1, §1 (`.txt` l. 20–33): the reference field of
Definition 1.1 is `Ĥ = H + C` with "the actual representative `H` constructed in Section 2" (which depends on an arbitrary
`ϕ`, l. 101) and `C` an independent standard normal. `hatHLaw d hd` uses instead the representative normalized by
`h_1(0) = 0` (convention C1 of `planning/reports/ST-LM.md`). This anchor states that the choice is immaterial, globally on
`𝒟'(ℝ^d)` (hence on every restriction, by `Measure.AbsolutelyContinuous.map` along the measurable `restrictTo V`): for every
whole-space log-correlated field with LM's normalization (1) (`IsWholeSpaceLGF`: centered Gaussian pairings with mean-zero test
functions, covariance `∫∫ φ(x) log(1/|x−y|) ψ(y)`; any additive constant, possibly random and dependent, any pinning — in
particular LM's §2 field `H = X + Y`, by LM (9)) and every independent standard normal `C`, `Law(H + C)` and `hatHLaw d hd`
are mutually absolutely continuous. Consumers: LM Definition 1.1 read with LM's own `Ĥ`, Lemma 2.1(iii), admissibility of
`Φ_{ω,c}` on `D∗` (§4).

State `DRAFT_SORRY`: the body is exactly `by sorry` (statement audits AUD-STLM-3, AUD-STLM-4; author approval and freeze
recorded in `planning/RULINGS.md`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

namespace LocalMeasureNonexistence

open HigherDimLQGMetric

/-- **Representative independence of `Ĥ`** (LM §1, l. 30–33; REP-INDEP). For `d ≥ 2`, every whole-space log-correlated
field `H` with covariance LM (1) on mean-zero test functions (any additive constant) and every standard normal `C`
independent of `H`: `Law(H + C) ≪ hatHLaw d hd` and `hatHLaw d hd ≪ Law(H + C)` on `𝒟'(ℝ^d)`. -/
theorem repIndep (d : ℕ) (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → DistRd d) (C : Ω → ℝ) (hH : IsWholeSpaceLGF H P) (hC : Measurable C)
    (hClaw : P.map C = ProbabilityTheory.gaussianReal 0 1) (hind : ProbabilityTheory.IndepFun H C P) :
    P.map (fun ω => addConst (H ω) (C ω)) ≪ hatHLaw d hd ∧
      hatHLaw d hd ≪ P.map (fun ω => addConst (H ω) (C ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LocalMeasureNonexistence.Provider.repIndep
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LocalMeasureNonexistence
-- FROZEN_ANCHOR_SUFFIX_END
