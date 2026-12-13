import HigherDimLQGMetric.Frozen.NormLGFLaw
import HigherDimLQGMetric.Frozen.AddConst
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Frozen definition: `LocalMeasureNonexistence.hatHLaw`

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, p. 1, §1 (`.txt` l. 20–33): the unit-log whole-space
log-correlated Gaussian field modulo additive constants, covariance (1); "use the actual representative `H` constructed in
Section 2, or `Ĥ = H + C`, where `C` is an independent standard normal variable"; Definition 1.1 (l. 35–41) uses `Ĥ`.

Representative (convention C1 of `planning/reports/ST-LM.md`): `H` is the whole-space LGF normalized by `h_1(0) = 0`
(`HigherDimLQGMetric.normLGFLaw d`, whose existence and uniqueness for `d ≥ 2` is the sealed
`HigherDimLQGMetric.normLGFLaw_spec`; `IsWholeSpaceLGF` is exactly LM (1)). Adding an independent `C ~ N(0,1)` makes the local
law class independent of the representative: for every whole-space LGF `H'` (any, possibly random and dependent, additive
constant) and every independent `C ~ N(0,1)`, `Law(H' + C) ∼ Law(Ĥ)` on `𝒟'(ℝ^d)` (report §4, C1); in particular for LM's
`H` of §2. This is the frozen theorem anchor `LocalMeasureNonexistence.repIndep` (`Frozen/RepIndep.lean`), not an assumption.
The binder `2 ≤ d` (AUD-STLM-1 D1) restricts the carrier to LM's dimensions, where `normLGFLaw d` is the unique law
(`normLGFLaw_spec`): no fallback value is reachable.

Whole-file definition anchor (manifest `LocalMeasureNonexistence/Frozen/frozen-anchors.json`; drafted by ST-LM; statement
audits AUD-STLM-1, AUD-STLM-2, AUD-STLM-3, AUD-STLM-4, `planning/audits/`). State: definition anchor (no proof hole);
author approval and freeze recorded in `planning/RULINGS.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace LocalMeasureNonexistence

open MeasureTheory
open HigherDimLQGMetric

/-- **The law of `Ĥ = H + C`** (LM §1, l. 29–33): the pushforward of `Law(H) ⊗ N(0,1)` under `(h, c) ↦ h + c`, where
`Law(H) = normLGFLaw d` is the whole-space LGF of covariance LM (1) normalized by `h_1(0) = 0` and `C ~ N(0,1)` is independent
of `H`. A probability measure on `𝒟'(ℝ^d)` for every `d ≥ 2` (`normLGFLaw_spec`, `measurable_addConst`). -/
def hatHLaw (d : ℕ) (_hd : 2 ≤ d) : Measure (DistRd d) :=
  ((normLGFLaw d).prod (ProbabilityTheory.gaussianReal 0 1)).map fun p => addConst p.1 p.2

end LocalMeasureNonexistence
