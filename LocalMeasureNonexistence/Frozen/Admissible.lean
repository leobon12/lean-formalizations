import LocalMeasureNonexistence.Frozen.HatHLaw
import HigherDimLQGMetric.Field.Basic

/-!
# Frozen definition: `LocalMeasureNonexistence.IsAdmissible`

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, p. 1, Definition 1.1 (`.txt` l. 35–41): "A random
distribution `h` on a domain `U ⊆ ℝ^d` is admissible if each point of `U` has a deterministic relatively compact open
neighborhood `V ⊂ U` on which `Law(h|_V) ≪ Law(Ĥ|_V)`. The neighborhood may depend on the law of `h`, but not on its
realization."

Literal transcription (conventions C1–C5 and C11 of `planning/reports/ST-LM.md`, §4): a random distribution is a measurable map
`h : Ω → 𝒟'(U)` (cylinder σ-algebra `HigherDimLQGMetric.DistOn.measurableSpace`); "relatively compact in `U`" is
`closure V` compact and contained in `U`; `h|_V` is `HigherDimLQGMetric.restrictOn` and `Ĥ|_V` is `restrictTo V` of
`Ĥ ~ hatHLaw d hd`. The binder `hd : 2 ≤ d` (AUD-STLM-1 D1) is LM's standing dimension range. The probability of `P` is
required at the use sites (`[IsProbabilityMeasure P]`), as for `HigherDimLQGMetric.IsWholeSpaceLGF`. The carrier is every
open `U` (the same formula); LM and `theorem12` use it for domains.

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
open HigherDimLFPP (Rd)

/-- **Admissible random distributions** (LM Definition 1.1; `d ≥ 2`): `h : Ω → 𝒟'(U)` is measurable, and every `x ∈ U` has a
deterministic open neighborhood `V ⊆ U`, relatively compact in `U` (`closure V` compact and `⊆ U`), with
`Law(h|_V) ≪ Law(Ĥ|_V)`. -/
def IsAdmissible {d : ℕ} (hd : 2 ≤ d) (U : TopologicalSpace.Opens (Rd d)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → DistOn U) : Prop :=
  Measurable h ∧
    ∀ x ∈ U, ∃ (V : TopologicalSpace.Opens (Rd d)) (hVU : V ≤ U), x ∈ V ∧
      IsCompact (closure (V : Set (Rd d))) ∧ closure (V : Set (Rd d)) ⊆ U ∧
      P.map (fun ω => restrictOn hVU (h ω)) ≪ (hatHLaw d hd).map (restrictTo V)

end LocalMeasureNonexistence
