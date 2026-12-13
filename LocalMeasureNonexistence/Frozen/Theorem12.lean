-- FROZEN_ANCHOR_PREFIX_BEGIN
import LocalMeasureNonexistence.Frozen.Domain
import LocalMeasureNonexistence.Frozen.Admissible
import HigherDimLQGMetric.Field.Affine
import LocalMeasureNonexistence.Frozen.Provider.Theorem12

/-!
# Frozen theorem: `LocalMeasureNonexistence.theorem12`

Anchor of the statement surface of the local-measure nonexistence formalization (manifest
`LocalMeasureNonexistence/Frozen/frozen-anchors.json`; ruling LM1 of `planning/RULINGS.md`; drafted by ST-LM; statement audits
AUD-STLM-1 (FAIL on D1/D2, both addressed in this revision) and AUD-STLM-2 (PASS WITH NOTES), `planning/audits/`). Provider:
`LocalMeasureNonexistence.Frozen.Provider.Theorem12` (reserved export `LocalMeasureNonexistence.Provider.theorem12`).

LM: `source/higher-dimensional-local-measure-nonexistence.pdf` (sha256 in `source/SHA256SUMS`), p. 2, Theorem 1.2
(`.txt` l. 50–84), with Definition 1.1 (l. 35–41; `IsAdmissible`) and the domains of l. 51, 307 (`Domain`): every `d ≥ 2`,
`0 < Q < √(2d)`; locality (2), covariance (3), the dichotomy (a)/(b) with the same alternative for all admissible fields and
all domains, and the corollary "no nonzero, locally finite assignment" (l. 84), kept in this one declaration (no split without
author approval). The reference field of `IsAdmissible` is `hatHLaw` (representative convention C1; its faithfulness is the
frozen anchor `LocalMeasureNonexistence.repIndep`). Line-by-line correspondence (§3) and conventions C1–C11 (§4):
`planning/reports/ST-LM.md`.

State `DRAFT_SORRY`: the body is exactly `by sorry` (statement audits AUD-STLM-1–4; author approval and freeze recorded in
`planning/RULINGS.md`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LocalMeasureNonexistence

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **LM Theorem 1.2** (`d ≥ 2`, `0 < Q < √(2d)`). For each domain `U ⊆ ℝ^d` let `m U : 𝒟'(U) → {Borel measures on U}`
be measurable (cylinder σ-algebra on `𝒟'(U)`, evaluation σ-algebra `µ ↦ µ(A)` on measures; values `∞` and non-σ-finite
measures allowed). Suppose that for every admissible random distribution `h` on a domain `U` (Definition 1.1):
* (2) **locality**: for every deterministic subdomain `V ⊆ U`, almost surely `m^U_h|_V = m^V_{h|_V}`;
* (3) **covariance**: for every deterministic `f(x) = a + r x` with `r > 0` and `f(Ũ) ⊆ U`, almost surely
  `m^Ũ_{h∘f + Q log r}(A) = m^U_h(f(A))` for every Borel `A ⊆ Ũ` (`h∘f = distAffine` restricted to `Ũ`).

Then exactly one of (a) `m^U_h = 0` a.s. for every admissible `h` on every domain `U`, and (b) a.s. `m^U_h(O) = ∞` for every
nonempty open `O ⊆ U`, for every admissible `h` on every domain `U`, holds. In particular (second conjunct), an assignment
which is a.s. locally finite for every admissible field on every domain is the zero alternative (a). -/
theorem theorem12 (d : ℕ) (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    (m : (U : Domain d) → DistOn U.1 → Measure U.1)
    (hm : ∀ U : Domain d, Measurable (m U))
    (hloc : ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ (V : Domain d) (hVU : V.1 ≤ U.1), ∀ᵐ ω ∂P, ∀ A : Set V.1, MeasurableSet A →
        m U (h ω) ((fun x : V.1 => (⟨x.1, hVU x.2⟩ : U.1)) '' A) =
          m V (restrictOn hVU (h ω)) A)
    (hcov : ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ (Ũ : Domain d) (a : Rd d) (r : ℝ) (hr : 0 < r) (hf : ∀ x ∈ Ũ.1, r • x + a ∈ U.1),
      ∀ᵐ ω ∂P, ∀ A : Set Ũ.1, MeasurableSet A →
        m Ũ (restrictOn (V := Ũ.1) (U := preOpens r a U.1) hf (distAffine hr.ne' a (h ω)) +
            Distribution.ofFun Ũ.1 (fun _ => Q * Real.log r) volume ⊤) A =
          m U (h ω) ((fun x : Ũ.1 => (⟨r • x.1 + a, hf x.1 x.2⟩ : U.1)) '' A)) :
    Xor
      (∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h → ∀ᵐ ω ∂P, m U (h ω) = 0)
      (∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
          ∀ᵐ ω ∂P, ∀ O : Set U.1, IsOpen O → O.Nonempty → m U (h ω) O = ∞) ∧
    ((∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
          ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (m U (h ω))) →
      ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h → ∀ᵐ ω ∂P, m U (h ω) = 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LocalMeasureNonexistence.Provider.theorem12
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LocalMeasureNonexistence
-- FROZEN_ANCHOR_SUFFIX_END
