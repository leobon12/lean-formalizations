-- FROZEN_ANCHOR_PREFIX_BEGIN
import MinkowskiContent.Frozen.CoverNum
import MinkowskiContent.Frozen.OpenCoverNum
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsWholeSpaceLGF
import HigherDimLQGMetric.Frozen.AddFun
import LBMHigherDim.Frozen.GmcAddFun
import MinkowskiContent.Assembly.Theorem11

/-!
# Frozen theorem: `theorem11`

Anchor of the statement surface of the Minkowski-content formalization (manifest
`MinkowskiContent/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` K1, K3).
Source: `source/minkowski-content-2026-11-24.pdf` ([MC], cited by line of the text extraction `.txt`):
[MC] Theorem 1.1 (l. 28–44) with the metric assumptions of §2 (l. 119–142) and the measure convention (l. 50–65), restricted to
0 < γ < √(2d) (ruling K1): for every d ≥ 2 and every strong exponential metric at (ξ, Q = d/γ + γ/2) — every ξ > 0, as the paper
assumes only the axioms — there is a deterministic constant c ∈ (0, ∞) such that for every whole-space LGF h, almost surely,
simultaneously for every continuous perturbation f (possibly depending on the field) and every bounded Borel set A (possibly
depending on the field) with µ_{h+f}(∂A) = 0: ε^Δ N_ε(A; D_{h+f}) → c µ_{h+f}(A) as ε ↓ 0 through all positive radii (Δ = γ/ξ), for
closed balls and for open balls. The measure is µ_{h+f} = e^{γf}·`canonGMC γ h` (LBMHigherDim's `gmcAddFun`), a fixed positive
normalization of the subcritical GMC (l. 34–35: "an arbitrary fixed deterministic positive normalization gives the same theorem
after adjusting c_{d,γ}").

State `DRAFT_SORRY`: the body is exactly `by sorry` until it is sealed as `by exact MinkowskiContent.theorem11_impl`
(provider `MinkowskiContent.Assembly.Theorem11`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **Theorem 1.1** (subcritical case, every `d ≥ 2`): almost sure Minkowski content. -/
theorem theorem11 :
    ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsWholeSpaceLGF h P →
      ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
        LBMHigherDim.gmcAddFun γ (h ω) f (frontier A) = 0 →
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (coverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) ∧
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (openCoverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MinkowskiContent.theorem11_impl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MinkowskiContent
-- FROZEN_ANCHOR_SUFFIX_END
