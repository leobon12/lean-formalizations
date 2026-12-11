import MinkowskiContent.Frozen.CoverNum
import MinkowskiContent.Frozen.OpenCoverNum
import MinkowskiContent.Final.Chain
import MinkowskiContent.CoarseOcc.BOcc
import MinkowskiContent.Prop92.Unconditional
import MinkowskiContent.Positivity.Main

/-!
# Provider of `MinkowskiContent.theorem11`

Imported only by the anchor `MinkowskiContent/Frozen/Theorem11.lean`. Proves `MinkowskiContent.theorem11_impl`, with exactly the
anchor's statement, by the final chain `MinkowskiContent.Final.theorem11_of_three` (packet ASM-1: MA-6's cube assembly → A13.10 →
MA-8's transfer, with MC-7's GMC identification) applied to its three inputs, all proved:
* B-OCC (Theorem 12.1): `MinkowskiContent.CoarseOcc.bOccStatement_holds` (packet MC-6);
* B-TOLL (Proposition 9.2′ and (9.8)): `MinkowskiContent.Prop92.hToll` (packets MB-3, MB-4);
* strict positivity `0 < c_{ρ₀}` (A13.8): `MinkowskiContent.Positivity.hPos` (packet MA-7).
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
theorem theorem11_impl :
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
  Final.theorem11_of_three (fun d _ γ _ _ _ => CoarseOcc.bOccStatement_holds d γ _ _ _) Prop92.hToll
    MinkowskiContent.Positivity.hPos

end MinkowskiContent
