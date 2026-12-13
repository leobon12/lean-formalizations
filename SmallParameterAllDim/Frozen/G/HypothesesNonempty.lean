import HigherDimLFPP.Frozen.E1
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Select.GeodRel
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.LiminfLimsup
import SmallParameterAllDim.Frozen.Provider.G.HypothesesNonempty

/-!
# Frozen anchor `SmallParameterAllDim.STG.hypotheses_nonempty` (packet FREEZE-FG)

G: source/transverse-geodesics-every-dimension-2026-10-26.pdf, p. 2 l. 54-66, p. 3 l. 142-144 (non-vacuity).

State DRAFT_SORRY (author approval by delegation, ruling D16 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-G-R/HypothesesNonempty.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.G.hypotheses_nonempty` in the provider module
`SmallParameterAllDim.Frozen.Provider.G.HypothesesNonempty` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.G.hypotheses_nonempty`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- Non-vacuity of the whole hypothesis chain (family, field, geodesic family), every `d ≥ 2`. -/
theorem hypotheses_nonempty :
    ∀ (d : ℕ), 2 ≤ d → ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∃ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : Ω → DistRd d), IsNormalizedLGF h P ∧
        ∃ η : ℝ → Ω → C(unitInterval, Rd d), (∀ ξ, Measurable (η ξ)) ∧
          ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.G.hypotheses_nonempty
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim.STG
-- FROZEN_ANCHOR_SUFFIX_END
