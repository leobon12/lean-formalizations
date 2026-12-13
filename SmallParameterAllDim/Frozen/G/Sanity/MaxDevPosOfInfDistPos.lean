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
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import SmallParameterAllDim.Frozen.Provider.G.Sanity.MaxDevPosOfInfDistPos

/-!
# Frozen anchor `SmallParameterAllDim.STG.maxDev_pos_of_infDist_pos` (packet FREEZE-FG)

G: source/transverse-geodesics-every-dimension-2026-10-26.pdf, sanity lemma for the vocabulary of ST-G-R/Defs.lean.

State DRAFT_SORRY (author approval by delegation, ruling D16 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-G-R/Defs.lean (sanity lemmas)`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.G.maxDev_pos_of_infDist_pos` in the provider module
`SmallParameterAllDim.Frozen.Provider.G.Sanity.MaxDevPosOfInfDistPos` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.G.maxDev_pos_of_infDist_pos`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- A path off the segment has positive height: `maxDev` detects a displaced point (here, any path through a point at
positive distance from `[0, e₁]`). -/
theorem maxDev_pos_of_infDist_pos (d : ℕ) (η : C(unitInterval, Rd d)) (t : unitInterval)
    (ht : 0 < Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))) : 0 < maxDev d η :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.G.maxDev_pos_of_infDist_pos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim.STG
-- FROZEN_ANCHOR_SUFFIX_END
