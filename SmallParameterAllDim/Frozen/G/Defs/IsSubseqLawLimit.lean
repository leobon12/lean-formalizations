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

/-!
# Frozen definition `SmallParameterAllDim.STG.IsSubseqLawLimit` (packet FREEZE-FG)

G: source/transverse-geodesics-every-dimension-2026-10-26.pdf, G (1.10) p. 4 l. 170; (1.14) l. 200 (weak subsequential limits).

Whole-file definition anchor (state SEALED in `SmallParameterAllDim/Frozen/frozen-anchors.json`; author approval
by delegation, ruling D16 of `planning/RULINGS.md`). The declaration (docstring and body) is the approved text
of `planning/drafts/ST-G-R/Defs.lean`, byte for byte; only the imports are new. Text changes listed by the
rulings: none. Any byte change of this file fails the frozen-anchor guard
(`planning/tools/check_frozen_anchors_sp.py`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- `ν` is a **weak subsequential limit** of the laws of `Y_ξ` as `ξ ↓ 0` — G (1.10) (p. 4, l. 170) and (1.14) (l. 200):
for some positive sequence `ξ_n → 0`, `E g(Y_{ξ_n}) → ∫ g dν` for every bounded continuous `g`. This is convergence in
law (Mathlib's topology of `ProbabilityMeasure`, `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`), stated
without packaging `P.map (Y ξ)` as a `ProbabilityMeasure` (that needs a measurability proof in the statement). -/
def IsSubseqLawLimit {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    (P : Measure Ω) (Y : ℝ → Ω → E) (ν : Measure E) : Prop :=
  ∃ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) ∧ Tendsto ξs atTop (𝓝 0) ∧
    ∀ g : BoundedContinuousFunction E ℝ,
      Tendsto (fun n => ∫ ω, g (Y (ξs n) ω) ∂P) atTop (𝓝 (∫ x, g x ∂ν))

end SmallParameterAllDim.STG
