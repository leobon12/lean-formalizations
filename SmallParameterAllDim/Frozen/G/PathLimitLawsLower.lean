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
import SmallParameterAllDim.Frozen.G.Defs.IsSubseqLawLimit
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath
import SmallParameterAllDim.Frozen.Provider.G.PathLimitLawsLower

/-!
# Frozen anchor `SmallParameterAllDim.STG.path_limit_laws_lower` (packet FREEZE-FG)

G: source/transverse-geodesics-every-dimension-2026-10-26.pdf, Theorem C (1.14) and the sentences after it (p. 4, txt l. 200–205); proof p. 31 l. 1657–1672.

State DRAFT_SORRY (author approval by delegation, ruling D16 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-G-R/PathLimitLawsLower.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.G.path_limit_laws_lower` in the provider module
`SmallParameterAllDim.Frozen.Provider.G.PathLimitLawsLower` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.G.path_limit_laws_lower`.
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
/-- **(1.14)** and the tail lower bound of every subsequential path limit. -/
theorem path_limit_laws_lower :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ →
      IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ →
      (∀ a ∈ Ioc (0 : ℝ) 1, μ {x | ‖x‖ ≤ a} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      ∀ A : ℝ, 1 ≤ A → ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ μ {x | A < ‖x‖} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.G.path_limit_laws_lower
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim.STG
-- FROZEN_ANCHOR_SUFFIX_END
