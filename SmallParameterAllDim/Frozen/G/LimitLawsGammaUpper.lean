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
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import SmallParameterAllDim.Frozen.Provider.G.LimitLawsGammaUpper

/-!
# Frozen anchor `SmallParameterAllDim.STG.limit_laws_gamma_upper` (packet FREEZE-FG)

G: source/transverse-geodesics-every-dimension-2026-10-26.pdf, (1.10) in the γ-parameterization: Theorem A, l. 176–177 ("For a family with the usual γ-parameterization, (1.5) gives precisely the same conclusions with M_γ/γ^{2/3}"), with the γ-parameterization of p. 3 l. 128–137 (D^γ = D^{ξ_γ}, γ_{ξ_γ} = γ).

State DRAFT_SORRY (author approval by delegation, ruling D16 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-G-R/LimitLawsGammaUpper.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.G.limit_laws_gamma_upper` in the provider module
`SmallParameterAllDim.Frozen.Provider.G.LimitLawsGammaUpper` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.G.limit_laws_gamma_upper`.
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
/-- **(1.10), tail upper bound, γ-parameterization.** -/
theorem limit_laws_gamma_upper :
    ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      IsSubseqLawLimit P (fun γ ω => maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)) ν →
      ∀ A : ℝ, 1 ≤ A → ν (Ioi A) ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.G.limit_laws_gamma_upper
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim.STG
-- FROZEN_ANCHOR_SUFFIX_END
