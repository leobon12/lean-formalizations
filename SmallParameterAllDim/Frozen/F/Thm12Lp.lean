import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Frozen.NormLGFLaw
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Frozen.BumpTest
import HigherDimLQGMetric.Frozen.UnitSphereProb
import HigherDimLQGContinuity.Frozen.SupDistLU
import HigherDimLQGContinuity.Frozen.IsMedianOne
import HigherDimLQGContinuity.Frozen.EuclidDistC
import HigherDimLFPP.Frozen.E1
import HigherDimLFPP.Upper.PolygonMeasure
import LQGMetric.Statement.LFPP
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.Real
import LQGMetric.Statement.Dimension
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing
import SmallParameterAllDim.Frozen.Provider.F.Thm12Lp

/-!
# Frozen anchor `SmallParameterAllDim.theorem12_lp` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F p. 4, Theorem 1.2, second sentence.

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/Thm12Lp.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.theorem12_lp` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.Thm12Lp` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.theorem12_lp`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **F Theorem 1.2 in `Lp`** (F p. 4). For every compact `K ⊂ ℝ²` and `1 ≤ p < ∞` there are `C`, `γ₀ > 0` such that
for `0 < γ ≤ γ₀` the supremum `S_γ = sup_{x,y ∈ K} |(D^γ_h(x, y) - |x - y|)/γ - L_h(x, y)/2|` (in `[0, ∞]`) is
a.e.-measurable and `‖S_γ‖_p ≤ C γ^{1/512}`. -/
theorem theorem12_lp :
    ∀ K : Set (Rd 2), IsCompact K → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioc (0 : ℝ) γ₀,
      ∀ ξ : ℝ, IsParam 2 γ ξ →
      ∀ E : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (((2 : ℕ) : ℝ) / γ + γ / 2) E → IsLowerMedianOne 2 E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd 2), IsNormalizedLGF h P →
        AEMeasurable (fun ω => ⨆ x ∈ K, ⨆ y ∈ K,
          ‖((E (h ω)).1 (x, y) - dist x y) / γ - segLenPairing (h ω) x y / 2‖ₑ) P ∧
        eLpNorm (fun ω => ⨆ x ∈ K, ⨆ y ∈ K,
          ‖((E (h ω)).1 (x, y) - dist x y) / γ - segLenPairing (h ω) x y / 2‖ₑ) p P ≤
          ENNReal.ofReal (C * γ ^ (1 / 512 : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.theorem12_lp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
