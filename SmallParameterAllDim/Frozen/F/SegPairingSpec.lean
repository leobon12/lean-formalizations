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
import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing
import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import SmallParameterAllDim.Frozen.Provider.F.SegPairingSpec

/-!
# Frozen anchor `SmallParameterAllDim.segPairing_spec` (packet FREEZE-FG)

F: source/first-order-every-dimension-2026-10-26.pdf, F Lemma 2.1 (p. 5); F p. 2 (companion, AUD-F1 F2, AUD-F2 4).

State DRAFT_SORRY (author approval by delegation, ruling D15 of `planning/RULINGS.md`). The statement
(docstring and declaration up to `:=`) is the approved text of `planning/drafts/ST-F-R/SegPairingSpec.lean`, byte for byte; only
the imports and the FROZEN_ANCHOR markers are new. Text changes listed by the rulings: none. The body between
the proof markers is exactly `by sorry`; a proof already found is kept in `planning/drafts/FREEZE-FG/proofs/`.
Quarantine: no module except this file may import this module, and none except this file and the provider may
import the provider, until the anchor is sealed.
Seal: prove the exact statement as `SmallParameterAllDim.Provider.F.segPairing_spec` in the provider module
`SmallParameterAllDim.Frozen.Provider.F.SegPairingSpec` (never importing this module); then replace only the body by
`by exact SmallParameterAllDim.Provider.F.segPairing_spec`.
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
/-- **The segment pairing is F's continuous version** (F Lemma 2.1, p. 5; F p. 2). For `d ≥ 2`, on every pinned LGF:
almost surely, `(x, y) ↦ L_h(x, y)` is continuous and the mollified segment pairings converge to `segPairing` at
every pair of distinct endpoints; and for each pair of distinct endpoints the convergence also holds in `L²`. -/
theorem segPairing_spec :
    ∀ d : ℕ, 2 ≤ d →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsNormalizedLGF h P →
      (∀ᵐ ω ∂P, Continuous (fun p : Rd d × Rd d => segLenPairing (h ω) p.1 p.2) ∧
        ∀ x y : Rd d, x ≠ y →
          Tendsto (fun n : ℕ => ∫ z, h ω (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure x y)) atTop
            (𝓝 (segPairing (h ω) x y))) ∧
      ∀ x y : Rd d, x ≠ y →
        Tendsto (fun n : ℕ => eLpNorm (fun ω => (∫ z, h ω (bumpTest n z)
            ∂(HigherDimLFPP.Upper.segMeasure x y)) - segPairing (h ω) x y) 2 P) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SmallParameterAllDim.Provider.F.segPairing_spec
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SmallParameterAllDim
-- FROZEN_ANCHOR_SUFFIX_END
