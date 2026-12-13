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
import SmallParameterAllDim.F.SegPairing

/-!
# Provider of `SmallParameterAllDim.segPairing_spec` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.SegPairingSpec` (`SmallParameterAllDim/Frozen/F/SegPairingSpec.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.segPairing_spec`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-2 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`)
byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.F.segPairing_spec` (written
`_root_.…` inside the anchor's own namespace). Proof: `exact SmallParameterAllDim.F.segPairing_spec` (landed module `SmallParameterAllDim.F.SegPairing`,
packet PG-SP, which states the same text). Imports: the anchor's own library and frozen-definition imports, plus the
landed module; no theorem anchor and no other provider.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **The segment pairing is F's continuous version** (F Lemma 2.1, p. 5; F p. 2). For `d ≥ 2`, on every pinned LGF:
almost surely, `(x, y) ↦ L_h(x, y)` is continuous and the mollified segment pairings converge to `segPairing` at
every pair of distinct endpoints; and for each pair of distinct endpoints the convergence also holds in `L²`. -/
theorem _root_.SmallParameterAllDim.Provider.F.segPairing_spec :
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
by exact SmallParameterAllDim.F.segPairing_spec

end SmallParameterAllDim
