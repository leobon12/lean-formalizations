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
import SmallParameterAllDim.Frozen.F.Defs.IsFaceMedianOne
import SmallParameterAllDim.Frozen.F.Defs.IsParam
import SmallParameterAllDim.Frozen.F.Defs.QFace
import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import SmallParameterAllDim.F.Assembly.Cor82Lp
import SmallParameterAllDim.F.Spatial.FirstOrderSup
import SmallParameterAllDim.F.SegPairing.SupMoment

/-!
# Provider of `SmallParameterAllDim.corollary82_lp` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Cor82Lp` (`SmallParameterAllDim/Frozen/F/Cor82Lp.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.corollary82_lp`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).
-/

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **F Corollary 8.2 in `Lp`** (F p. 20). For `d ≥ 2` and `1 ≤ p < ∞`, `(E_h(0, e₁) - 1)/γ - (H_d - q_d)/d → 0` in `Lp`
as `γ ↓ 0`, uniformly over the opposite-face-normalized strong assignments `E` at the parameters of `γ`. -/
theorem _root_.SmallParameterAllDim.Provider.F.corollary82_lp :
    ∀ d : ℕ, 2 ≤ d →
    ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ ε : ℝ, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ →
      ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → IsFaceMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - (segPairing (h ω) 0 (e₁ d) - qFace d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - (segPairing (h ω) 0 (e₁ d) - qFace d) / d)
          p P ≤ ENNReal.ofReal ε :=
  corollary82_lp_of_inputs (fun d hd => F.firstOrder_sup_Lp hd) (fun d hd => F.pairHolder_moment d hd)

end SmallParameterAllDim
