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
import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import SmallParameterAllDim.F.Assembly.Thm11Lp
import SmallParameterAllDim.G.Remainder.Energy
import SmallParameterAllDim.G.Remainder.GoodEvent

/-!
# Provider of `SmallParameterAllDim.theorem11_lp` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Thm11Lp` (`SmallParameterAllDim/Frozen/F/Thm11Lp.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.theorem11_lp`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).
-/

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **F Theorem 1.1 in `Lp`** (F p. 3, (1.8) and (1.10)). For `d ≥ 2`, write `X_γ = (E_h(0, e₁) - 1)/γ` for a strong
assignment `E` at `(ξ, Q_d(ξ))`, `Q_d(ξ) = d/γ + γ/2`, normalized by `med E_h(0, e₁) = 1`.
(`Q_d(ξ) = d/γ + γ/2` means `IsParam d γ ξ`.)
* (1.8) For every `1 ≤ p < ∞`, `X_γ - H_d/d ∈ Lp` and `‖X_γ - H_d/d‖_p → 0` as `γ ↓ 0`, uniformly over the
  admissible `E` and probability spaces.
* (1.10) For every `1 ≤ p < ∞` and `0 < r < 1/24` there are deterministic `C`, `γ₀ > 0` with
  `‖X_γ - H_d/d‖_p ≤ C γ^r` for `0 < γ ≤ γ₀`. -/
theorem _root_.SmallParameterAllDim.Provider.F.theorem11_lp :
    ∀ d : ℕ, 2 ≤ d →
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ ε : ℝ, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ →
      ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → IsLowerMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ≤
          ENNReal.ofReal ε) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ r : ℝ, 0 < r → r < 1 / 24 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ →
      ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E → IsLowerMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        MemLp (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ∧
        eLpNorm (fun ω => ((E (h ω)).1 (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d) p P ≤
          ENNReal.ofReal (C * γ ^ r)) :=
  theorem11_lp_of_remainderLq
    (fun d hd => G.remainder_Lq hd (G.euclid_good_event hd) (G.maxDev_moment_uniform hd))

end SmallParameterAllDim
