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
import SmallParameterAllDim.F.Assembly.Thm12Lp
import SmallParameterAllDim.F.Spatial.FirstOrderSup
import SmallParameterAllDim.F.Spatial.Prop51
import SmallParameterAllDim.F.Spatial.Exponent
import SmallParameterAllDim.G.Remainder.Energy
import SmallParameterAllDim.G.Remainder.GoodEvent

/-!
# Provider of `SmallParameterAllDim.theorem12_lp` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Thm12Lp` (`SmallParameterAllDim/Frozen/F/Thm12Lp.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.theorem12_lp`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).
-/

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **F Theorem 1.2 in `Lp`** (F p. 4). For every compact `K ⊂ ℝ²` and `1 ≤ p < ∞` there are `C`, `γ₀ > 0` such that
for `0 < γ ≤ γ₀` the supremum `S_γ = sup_{x,y ∈ K} |(D^γ_h(x, y) - |x - y|)/γ - L_h(x, y)/2|` (in `[0, ∞]`) is
a.e.-measurable and `‖S_γ‖_p ≤ C γ^{1/512}`. -/
theorem _root_.SmallParameterAllDim.Provider.F.theorem12_lp :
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
  theorem12_lp_of_inputs (G.remainder_Lq le_rfl (G.euclid_good_event le_rfl) (G.maxDev_moment_uniform le_rfl))
    (F.prop51_continuum le_rfl (F.firstOrder_sup_Lp le_rfl) (F.phiXi_sub_one_rate le_rfl (F.firstOrder_sup_Lp le_rfl)))

end SmallParameterAllDim
