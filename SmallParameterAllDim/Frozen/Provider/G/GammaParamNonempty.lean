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
import HigherDimLQGContinuity.Param.Prop18

/-!
# Provider of `SmallParameterAllDim.STG.gamma_param_nonempty` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.GammaParamNonempty` (`SmallParameterAllDim/Frozen/G/GammaParamNonempty.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.gamma_param_nonempty`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.G.gamma_param_nonempty` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context). Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/G-GammaParamNonempty.lean.txt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- Non-vacuity of the γ-parameterization hypothesis. -/
theorem _root_.SmallParameterAllDim.Provider.G.gamma_param_nonempty :
    ∀ (d : ℕ), 2 ≤ d →
      (∃ ξγ : ℝ → ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) ∧
      ∀ ξγ : ℝ → ℝ, (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
        Tendsto ξγ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  open HigherDimLQGContinuity in
  intro d hd
  have hs : (0 : ℝ) < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Ioo 0 (Real.sqrt (2 * d)) := Ioo_mem_nhdsGT hs
  refine ⟨⟨xiOfGamma d, hev.mono fun γ hγ => ⟨xiOfGamma_pos hd hγ, (xiOfGamma_spec hd hγ).2⟩⟩, ?_⟩
  intro ξγ hξγ
  have heq : ξγ =ᶠ[𝓝[>] (0 : ℝ)] xiOfGamma d :=
    (hξγ.and hev).mono fun γ ⟨⟨hpos, hQ⟩, hγ⟩ => (distExp_eq_gammaQ_iff hd hγ hpos).1 hQ
  have h0 : Tendsto ξγ (𝓝[>] (0 : ℝ)) (𝓝 0) := (tendsto_xiOfGamma_zero hd).congr' heq.symm
  exact tendsto_nhdsWithin_iff.2 ⟨h0, hξγ.mono fun γ h => h.1⟩

end SmallParameterAllDim.STG
