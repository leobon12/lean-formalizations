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
# Provider of `SmallParameterAllDim.STG.inner_e₁_eq_coord` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.G.Sanity.InnerE1EqCoord` (`SmallParameterAllDim/Frozen/G/Sanity/InnerE1EqCoord.lean`).
Reserved export: `SmallParameterAllDim.Provider.G.inner_e₁_eq_coord`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.G.inner_e₁_eq_coord` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context); the only other change is to binder brackets before the type colon (the explicit data binder(s) `d`, `x` made implicit `{…}`; the explicit hypothesis binder(s) `hd` given the default `:= by assumption`), so that the guard's trivial seal body `by exact <export>` elaborates inside the anchor, where these binders are local hypotheses (PositiveQMetric precedent: its providers `upperExponent_finite`, `theorem12`). Types, binder names and order are unchanged; the simulated seal checks that the anchor's exact statement follows. Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/G-Defs-sanity.lean.txt`; private copies of the helper(s) it uses: `e₁_eq_single`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.STG

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

private theorem e₁_eq_single (d : ℕ) (hd : 1 ≤ d) : e₁ d = EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
  ext i
  simp only [e₁, PiLp.single_apply]
  by_cases h : (i : ℕ) = 0
  · have : i = ⟨0, hd⟩ := Fin.ext h
    simp [this]
  · have : i ≠ ⟨0, hd⟩ := fun e => h (by rw [e])
    simp [h, this]

/-- `⟪x, e₁⟫` is the first coordinate of `x` (for `d ≥ 1`). -/
theorem _root_.SmallParameterAllDim.Provider.G.inner_e₁_eq_coord {d : ℕ} (hd : 1 ≤ d := by assumption) {x : Rd d} : inner ℝ x (e₁ d) = x.ofLp ⟨0, hd⟩ := by
  rw [e₁_eq_single d hd, EuclideanSpace.inner_single_right]
  simp

end SmallParameterAllDim.STG
