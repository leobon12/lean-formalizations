import ConformalDimension.Frozen.MetricOnInstBorelSpace
import ConformalDimension.Frozen.MetricOnPt
import ConformalDimension.Frozen.IsQuasisymmetric
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Frozen definition: `confDim`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] (1.1), l. 53–57: "Cdim(X, D) = inf{dim_H(X, δ) : id : (X, D) → (X, δ) is quasisymmetric}. There is no
Ahlfors regularity requirement in this definition." Values in [0, ∞] (Mathlib `dimH`); the metric space `(X, D)` is the
type `X` with its `MetricSpace` instance.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

/-- **The ordinary conformal dimension** (1.1): the infimum of `dim_H(X, δ)` over the metrics `δ` on `X` for which the
identity `(X, D) → (X, δ)` is quasisymmetric. -/
def confDim (X : Type*) [MetricSpace X] : ℝ≥0∞ :=
  ⨅ (δ : MetricOn X) (_ : IsQuasisymmetric δ.pt), dimH (univ : Set δ.Space)

end ConformalDimension
