import HigherDimLQGMetric.Frozen.ContMetricInstMetricSpace
import HigherDimLQGMetric.Frozen.ContMetricPt
import Mathlib.Data.Set.Card

/-!
# Frozen definition: `openCoverNum`

Anchor of the statement surface of the Minkowski-content formalization (manifest
`MinkowskiContent/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` K1, K3).
Source: `source/minkowski-content-2026-11-24.pdf` ([MC]): [MC] l. 40–41 and §14 l. 2250–2256: "Open balls and closed balls give the same limit": the
minimal number of OPEN `D`-balls of radius ε covering A, centres anywhere.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace MinkowskiContent

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- `N^open_ε(A; D)`: the minimal number of open `D`-balls of radius `ε` covering `A`, centres anywhere. -/
def openCoverNum {d : ℕ} (D : ContMetric d) (ε : ℝ) (A : Set (Rd d)) : ℕ∞ :=
  ⨅ (C : Set D.Space) (_ : D.pt '' A ⊆ ⋃ c ∈ C, Metric.ball c ε), C.encard

end MinkowskiContent
