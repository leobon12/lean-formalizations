import HigherDimLQGMetric.Frozen.ContMetricInstMetricSpace
import HigherDimLQGMetric.Frozen.ContMetricPt
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Frozen definition: `coverNum`

Anchor of the statement surface of the Minkowski-content formalization (manifest
`MinkowskiContent/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` K1, K3).
Source: `source/minkowski-content-2026-11-24.pdf` ([MC], cited by line of the text extraction `.txt`):
[MC] §2, l. 137–139: "N_ε(A; D) for the minimum number of closed D-balls of radius ε covering A, with unrestricted centers in the
metric's domain". Mathlib's `Metric.externalCoveringNumber` is exactly this (covers by closed balls `edist ≤ ε`, centres anywhere
in the space `D.Space`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace MinkowskiContent

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- `N_ε(A; D)`: the minimal number of closed `D`-balls of radius `ε` covering `A`, centres anywhere. -/
def coverNum {d : ℕ} (D : ContMetric d) (ε : ℝ) (A : Set (Rd d)) : ℕ∞ :=
  Metric.externalCoveringNumber (Real.toNNReal ε) (D.pt '' A)

end MinkowskiContent
