import HigherDimLFPP.Paths.DistOn

/-! The quantitative geometric data in Lemma 2.7. -/

set_option autoImplicit false
open Set
open HigherDimLFPP

namespace PositiveQMetric

/-- A family with common ambient, endpoint-separation, route-count and
clearance bounds. The buffer condition is stated on each actual polygonal
segment, including its endpoints. No metric or probabilistic conclusion is
included in this source data. -/
structure E22BufferedFamily (d : ℕ) (ι : Type*) where
  x : ι → Rd d
  y : ι → Rd d
  domain : ι → Set (Rd d)
  isOpen : ∀ i, IsOpen (domain i)
  R : ℝ
  R_pos : 0 < R
  bounded : ∀ i, ∀ z ∈ domain i, ‖z‖ ≤ R
  separation : ℝ
  separation_pos : 0 < separation
  separated : ∀ i, separation ≤ ‖y i - x i‖
  clearance : ℝ
  clearance_pos : 0 < clearance
  segments : ℕ
  segments_pos : 0 < segments
  vertex : ι → ℕ → Rd d
  start : ∀ i, vertex i 0 = x i
  finish : ∀ i, vertex i segments = y i
  buffer : ∀ i, ∀ j < segments, ∀ t ∈ Icc (0 : ℝ) 1,
    Metric.ball (AffineMap.lineMap (vertex i j) (vertex i (j + 1)) t) clearance ⊆ domain i

end PositiveQMetric
