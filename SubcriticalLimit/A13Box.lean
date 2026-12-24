import SubcriticalLimit.A13Chain
import NonposCharge.Defs.S09

/-!
# `A13Chain` in closed boxes of `ℝ^d`

`chain_end_cbox`, `two_chains_cbox`: the statements of `A13Chain.lean` for `NonposCharge.intDist` and `U = cbox z r`.
`NonposCharge.intDist` (`Space d`) and `AllChargeCovariance.intDist` (every type) are the same by `rfl` (`intDist_eq`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace SubcriticalLimit.A13

open HigherDimLFPP.DGZ (cbox isClosed_cbox)
variable {d : ℕ}

/-- The two names of the internal distance on `ℝ^d` are the same. -/
theorem intDist_eq (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) :
    NonposCharge.intDist D U x y = AllChargeCovariance.intDist D U x y := rfl

/-- **`A13Chain`** in a closed box, for `NonposCharge.intDist`. -/
theorem chain_end_cbox (D : LSCMetric (Space d)) {z : Space d} {r : ℝ} {v : ℕ → Space d} {x : Space d}
    (hv : Tendsto v atTop (𝓝 x)) {s : ℕ → ℝ≥0∞} {m : ℕ}
    (hstep : ∀ n, m ≤ n → NonposCharge.intDist D.toExtMetric (cbox z r) (v n) (v (n + 1)) ≤ s n) :
    NonposCharge.intDist D.toExtMetric (cbox z r) (v m) x ≤ ∑' n, s (n + m) :=
  chain_end_from D (isClosed_cbox z r) hv hstep

/-- **Two chains and a link** in a closed box, for `NonposCharge.intDist`. -/
theorem two_chains_cbox (D : LSCMetric (Space d)) {z : Space d} {r : ℝ} {v w : ℕ → Space d}
    {x y : Space d} (hv : Tendsto v atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 y)) {s t : ℕ → ℝ≥0∞} {b : ℝ≥0∞} {m : ℕ}
    (hsv : ∀ n, m ≤ n → NonposCharge.intDist D.toExtMetric (cbox z r) (v n) (v (n + 1)) ≤ s n)
    (htw : ∀ n, m ≤ n → NonposCharge.intDist D.toExtMetric (cbox z r) (w n) (w (n + 1)) ≤ t n)
    (hb : NonposCharge.intDist D.toExtMetric (cbox z r) (v m) (w m) ≤ b) :
    NonposCharge.intDist D.toExtMetric (cbox z r) x y ≤ ∑' n, s (n + m) + b + ∑' n, t (n + m) :=
  two_chains D (isClosed_cbox z r) hv hw hsv htw hb


end SubcriticalLimit.A13
