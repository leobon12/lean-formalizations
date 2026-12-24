import ChargeContinuity.P7A
import ChargeContinuity.P7B

/-!
# `StP7`: exact end points, Proposition 5.2, second part

`main : Skel.StP7 K` from the statements of `StB7`(a), `StB9`, `StD1`, `StP2`, `StP4`, `StP6`. `main_a` needs `StP6`, `main_b` needs `StP2` and `StP4`.
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel

namespace ChargeContinuity.P7

/-- **`StP7`** -/
theorem main {d : ℕ} [NeZero d] {K : NoiseKernel d} (hd : 2 ≤ d) (hB7 : StB7 d K) (hB9 : StB9 d K) (hD1 : StD1 d) (hP2 : StP2 K) (hP4 : StP4 K) (hP6 : StP6 K) : StP7 K :=
  ⟨main_a hd hB7 hB9 (B10.main K) hD1 hP6, main_b hd hB7 hB9 (B10.main K) hD1 hP2 hP4⟩

/-- extreme case: for `x = y` the claims are empty, both sides are `≥ 0 = M(x,x)` -/
theorem test_diag {d : ℕ} (E : ExtMetric (Space d)) (w : Space d → ℝ) {U : Set (Space d)} {x : Space d} (hx : x ∈ U) (r : ENNReal) : wdist E w U x x ≤ r := by
  rw [A6.wdist_self E w hx]; exact zero_le

end ChargeContinuity.P7
