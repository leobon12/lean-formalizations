import MinkowskiContent.Frozen.CoverNum
import MinkowskiContent.Frozen.OpenCoverNum
import HigherDimLQGMetric.Frozen.ContMetricInternal
import Mathlib

/-!
# Deterministic endgame (packet MA-5): definitions

Blueprint A, packet PA-5 (nodes A13.6, A13.10, A14.1, A14.2, A14.4). Internal (non-frozen) definitions used to pass
from covering content on dyadic sets to every bounded Borel continuity set:

* `cube a s`, `openCube a s`, `tripleCube a s`: the closed cube `a + [0, s]^d`, the open cube `a + (0, s)^d` and the
  open concentric triple `3C` of `C = cube a s`;
* `dyBox j l u`, `dyCube j k`, `dyCore j k p`: closed dyadic boxes, cubes, and the cores of dyadic cubes (the cube
  shrunk by `2^{-(j+p)}` on every side);
* `IsDyadicUnion A`: `A` is a finite union of closed dyadic cubes of a common mesh (blueprint draft);
* `dyPlane i j m`: the dyadic hyperplane `{x_i = m 2^{-j}}`;
* `HasContent D Δ c μ A`, `HasOpenContent D Δ c μ A`: `ε^Δ N_ε(A; D) → c µ(A)` through all positive radii, for closed
  balls (`coverNum`) and open balls (`openCoverNum`) — exactly the two limits of the frozen `theorem11`;
* `internalCoverNum D U ε C`: `N_ε(C; D^U)`, closed balls of the internal metric of `U` with centres in `U`
  (blueprint draft, `## Draft statements`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Endgame

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The closed cube `a + [0, s]^d`. -/
def cube (a : Fin d → ℝ) (s : ℝ) : Set (Rd d) := {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + s}

/-- The open cube `a + (0, s)^d`. -/
def openCube (a : Fin d → ℝ) (s : ℝ) : Set (Rd d) := {x | ∀ i, a i < x i ∧ x i < a i + s}

/-- `3C` for `C = cube a s`: the open concentric triple `(a - s) + (0, 3s)^d`. -/
def tripleCube (a : Fin d → ℝ) (s : ℝ) : Set (Rd d) := openCube (fun i => a i - s) (3 * s)

/-- The closed dyadic box `{x | ∀ i, l_i 2^{-j} ≤ x_i ≤ u_i 2^{-j}}`. -/
def dyBox (j : ℕ) (l u : Fin d → ℤ) : Set (Rd d) :=
  {x | ∀ i, (l i : ℝ) / 2 ^ j ≤ x i ∧ x i ≤ (u i : ℝ) / 2 ^ j}

/-- The closed dyadic cube `2^{-j}(k + [0,1]^d)`. -/
def dyCube (j : ℕ) (k : Fin d → ℤ) : Set (Rd d) :=
  {x | ∀ i, (k i : ℝ) / 2 ^ j ≤ x i ∧ x i ≤ ((k i : ℝ) + 1) / 2 ^ j}

/-- The core of `dyCube j k` at depth `p`: the closed dyadic box
`2^{-(j+p)} [k 2^p + 1, (k + 1) 2^p - 1]` (the cube shrunk by `2^{-(j+p)}` on every side). -/
def dyCore (j : ℕ) (k : Fin d → ℤ) (p : ℕ) : Set (Rd d) :=
  dyBox (j + p) (fun i => k i * 2 ^ p + 1) (fun i => (k i + 1) * 2 ^ p - 1)

/-- Finite unions of closed dyadic cubes of a common mesh (= finite unions of dyadic boxes). -/
def IsDyadicUnion (A : Set (Rd d)) : Prop :=
  ∃ (j : ℕ) (S : Finset (Fin d → ℤ)), A = ⋃ k ∈ S, dyCube j k

/-- The dyadic hyperplanes `{x_i = m 2^{-j}}`. -/
def dyPlane (i : Fin d) (j : ℕ) (m : ℤ) : Set (Rd d) := {x | x i = (m : ℝ) / 2 ^ j}

/-- `ε^Δ N_ε(A; D) → c µ(A)` through all positive radii (closed balls). -/
def HasContent (D : ContMetric d) (Δ c : ℝ) (μ : Measure (Rd d)) (A : Set (Rd d)) : Prop :=
  Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * (coverNum D ε A : ℝ≥0∞)) (𝓝[>] 0)
    (𝓝 (ENNReal.ofReal c * μ A))

/-- `ε^Δ N^open_ε(A; D) → c µ(A)` through all positive radii (open balls). -/
def HasOpenContent (D : ContMetric d) (Δ c : ℝ) (μ : Measure (Rd d)) (A : Set (Rd d)) : Prop :=
  Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * (openCoverNum D ε A : ℝ≥0∞)) (𝓝[>] 0)
    (𝓝 (ENNReal.ofReal c * μ A))

/-- `N_ε(C; D^U)`: closed balls of the internal metric of `U`, centres in `U`. -/
def internalCoverNum (D : ContMetric d) (U : Set (Rd d)) (ε : ℝ) (C : Set (Rd d)) : ℕ∞ :=
  ⨅ (S : Set (Rd d)) (_ : S ⊆ U) (_ : ∀ x ∈ C, ∃ c ∈ S, D.internal U x c ≤ ENNReal.ofReal ε),
    S.encard

end MinkowskiContent.Endgame
