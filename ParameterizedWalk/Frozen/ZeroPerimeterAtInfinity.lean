import ParameterizedWalk.Frozen.SingularSet
import ParameterizedWalk.Frozen.TildeRegion

/-!
# Frozen definition: `ZeroPerimeterAtInfinity`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Definition 1.1(2), (1.10): PDF p. 3, txt l. 128; blueprint W1 Def 1.1(2) (R2-W1#01: possibly finite or empty
family).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- Definition 1.1, condition 2 (1.10): for every `ε > 0` the singularity set is covered by balls
`B_{r_j/2}(x_j)` with `∑_j Vol(\widetilde{B_{r_j}(x_j)} ∪ B_{r_j}(x_j)) / r_j ≤ ε`. A countable (possibly
finite or empty) family is indexed by `ℕ`; radius `0` pads finite families (`0/0 = 0` in `ℝ≥0∞`). -/
def ZeroPerimeterAtInfinity {d : ℕ} (T : OrthogonalTiling d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (x : ℕ → Euc d) (r : ℕ → ℝ≥0),
    singularSet T ⊆ ⋃ j, Metric.ball (x j) ((r j : ℝ) / 2) ∧
    ∑' j, volume (tildeRegion T (Metric.ball (x j) (r j)) ∪ Metric.ball (x j) (r j)) / (r j : ℝ≥0∞)
      ≤ ENNReal.ofReal ε

end ParameterizedWalk
