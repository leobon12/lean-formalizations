import BouRabeeGwynne.DualCells
import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `VolumeCondition`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Definition 1.7, (1.15): PDF p. 4, txt l. 207–209; blueprint W1 Def 1.7 (W1#12: `ε_n` the mesh).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped Topology

open BouRabeeGwynne

namespace ParameterizedWalk

/-- Definition 1.7 (volume condition) `lim_n -ε_n^α log(min_v Vol_d(P_v)) = 0` for some `α ∈ (0,1)`,
in a junk-free form: the minimal volume is at least `exp(-q_n)` eventually, with `ε_n^α q_n → 0`
(equivalent to (1.15) when `ε_n → 0`; an infimum `0` of the volumes violates both forms). -/
def VolumeCondition {d : ℕ} (G : ℕ → OrthogonalTiling d) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ q : ℕ → ℝ,
    Tendsto (fun n => ((G n).mesh.toReal) ^ α * q n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ v : (G n).V, ENNReal.ofReal (Real.exp (-q n)) ≤ volume ((G n).cell v).carrier

end ParameterizedWalk
