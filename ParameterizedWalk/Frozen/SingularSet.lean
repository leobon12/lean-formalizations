import BouRabeeGwynne.DualCells
import BouRabeeGwynne.DiscretePDE

/-!
# Frozen definition: `singularSet`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.9), Definition 1.1: PDF p. 3, txt l. 114–116; blueprint W1 Def 1.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- (1.9) The singularity set: points every neighbourhood of which meets infinitely many cells. -/
def singularSet {d : ℕ} (T : OrthogonalTiling d) : Set (Euc d) :=
  {x | ∀ ε > (0 : ℝ), {v : T.V | ((T.cell v).carrier ∩ Metric.ball x ε).Nonempty}.Infinite}

end ParameterizedWalk
