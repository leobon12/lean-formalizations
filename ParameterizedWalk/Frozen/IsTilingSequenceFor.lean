import ParameterizedWalk.Frozen.SingularSet
import ParameterizedWalk.Frozen.CoversWithZeroPerimeter
import ParameterizedWalk.Frozen.GraphLocallyFinite
import ParameterizedWalk.Frozen.MeshTendsToZero

/-!
# Frozen definition: `IsTilingSequenceFor`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the first sentence of §1.4: PDF p. 4, txt l. 192–193; blueprint W1 Setup 1.4 (W1#03: bounded; ruling W20).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The standing hypotheses of §1.4 (blueprint Setup 1.4) on the tiling sequence: bounded, locally finite
orthogonal tiling graphs, each covering `D` with zero perimeter at `∞` (BRG's `domain` field set to `D \ X_n`),
mesh to zero. -/
structure IsTilingSequenceFor {d : ℕ} (G : ℕ → OrthogonalTiling d) (D : Set (Euc d)) : Prop where
  locallyFinite : ∀ n, GraphLocallyFinite (G n)
  domain_eq : ∀ n, (G n).domain = D \ singularSet (G n)
  covers : ∀ n, CoversWithZeroPerimeter (G n) D
  bounded : ∀ n, Bornology.IsBounded (⋃ v, ((G n).cell v).carrier)
  mesh : MeshTendsToZero G

end ParameterizedWalk
