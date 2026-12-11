import BouRabeeGwynne.LipschitzDomain

/-!
# Frozen definition: `StandingDomains`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, the setting of §1.3: PDF p. 4, txt l. 164–166; blueprint W1 §1.3 (W1#03: `D` bounded; ruling W20).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The standing setting of §1.3 (blueprint W1): `d ≥ 2`, `U` a bounded connected Lipschitz domain, `D` a bounded
open neighbourhood of `closure U`. -/
structure StandingDomains (d : ℕ) (U D : Set (Euc d)) : Prop where
  two_le : 2 ≤ d
  lipschitz : IsLipschitzDomain U
  bounded : Bornology.IsBounded U
  isOpen_D : IsOpen D
  bounded_D : Bornology.IsBounded D
  closure_subset : closure U ⊆ D

end ParameterizedWalk
