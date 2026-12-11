import LBMHigherDim.DMS.Lateral.Assembly
import LBMHigherDim.DMS.Unique
import LBMHigherDim.DMS.Radial
import Mathlib

/-!
# Theorem LBM-F (blueprint L5B, Theorem LBM-F; target `theoremF`)

* `dmsRadialFacts`: `DMSRadialFacts` from LBM-DMS's (F1) `DMS.dms_F1` (Theorem L5B.8, Lemma L5B.6) and (F2)
  `DMS.dmsRadialLaw_eq_coneRadialLaw` (Theorem L5B.14);
* **`theoremF'`**: the prototype `theoremF`, with its exact type (`type_of% @theoremF`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LBMHigherDim

/-- The radial part (F1), (F2) of Theorem LBM-F, proved by LBM-DMS. -/
theorem dmsRadialFacts : DMSRadialFacts := fun _ hκ => ⟨DMS.dms_F1 hκ, DMS.dmsRadialLaw_eq_coneRadialLaw hκ⟩

-- (LBM-FROZEN2, switch to the frozen layer: `LBMHigherDim.theoremF'`, an `example` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
