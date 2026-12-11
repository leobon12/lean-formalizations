import ParameterizedWalk.Frozen.DecayCondition
import ParameterizedWalk.Frozen.IsRevuzPCAF
import ParameterizedWalk.Frozen.HasFullSupport

/-!
# Frozen definition: `IsAdmissible`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Definition 1.3: PDF p. 4, txt l. 167–174; blueprint W1 Def 1.3; ruling W17.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- Definition 1.3: `μ` is admissible on `D` (a measure on `D`, decay condition, and a strict PCAF with Revuz
measure `μ` and full support). -/
def IsAdmissible {d : ℕ} (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  μ Dᶜ = 0 ∧ (∃ δ C, DecayCondition D μ δ C) ∧ ∃ A, IsRevuzPCAF D μ A ∧ HasFullSupport D A

end ParameterizedWalk
