import ParameterizedWalk.Frozen.StartAt

/-!
# Frozen definition: `HasFullSupport`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Definition 1.3(b): PDF p. 4, txt l. 172–173; blueprint W1 Def 1.3(b); [GRV14] Def 1.4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- Full support (Definition 1.3(b), [GRV14, Def 1.4]): `P_x[R = 0] = 1` for every `x ∈ D`, where
`R = inf{t > 0 : A_t > 0}`; for nondecreasing `A` this says `A_t > 0` for every `t > 0`, `P_x`-a.s. (Strict
monotonicity on `[0, τ_D]` is then blueprint Lemma 1.5(v).) -/
def HasFullSupport {d : ℕ} (D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) : Prop :=
  ∀ x ∈ D, ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, 0 < t → 0 < A (startAt x ω) t

end ParameterizedWalk
