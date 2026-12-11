import BouRabeeGwynne.PaperObjects

/-!
# Frozen definition: `DecayCondition`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, (1.14), Definition 1.3(a): PDF p. 4, txt l. 167–170; blueprint W1 Def 1.3(a) (W1#10: `∀ z ∈ D`; R2-W1#13: `µ`
lives on `D`, which the statements impose by `µ Dᶜ = 0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

open BouRabeeGwynne

namespace ParameterizedWalk

/-- The decay condition (1.14) on `D` (blueprint Def 1.3(a)): `μ(B_r(z)) ≤ C r^{d-δ}` for all `z ∈ D` and
`r ∈ [0,1)`, with `0 ≤ δ < 1`. -/
def DecayCondition {d : ℕ} (D : Set (Euc d)) (μ : Measure (Euc d)) (δ C : ℝ) : Prop :=
  0 ≤ δ ∧ δ < 1 ∧ 0 < C ∧
    ∀ z ∈ D, ∀ r : ℝ, 0 ≤ r → r < 1 → μ (Metric.ball z r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - δ))

end ParameterizedWalk
