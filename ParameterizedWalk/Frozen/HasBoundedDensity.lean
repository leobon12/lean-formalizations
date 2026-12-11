import BouRabeeGwynne.PaperObjects
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Frozen definition: `HasBoundedDensity`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `dµ/dλ = b ∈ L^∞`: Theorems 1.13(1),(2), 1.14(1): PDF p. 6, txt l. 273–290, 300–309; blueprint W1 Thms 1.13,
1.14; ruling W23.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `dμ/dλ = b` on `D` with `b ∈ L^∞(D)`, `b ≥ 0` (Theorems 1.13(1),(2), 1.14(1)). -/
def HasBoundedDensity {d : ℕ} (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  ∃ b : Euc d → ℝ, Measurable b ∧ (∀ x, 0 ≤ b x) ∧ (∃ M, ∀ x, b x ≤ M) ∧
    μ = (volume.restrict D).withDensity fun x => ENNReal.ofReal (b x)

end ParameterizedWalk
