import BouRabeeGwynne.PaperObjects
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Frozen definition: `HasBoundedSignedDensity`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `dν/dλ = f ∈ L^∞`: Theorem 1.13(1),(2): PDF p. 6, txt l. 273–290; blueprint W1 Thm 1.13.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `d(ν₁ - ν₂)/dλ = f` on `D` with `f ∈ L^∞(D)` (Theorem 1.13(1),(2)). -/
def HasBoundedSignedDensity {d : ℕ} (D : Set (Euc d)) (ν₁ ν₂ : Measure (Euc d)) : Prop :=
  ∃ f : Euc d → ℝ, Measurable f ∧ (∃ M, ∀ x, |f x| ≤ M) ∧
    ∀ s, MeasurableSet s → Bornology.IsBounded s →
      (ν₁ s).toReal - (ν₂ s).toReal = ∫ x in s ∩ D, f x

end ParameterizedWalk
