import BouRabeeGwynne.PaperObjects
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Frozen definition: `IsWeakSolution`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `-Δu_C + uµ = ν`: PDF p. 6, txt l. 270; blueprint W1 Setup 1.5 (W1#08), W5 Convention 9.0(f). `ν = ν₁ - ν₂`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ContDiff

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `-Δu + uμ = ν₁ - ν₂` weakly in `D`: for every smooth `φ` with compact support in `D`,
`∫_D ∇u·∇φ dx + ∫ uφ dμ = ∫ φ dν₁ - ∫ φ dν₂`. -/
def IsWeakSolution {d : ℕ} (D : Set (Euc d)) (μ ν₁ ν₂ : Measure (Euc d)) (u : Euc d → ℝ) : Prop :=
  ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
    (∫ x in D, inner ℝ (gradient u x) (gradient φ x)) + ∫ x, u x * φ x ∂μ =
      (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂

end ParameterizedWalk
