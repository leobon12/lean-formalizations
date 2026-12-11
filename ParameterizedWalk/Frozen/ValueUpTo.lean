import BouRabeeGwynne.EuclideanWienerLaw

/-!
# Frozen definition: `valueUpTo`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `A_{T}` for a stopping time `T ∈ [0,∞]`: blueprint W1 (1.14′), Lemma 1.5(v) (R2-W1#11: value at `τ_D`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal

namespace ParameterizedWalk

/-- `a(τ) = sup_{t ≤ τ} a(t)` for a nondecreasing `a` and `τ ∈ [0,∞]` (total, also for `τ = ∞`). -/
noncomputable def valueUpTo (a : ℝ≥0 → ℝ≥0) (τ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, if (t : ℝ≥0∞) ≤ τ then (a t : ℝ≥0∞) else 0

end ParameterizedWalk
