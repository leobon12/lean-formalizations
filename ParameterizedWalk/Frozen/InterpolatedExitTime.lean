import ParameterizedWalk.Frozen.InterpolatedPosition

/-!
# Frozen definition: `interpolatedExitTime`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `τ^n_U = inf{t ≥ 0 : X^n_t ∉ U ∪ {∞}}`: PDF p. 4, txt l. 202; blueprint W1 Setup 1.4(e) (W1#07: the unmodified
walk).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `τ^n_U = inf {t ≥ 0 : X^n_t ∉ U ∪ {∞}}` for the UNMODIFIED interpolated walk (blueprint Setup 1.4(e)). -/
noncomputable def interpolatedExitTime {d : ℕ} {V : Type*} (pos : V → Euc d) (U : Set (Euc d))
    (x : ℝ≥0 → Option V) : ℝ≥0∞ :=
  ⨅ t ∈ {t : ℝ≥0 | x t ≠ none ∧ interpolatedPosition pos x t ∉ U}, (t : ℝ≥0∞)

end ParameterizedWalk
