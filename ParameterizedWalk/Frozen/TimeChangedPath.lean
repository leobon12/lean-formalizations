import ParameterizedWalk.Frozen.InverseTime

/-!
# Frozen definition: `timeChangedPath`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `X_t := B_{τ_t}`: PDF p. 4, txt l. 188–189; blueprint W1 §1.3, Lemma 1.5(v).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

open Classical in
/-- `X_t = B_{τ_t}`, the time change of the path `f` of `B` by `A`; junk (constant) if the map is not
continuous, which is excluded almost surely (blueprint Lemma 1.5(v)). -/
noncomputable def timeChangedPath {d : ℕ} (D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0)
    (f : BrownianPath d) : C(ℝ≥0, Euc d) :=
  if h : Continuous (fun t : ℝ≥0 => f (inverseTime D A f t).toNNReal) then ⟨_, h⟩
  else ContinuousMap.const ℝ≥0 (f 0)

end ParameterizedWalk
