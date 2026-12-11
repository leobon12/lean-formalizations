import BouRabeeGwynne.PaperObjects
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Holder

/-!
# Frozen definition: `IsC1HolderOn`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, `u_C ∈ C^{1,1-δ}(D)`: PDF p. 6, txt l. 270; blueprint W1 Setup 1.5 (W1#08: `C^{1,1-δ}_loc`, `δ > 0`), R2-W4#01.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `u ∈ C^{1,α}(D)` (local form): `C¹` on `D`, derivative `α`-Hölder on each compact `K ⊆ D`. -/
def IsC1HolderOn {d : ℕ} (u : Euc d → ℝ) (D : Set (Euc d)) (α : ℝ≥0) : Prop :=
  ContDiffOn ℝ 1 u D ∧ ∀ K ⊆ D, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ u) K

end ParameterizedWalk
