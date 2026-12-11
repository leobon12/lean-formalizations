import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Frozen definition: `IsQuasisymmetric`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] l. 46–50: "A homeomorphism f : (X, D) → (Y, δ) is quasisymmetric if an increasing homeomorphism
η : [0, ∞) → [0, ∞) satisfies δ(f(x), f(y))/δ(f(x), f(z)) ≤ η(D(x, y)/D(x, z)) (x, y, z distinct)." Homeomorphism =
Mathlib `IsHomeomorph`; increasing homeomorphism of [0, ∞) = a monotone `ℝ≥0 ≃ₜ ℝ≥0`; for distinct points the
denominators are positive, so `ℝ≥0` division never meets its junk value.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section


open scoped NNReal

namespace ConformalDimension

/-- **Quasisymmetry** ([CD] §1): `f` is a homeomorphism and some increasing homeomorphism `η : [0, ∞) → [0, ∞)`
satisfies `d(f x, f y) / d(f x, f z) ≤ η (d(x, y) / d(x, z))` for all pairwise distinct `x, y, z`. -/
def IsQuasisymmetric {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  IsHomeomorph f ∧ ∃ η : ℝ≥0 ≃ₜ ℝ≥0, Monotone η ∧
    ∀ x y z : X, x ≠ y → x ≠ z → y ≠ z →
      nndist (f x) (f y) / nndist (f x) (f z) ≤ η (nndist x y / nndist x z)

end ConformalDimension
