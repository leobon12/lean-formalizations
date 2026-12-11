import ConformalDimension.Frozen.MetricOnInstMeasurableSpace

/-!
# Frozen definition: `MetricOn.instBorelSpace`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] l. 130–131: the σ-algebra of `(X, δ)` is its Borel σ-algebra.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section


namespace ConformalDimension

/-- `(X, δ)` is a Borel space. -/
@[instance]
def MetricOn.instBorelSpace {X : Type*} (δ : MetricOn X) : BorelSpace δ.Space := ⟨rfl⟩

end ConformalDimension
