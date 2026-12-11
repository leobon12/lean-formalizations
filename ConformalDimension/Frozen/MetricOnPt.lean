import ConformalDimension.Frozen.MetricOnSpace

/-!
# Frozen definition: `MetricOn.pt`

Anchor of the statement surface of the conformal-dimension formalization (manifest
`ConformalDimension/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md` C1, C6).
Source: `source/conformal-dimension-2026-11-23.pdf` ([CD], cited by line of the text extraction `.txt`):
[CD] l. 55, 131 ("id : (X, D) → (X, δ)", "the identity from D_h to δ_p"): the identity map `X → (X, δ)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section


namespace ConformalDimension

/-- The identity `X → (X, δ)`. -/
def MetricOn.pt {X : Type*} (δ : MetricOn X) : X → δ.Space := id

end ConformalDimension
