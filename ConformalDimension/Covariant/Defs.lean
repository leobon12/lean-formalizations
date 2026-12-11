import HigherDimLQGMetric.Frozen.IsStrongExpMetric

/-!
# The interface of the covariant version (blueprint D §7.8, Proposition 2.6)

`IsCovariantVersion d ξ Q D L` (blueprint D §7.8, verbatim): `L` is a measurable assignment that agrees almost surely with
`D` at every LGF-plus-continuous input, and there is a measurable set `G` of distributions, of full measure for every
LGF-plus-continuous input and invariant under all maps `g ↦ g(t·) + b` (`t > 0`, `b ∈ ℝ`), on which `L` is exactly
covariant: `L_{g(t·)+b}(x, y) = t^{-ξQ} e^{ξb} L_g(tx, ty)` for all `x, y`.

Note the direction of `HigherDimLQGMetric.affineComp`: `affineComp r z g = g(r · + z)`; axiom (IV) reads
`D_h(ru + z, rv + z) = D_{h(r·+z) + Q log r}(u, v)`, so the covariance above with `b = Q log t` is (1.3):
`L_g(tx, ty) = L_{g(t·) + Q log t}(x, y)`.

The construction (`ConformalDimension.Covariant.exists_covariantVersion`) is in `Covariant/Construction.lean`; the
consequences used by parts B and C (internal metrics, length property along orbits, locality, the Weyl rule at
randomly dilated fields) are in `Covariant/Consequences.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ConformalDimension.Covariant

open MeasureTheory

open HigherDimLQGMetric in
/-- **Proposition 1.1 (ii)**, simultaneous form (output of Proposition 2.6). -/
def IsCovariantVersion (d : ℕ) (ξ Q : ℝ) (D L : DistRd d → ContMetric d) : Prop :=
  Measurable L ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
    IsLGFPlusCont h P → ∀ᵐ ω ∂P, L (h ω) = D (h ω)) ∧
  ∃ G : Set (DistRd d), MeasurableSet G ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsLGFPlusCont h P → ∀ᵐ ω ∂P, h ω ∈ G) ∧
    ∀ g ∈ G, ∀ t : ℝ, 0 < t → ∀ b : ℝ, addConst (affineComp t 0 g) b ∈ G ∧
      ∀ x y : HigherDimLFPP.Rd d, (L (addConst (affineComp t 0 g) b)).1 (x, y) =
        t ^ (-(ξ * Q)) * Real.exp (ξ * b) * (L g).1 (t • x, t • y)

end ConformalDimension.Covariant
