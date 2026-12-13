import SmallParameterAllDim.Conformal.Defs

/-!
# The statements of the improvement step and of [C] Proposition 4.6 (packet C14)

`MobImprove` (the improvement step `C ↦ 1 + δ + θ (C − 1 − δ)`) and `MobCovLE` ([C] Prop 4.6, the one-sided conformal
comparison, coupled form), on the vocabulary of `Conformal/Defs.lean` only, so that later packets (C15) can import them
cheaply. Source and proofs: `SmallParameterAllDim/Conformal/Improve.lean` (module docstring).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## 1. The statements -/

/-- **The improvement step** ([C] Prop 4.6, proof, with the current a.s. bound `C` in place of the optimal `C*`;
planar model `SmallGammaGeodesics.CC.ConfImprove`): `θ = M/(M+1)` with `M` from the good annuli ([C] Lemma 4.4),
independent of `C` and `δ`. -/
def MobImprove (d : ℕ) (_ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 1 + δ ≤ C →
  ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
    IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
    (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
    (∀ᵐ ω ∂P, ∀ z ∈ V, ∀ w ∈ V,
      mobMetric D ϕ V (hbar ω) (f ω) z w ≤ ENNReal.ofReal C * (D (h ω)).internal V z w) →
    ∀ᵐ ω ∂P, ∀ z ∈ V, ∀ w ∈ V,
      mobMetric D ϕ V (hbar ω) (f ω) z w ≤
        ENNReal.ofReal (1 + δ + θ * (C - 1 - δ)) * (D (h ω)).internal V z w

/-- **[C] Proposition 4.6 (one-sided conformal comparison), coupled form**: for every map of the class and every
coupling, a.s. `D^ϕ(z, w) = D_{h̄+f}(ϕ z, ϕ w; ϕ(V)) ≤ D_h(z, w; V)` for all `z, w ∈ V`. Planar model
`SmallGammaGeodesics.CC.ConfCovLE`. -/
def MobCovLE (d : ℕ) (_ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
    IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
    (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
    ∀ᵐ ω ∂P, ∀ z ∈ V, ∀ w ∈ V,
      mobMetric D ϕ V (hbar ω) (f ω) z w ≤ (D (h ω)).internal V z w

end SmallParameterAllDim.Mob

end
