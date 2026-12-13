import CriticalCase.CD.Radial.PathMeasure
import CriticalCase.CD.Radial.StationaryPlug

/-!
# R3b, unconditional (PLUG-9)

The three conditional theorems of `CriticalCase/CD/Radial/PathMeasure.lean` (P-CD-R3b) with R2d's headline
`CriticalCase.CD.Radial.map_uShift_critLaw` (`CriticalCase/CD/Radial/StationaryPlug.lean`) supplied for the binder
`hR2d` (its `[NeZero d]` is bound by `_`; R2d's theorem does not need it). The headline keeps the `[NeZero d]` context
of PathMeasure.lean and of the ProbeR card.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

section Headline

variable {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **R3b headline** (PACKETS-CD.md, card R3b, verbatim), unconditional: `N₀ = (ξ/2) J₀ · P_*` is
`envFlow`-invariant (constant `ξ/2` dropped): `∫ J₀ · f(envFlow s ω) dP_* = ∫ J₀ · f dP_*`. Closes no graph node. -/
theorem lintegral_envFlow_critN
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (s : ℝ)
    {f : envSpace d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂(critLaw d ξ μG) =
      ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂(critLaw d ξ μG) :=
  lintegral_envFlow_critN_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u) hξ hG s hf

end Headline

/-- **CD-R Lemma R3.2 (regeneration of `N`), joint form**, unconditional: for measurable `K ≥ 0`,
`N(K(X|_T, X_{T+·} − X_T)) = ∫ N(dX) ∫ W(dB) K(B|_T, X)`, with `N = J · critPastLaw`. -/
theorem lintegral_critN_regen
    {ξ : ℝ} (hξ : 0 < ξ) (T : ℝ≥0) {K : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
        K (stopAt T X, LBMHigherDim.DMS.realShift T X) ∂(critPastLaw ξ) =
      ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
        ∫⁻ B, K (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw ∂(critPastLaw ξ) :=
  lintegral_critN_regen_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u) hξ T hK

/-- **CD-R Lemma R3.2, product form**, unconditional:
`N(F(X|_T) · H(X_{T+·} − X_T)) = E_W[F(B|_T)] · N(H)` for measurable `F, H ≥ 0`. -/
theorem lintegral_critN_regen_mul
    {ξ : ℝ} (hξ : 0 < ξ) (T : ℝ≥0) {F H : C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) (hH : Measurable H) :
    ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
        (F (stopAt T X) * H (LBMHigherDim.DMS.realShift T X)) ∂(critPastLaw ξ) =
      (∫⁻ B, F (stopAt T B) ∂BouRabeeGwynne.realWienerLaw) *
        ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) * H X ∂(critPastLaw ξ) :=
  lintegral_critN_regen_mul_of (@fun _ _ _ _ hξ' _ hG' u => map_uShift_critLaw hξ' hG' u) hξ T hF hH

end CriticalCase.CD.Radial
