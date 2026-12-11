import ConformalDimension.Inputs.Dim2.Proper
import HigherDimLQGMetric.Sec10.Lemma101

/-!
# Properness and geodesics of strong metrics in every dimension `d ≥ 2` (blueprint D, Prop 2.1 (a); node D1.1b)

For `d ≥ 2`, `ξ > 0`, `Q > √(2d)` and a strong assignment `D` (`IsStrongExpMetric d ξ Q D`), for every whole-space
LGF `h`: almost surely `(ℝ^d, D_h)` is a proper metric space and any two points are joined by a geodesic.

Route: `D` is sharp weak (`HigherDimLQGMetric.lemma101`, `d ≥ 2`); for `d ≥ 3` HDM's `lemma27_proper` and
`lemma27_geodesic` (`HigherDimLQGMetric/Proper/Proper.lean:27, 90`); for `d = 2` their relaxed copies
`ConformalDimension.Dim2.lemma27_proper`, `Dim2.lemma27_geodesic` (ruling C5).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ConformalDimension

open MeasureTheory
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open LQGMetric.MetricGeometry

variable {d : ℕ}

/-- **Properness** (blueprint D, Proposition 2.1 (a)): for `d ≥ 2`, a strong metric with `√(2d) < Q` is almost
surely proper for every whole-space LGF. -/
theorem strong_proper (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : Real.sqrt (2 * d) < Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ProperSpace (D (h ω)).Space := by
  rcases (show d = 2 ∨ 3 ≤ d by omega) with - | h3
  · exact Dim2.lemma27_proper hd hξ hQ (lemma101 hd hξ hD) P h hh
  · exact lemma27_proper h3 hξ hQ (lemma101 hd hξ hD) P h hh

/-- **Geodesics** (blueprint D, Proposition 2.1 (a)): for `d ≥ 2`, a strong metric with `√(2d) < Q` almost surely
joins any two points by a geodesic, for every whole-space LGF. -/
theorem strong_geodesic (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : Real.sqrt (2 * d) < Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, ∃ (γ : ℝ → Rd d) (T : ℝ),
      γ 0 = x ∧ γ T = y ∧ IsGeodesicCurve ((D (h ω)).pt ∘ γ) 0 T := by
  rcases (show d = 2 ∨ 3 ≤ d by omega) with - | h3
  · exact Dim2.lemma27_geodesic hd hξ hQ (lemma101 hd hξ hD) P h hh
  · exact lemma27_geodesic h3 hξ hQ (lemma101 hd hξ hD) P h hh

/-- **Proposition 2.1 (a), properness and geodesics together**: for `d ≥ 2`, `ξ > 0`, `√(2d) < Q`, a strong metric,
and every whole-space LGF `h`, almost surely `(ℝ^d, D_h)` is proper and any two points are joined by a geodesic. -/
theorem strong_proper_geodesic (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : Real.sqrt (2 * d) < Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ProperSpace (D (h ω)).Space ∧ ∀ x y : Rd d, ∃ (γ : ℝ → Rd d) (T : ℝ),
      γ 0 = x ∧ γ T = y ∧ IsGeodesicCurve ((D (h ω)).pt ∘ γ) 0 T := by
  filter_upwards [strong_proper hd hξ hQ hD P h hh, strong_geodesic hd hξ hQ hD P h hh]
    with ω h₁ h₂
  exact ⟨h₁, h₂⟩

end ConformalDimension
