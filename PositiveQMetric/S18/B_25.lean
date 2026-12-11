import PositiveQMetric.S18.B_Inputs
import PositiveQMetric.S18.B_24
import PositiveQMetric.S01.Scaling

/-!
# SV-18.25: all-pairs scalar equality and the same-event Weyl extension

Proposition 13.31, paper text lines 4388–4512; corrected blueprint SV-18.25.
The basic interfaces expose SV-18.13 and SV-18.24 as named inputs. The final
assembly `s18_scalar_unique_of_predecessors` consumes the checked SV-18.24 and
SV-18.23 providers and leaves only earlier-step inputs (SV-18.2–SV-18.22,
Definition 1.1(iii)) explicit. No unconditional canonical/strong assignment
theorem is claimed.
Infinite distances are kept in ENNReal throughout.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The two optimal comparison bounds squeeze on the original common event.
There is no intersection indexed by point pairs. -/
theorem s18_scalar_equality_of_optimal_inputs {X Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric X) {c C : ℝ}
    (hbounds : S18OptimalComparisonBoundsInput P D E c C)
    (hequal : S18OptimalConstantsEqualInput c C) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P, ∀ x y,
      E ω (x, y) = ENNReal.ofReal a * D ω (x, y) := by
  refine ⟨C, hequal ▸ hbounds.1, ?_⟩
  filter_upwards [hbounds.2.2] with ω hω
  intro x y
  exact le_antisymm (hω x y).2 (hequal ▸ (hω x y).1)

/-- Same base-field event, simultaneously for every continuous perturbation.
The deterministic multiplier is the same as for the unperturbed metrics. -/
theorem s18_scalar_equality_all_continuous_perturbations {X Ω : Type*}
    [TopologicalSpace X] [MeasurableSpace Ω] (P : Measure Ω)
    (D E : Ω → ExtMetric X) (Df Ef : Ω → C(X, ℝ) → ExtMetric X)
    (ξ : ℝ) {c C : ℝ}
    (hbounds : S18OptimalComparisonBoundsInput P D E c C)
    (hequal : S18OptimalConstantsEqualInput c C)
    (hDweyl : S18SimultaneousWeylInput P ξ D Df)
    (hEweyl : S18SimultaneousWeylInput P ξ E Ef) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P,
      (∀ x y, E ω (x, y) = ENNReal.ofReal a * D ω (x, y)) ∧
      ∀ (f : C(X, ℝ)) (x y : X),
        Ef ω f (x, y) = ENNReal.ofReal a * Df ω f (x, y) := by
  obtain ⟨a, ha, hscalar⟩ := s18_scalar_equality_of_optimal_inputs P D E hbounds hequal
  refine ⟨a, ha, ?_⟩
  filter_upwards [hscalar, hDweyl, hEweyl] with ω hω hDw hEw
  refine ⟨hω, ?_⟩
  intro f x y
  have hmetric : E ω = (D ω).scale a ha := by
    apply ExtMetric.ext
    rintro ⟨x, y⟩
    exact hω x y
  rw [hEw, hDw, hmetric]
  exact (D ω).weightedDistOn_scale a ha _ univ x y

/-- Assembly of SV-18.24–SV-18.25: the optimal-constant equality is proved
inside this theorem from the earlier density/suppression conclusions.
The probability-one conclusion includes all continuous Weyl perturbations. -/
theorem s18_scalar_unique_of_density_and_suppression {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (Df Ef : Ω → C(Space d, ℝ) → ExtMetric (Space d))
    (ξ : ℝ) {c C aUp AUp pUp aRev ARev pRev : ℝ}
    (hbounds : S18OptimalComparisonBoundsInput P D E c C)
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hoptUp : S18OptimalBufferedWitnessInput P D E s C)
    (hoptRev : S18OptimalBufferedWitnessInput P E D s c⁻¹)
    (hdensityUp : S18UniformCappedDensityInput P D E s C aUp AUp pUp)
    (hdensityRev : S18UniformCappedDensityInput P E D s c⁻¹ aRev ARev pRev)
    (hbufferRev : S18CappedToBufferedInput P E D s c⁻¹ ARev pRev)
    (hsuppression : ∀ b₂ : ℝ, C⁻¹ < b₂ → c⁻¹ / 2 ≤ b₂ → b₂ < c⁻¹ →
      S18FixedThresholdSuppressionInput P D E s C AUp pUp ARev pRev b₂)
    (hDweyl : S18SimultaneousWeylInput P ξ D Df)
    (hEweyl : S18SimultaneousWeylInput P ξ E Ef) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P,
      (∀ x y, E ω (x, y) = ENNReal.ofReal a * D ω (x, y)) ∧
      ∀ (f : C(Space d, ℝ)) (x y : Space d),
        Ef ω f (x, y) = ENNReal.ofReal a * Df ω f (x, y) := by
  have hequal := s18_optimal_constants_equal P D E s hbounds.1 hbounds.2.1
    haUp haAUp hpUp haRev haARev hpRev hoptUp hoptRev hdensityUp hdensityRev
    hbufferRev hsuppression
  exact s18_scalar_equality_all_continuous_perturbations P D E Df Ef ξ
    hbounds hequal hDweyl hEweyl

open HigherDimLQGMetric in
/-- Proposition 13.31 (SV-18.23–SV-18.25 assembled) from earlier-step inputs
only. Compared with `s18_scalar_unique_of_density_and_suppression`, the
SV-18.23 suppression is no longer an input: for every inner reverse threshold
`b₂` it is proved by `s18_fixed_threshold_suppression_of_predecessors` from the
conjunction `S18SuppressionPredecessors` of the named SV-18.3–SV-18.22 inputs
(with the fixed index shift of SV-18.24 retained and SV-18.22 applied through
the landed Gaussian helpers). One deterministic multiplier, one probability-one
event, all pairs (infinite distances included) and every continuous Weyl
perturbation. -/
theorem s18_scalar_unique_of_predecessors {d : ℕ} (hd : 2 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (ι β L : Type*)
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    (Df Ef : Ω → C(Space d, ℝ) → ExtMetric (Space d))
    (ξ : ℝ) {c C aUp AUp pUp aRev ARev pRev : ℝ}
    (hbounds : S18OptimalComparisonBoundsInput P D E c C)
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hoptUp : S18OptimalBufferedWitnessInput P D E s C)
    (hoptRev : S18OptimalBufferedWitnessInput P E D s c⁻¹)
    (hdensityUp : S18UniformCappedDensityInput P D E s C aUp AUp pUp)
    (hdensityRev : S18UniformCappedDensityInput P E D s c⁻¹ aRev ARev pRev)
    (hbufferRev : S18CappedToBufferedInput P E D s c⁻¹ ARev pRev)
    (hpred : ∀ b₂ : ℝ, C⁻¹ < b₂ → c⁻¹ / 2 ≤ b₂ → b₂ < c⁻¹ →
      S18SuppressionPredecessors ι β L P h D E s C AUp pUp ARev pRev b₂)
    (hDweyl : S18SimultaneousWeylInput P ξ D Df)
    (hEweyl : S18SimultaneousWeylInput P ξ E Ef) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P,
      (∀ x y, E ω (x, y) = ENNReal.ofReal a * D ω (x, y)) ∧
      ∀ (f : C(Space d, ℝ)) (x y : Space d),
        Ef ω f (x, y) = ENNReal.ofReal a * Df ω f (x, y) :=
  s18_scalar_unique_of_density_and_suppression P D E s Df Ef ξ hbounds
    haUp haAUp hpUp haRev haARev hpRev hoptUp hoptRev hdensityUp hdensityRev hbufferRev
    (fun b₂ h₁ h₂ h₃ => s18_fixed_threshold_suppression_of_predecessors hd P h hh ι β L
      D E s hpUp (hpred b₂ h₁ h₂ h₃))
    hDweyl hEweyl

end PositiveQMetric

#print axioms PositiveQMetric.s18_scalar_equality_of_optimal_inputs
#print axioms PositiveQMetric.s18_scalar_equality_all_continuous_perturbations
#print axioms PositiveQMetric.s18_scalar_unique_of_density_and_suppression
#print axioms PositiveQMetric.s18_scalar_unique_of_predecessors
