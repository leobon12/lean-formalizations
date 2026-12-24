import ThickPoints.HaZero
import ThickPoints.StatementCheckField
import HigherDimLQGMetric.Field.StandardBorel

/-!
# Step H0 for the field

* `ae_law_of_realization`: what holds almost surely for ONE pinned field on a standard Borel space holds almost surely for its law `normLGFLaw d`.
* `ae_every_field`: what holds almost surely for ONE field on a standard Borel space, and does not see additive constants, holds almost surely for `normLGFLaw d` and for every field on every probability space.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw addConst)

namespace ThickPoints.Ha

variable {d : ℕ}

/-- Distributions form a standard Borel space, so `StH0` applies with `Y = Distribution d`. -/
instance standardBorel_distribution : StandardBorelSpace (Distribution d) := HigherDimLQGMetric.standardBorelSpace_distOn (U := (⊤ : TopologicalSpace.Opens (Space d)))

theorem ae_law_of_realization (hd : 2 ≤ d) {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {h : X → Distribution d}
    (hh : HigherDimLQGMetric.IsNormalizedLGF h μ) {Φ : Distribution d → Prop} (H : ∀ᵐ x ∂μ, Φ (h x)) : ∀ᵐ g ∂normLGFLaw d, Φ g := by
  rw [← AlmostSureLFPP.ST.map_eq_normLGFLaw hd hh]
  exact ae_map_of_ae hh.1.measurable H

/-- No measurability of `Φ` is needed. -/
theorem ae_every_field (hd : 2 ≤ d) {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {h : X → Distribution d}
    (hh : IsLogField h μ) {Φ : Distribution d → Prop} (hinv : ∀ h c, Φ (addConst h c) → Φ h) (H : ∀ᵐ x ∂μ, Φ (h x)) :
    (∀ᵐ g ∂normLGFLaw d, Φ g) ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h' : Ω → Distribution d}, IsLogField h' P → ∀ᵐ ω ∂P, Φ (h' ω) := by
  have hn := (HigherDimLQGMetric.IsWholeSpaceLGF.wns_normalize hd hh).1
  have h1 := ae_law_of_realization hd hn (Φ := Φ) (H.mono fun x hx => hinv _ (-(-HigherDimLQGMetric.sphereAvg (h x) 1 0)) (by rwa [HigherDimLQGMetric.addConst_neg]))
  exact ⟨h1, fun hh' => ST.ae_field hd hinv h1 hh'⟩

end ThickPoints.Ha
