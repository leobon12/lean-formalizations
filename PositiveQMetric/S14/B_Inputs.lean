import PositiveQMetric.Metric.LowerSemicontinuous
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import PositiveQMetric.Assembly.Vocab

/-!
# Backward dependencies for SV-14

These are explicitly conditional interfaces, not providers of their producing
steps. The reverse packet may use the exact conclusion of an unfinished earlier
step. In particular the constant in SV-14.18 is chosen before the profile bound.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric.S14

/-- SV-14.18: for every `0 < δ ≤ 1`, a deterministic positive `Cδ`, independent
of `Rstar`, compares the metrics whenever arbitrarily large blocks have at least
`δ n` levels with `cE (2⁻ᵐ) / cD (2⁻ᵐ) ≤ Rstar`. The conclusion holds on one
probability-one event simultaneously at all pairs. The earlier geometric and
probabilistic hypotheses belong to the producer of this input. -/
def ProfileDenseComparisonInput {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D E : Ω → ExtMetric X) (cD cE : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ Cδ : ℝ, 0 < Cδ ∧
    ∀ Rstar : ℝ, 0 < Rstar →
      (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        δ * (n : ℝ) ≤ ((Finset.Icc n (2 * n)).filter (fun m : ℕ =>
          cE ((2 : ℝ) ^ (-(m : ℝ))) / cD ((2 : ℝ) ^ (-(m : ℝ))) ≤ Rstar)).card) →
      ∀ᵐ ω ∂μ, ∀ x y : X,
        E ω (x, y) ≤ ENNReal.ofReal (Cδ * Rstar) * D ω (x, y)

/-- A.2 and its §12 transfer: an actual closed-constrained crossing is Borel
as a function of a Borel metric rule. `U` is the fixed closed constraint and
`K₁,K₂` are its compact boundary endpoint sets in the source application. -/
def ClosedCrossingBorelInput (p : Assembly.Parameters)
    (U K₁ K₂ : Set (Space p.d)) : Prop :=
  ∀ E : Assembly.Rule p, Assembly.BorelRule E →
    Measurable (fun g : Distribution p.d => Assembly.internalSetDist (E g) U K₁ K₂)

/-- Uniform normalized crossing lower/upper quantiles from 11.1/§12, used in
SV-14.20–21. These are the literal actual constrained crossings in the dilated
fixed template, with the same sphere-average factor as the blueprint. -/
def CanonicalCrossingQuantilesInput
    {Ω : Type} [MeasurableSpace Ω] (p : Assembly.Parameters)
    (μ : Measure Ω) (h : Ω → Distribution p.d) (E : Assembly.Rule p)
    (cE : ℝ → ℝ) (U K₁ K₂ : Set (Space p.d)) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ r : Scale,
    (3 / 4 : ℝ≥0∞) ≤ μ {ω |
      ENNReal.ofReal (a * cE r.1 *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (h ω) r.1 0)) ≤
      Assembly.internalSetDist (E (h ω)) ((fun x => r.1 • x) '' U)
        ((fun x => r.1 • x) '' K₁) ((fun x => r.1 • x) '' K₂)} ∧
    (3 / 4 : ℝ≥0∞) ≤ μ {ω |
      Assembly.internalSetDist (E (h ω)) ((fun x => r.1 • x) '' U)
        ((fun x => r.1 • x) '' K₁) ((fun x => r.1 • x) '' K₂) ≤
      ENNReal.ofReal (b * cE r.1 *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (h ω) r.1 0))}

/-- SV-14.18 in its strong-competitor branch: each strong `D` has the density
comparison conclusion, using its exact power profile and canonical `E`'s raw
profile. Constants may depend on `D`; for each `D` they are independent of the
profile bound `Rstar`, as in `ProfileDenseComparisonInput`. -/
def StrongProfileDenseComparisonInput
    {Ω : Type} [MeasurableSpace Ω] (p : Assembly.Parameters)
    (μ : Measure Ω) (h : Ω → Distribution p.d) (E : Assembly.Rule p)
    (cE : ℝ → ℝ) : Prop :=
  ∀ D : Assembly.Rule p, Assembly.Strong p D →
    ProfileDenseComparisonInput μ (fun ω => (D (h ω)).toExtMetric)
      (fun ω => (E (h ω)).toExtMetric) (fun r => r ^ (p.ξ.1 * Assembly.Q p)) cE

end PositiveQMetric.S14
