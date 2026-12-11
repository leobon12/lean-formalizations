import PositiveQMetric.S01.Epigraph
import PositiveQMetric.S01.Scaling
import PositiveQMetric.Field.Mollifier
import HigherDimLQGMetric.Field.LGFPlusCont
import HigherDimLQGMetric.Frozen.RestrictTo
import HigherDimLQGMetric.Frozen.AffineComp

/-!
# The five strong-assignment axioms and a common Weyl event

SV-01.4 and the Weyl-event argument of SV-01.21; Definition 1.1,
(1.3)–(1.5), paper text lines 117–142, and (1.9), lines 162–165.
All metric and distribution carriers are shared with V-0 and F-0. The
locality and similarity events have the deterministic parameters outside
the almost-sure quantifier. Weyl scaling has every continuous function
inside one almost-sure event, including unbounded functions.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- Definition 1.1, at arbitrary fixed positive parameters `ξ,Q`. This is
the source predicate; it contains no existence or uniqueness theorem. -/
structure IsStrongAssignment (d : ℕ) (ξ Q : ℝ)
    (A : Distribution d → LSCMetric (Space d)) : Prop where
  xi_pos : 0 < ξ
  q_pos : 0 < Q
  measurable : Measurable A
  length : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ᵐ ω ∂P, (A (g ω)).toExtMetric.IsLength
  locality : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ U : Opens (Space d),
        ∃ F : HigherDimLQGMetric.DistOn U → (U × U → ℝ≥0∞),
          Measurable F ∧ ∀ᵐ ω ∂P, ∀ p : U × U,
            (A (g ω)).toExtMetric.internal U p = F (HigherDimLQGMetric.restrictTo U (g ω)) p
  weyl : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ᵐ ω ∂P, ∀ f : C(Space d, ℝ), ∀ x y : Space d,
        A (HigherDimLQGMetric.addFun (g ω) f) (x, y) =
          (A (g ω)).toExtMetric.weightedDistOn
            (fun z => Real.exp (ξ * f z)) univ (x, y)
  covariance : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ (r : ℝ), 0 < r → ∀ z : Space d, ∀ᵐ ω ∂P, ∀ x y : Space d,
        A (g ω) (r • x + z, r • y + z) =
          A (HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r z (g ω))
            (Q * Real.log r)) (x, y)
  continuum_finite :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Ω → Distribution d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ U : Opens (Space d), IsConnected (U : Set (Space d)) →
      ∀ K₁ K₂ : Set (Space d), IsCompact K₁ → IsCompact K₂ →
        IsConnected K₁ → IsConnected K₂ → K₁.Nontrivial → K₂.Nontrivial →
        K₁ ⊆ U → K₂ ⊆ U → Disjoint K₁ K₂ →
          ∀ᵐ ω ∂P, (⨅ x ∈ K₁, ⨅ y ∈ K₂,
            internalEDist ((A (g ω)).toExtMetric.pt '' (U : Set (Space d)))
              ((A (g ω)).toExtMetric.pt x) ((A (g ω)).toExtMetric.pt y)) < ⊤

/-- The same scalar and the same probability-one event extend a base-field
identity to every continuous Weyl perturbation. No uncountable intersection
of separately chosen perturbation events occurs. -/
theorem strongAssignment_commonWeylEvent {d : ℕ} {ξ Q : ℝ}
    {A B : Distribution d → LSCMetric (Space d)}
    (hA : IsStrongAssignment d ξ Q A) (hB : IsStrongAssignment d ξ Q B)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution d) (hg : HigherDimLQGMetric.IsLGFPlusCont g P)
    (c : ℝ) (hc : 0 < c)
    (hbase : ∀ᵐ ω ∂P, ∀ x y : Space d, B (g ω) (x, y) = ENNReal.ofReal c * A (g ω) (x, y)) :
    ∀ᵐ ω ∂P, ∀ f : C(Space d, ℝ), ∀ x y : Space d,
      B (HigherDimLQGMetric.addFun (g ω) f) (x, y) =
        ENNReal.ofReal c * A (HigherDimLQGMetric.addFun (g ω) f) (x, y) := by
  filter_upwards [hbase, hA.weyl P g hg, hB.weyl P g hg] with ω hω hAw hBw
  have hmetric : (B (g ω)).toExtMetric = ((A (g ω)).toExtMetric.scale c hc) := by
    apply ExtMetric.ext
    rintro ⟨x, y⟩
    exact hω x y
  intro f x y
  rw [hBw, hAw, hmetric]
  exact (A (g ω)).toExtMetric.weightedDistOn_scale c hc _ univ x y

#print axioms strongAssignment_commonWeylEvent

end PositiveQMetric
