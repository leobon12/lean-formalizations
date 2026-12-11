/- Paper p.4, lines 144–170, Theorem 1.2, displays (1.6)–(1.9);
p.3, lines 89–136, (1.1)–(1.5); p.7, lines 352–369, (2.7)–(2.9).
All numerical and metric conclusions below share one q and one assignment D. -/
import PositiveQMetric.Frozen.UpperExponent
import PositiveQMetric.Frozen.IsStrongAssignment
import PositiveQMetric.StatementProvider.Theorem12

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.STMTREC

/-- Theorem 1.2 in full. The sole mathematical premise is Q(ξ)>0, in addition
to the source data d≥3, ξ>0 and the fixed mollifier carried by `p`.
The real value of the upper exponent is a conclusion. No interface, metric,
convergence, or exponent-existence hypothesis is supplied.
This frozen proof hole is unavailable to production code. -/
-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem theorem12 (p : Assembly.Parameters) (hQ : 0 < upperExponent p) :
    ∃ q : Scale, upperExponent p = (q.1 : EReal) ∧
      Tendsto (fun ε : Scale => Real.log (Assembly.a p ε) / Real.log ε.1)
        Assembly.smallScales (𝓝 (1 - p.ξ.1 * q.1)) ∧
      (∀ r : Scale, Tendsto
        (fun ε : Scale => Assembly.a p (Assembly.mulScale r ε) / Assembly.a p ε)
        Assembly.smallScales (𝓝 (r.1 ^ (1 - p.ξ.1 * q.1)))) ∧
      ∃ D : Assembly.Rule p,
        IsStrongAssignment p q D ∧
        Assembly.Normalized D ∧
        Assembly.JointConvergence p D ∧
        Assembly.ReferenceConvergence p D ∧
        (AEMeasurable (Assembly.reference D) (HigherDimLQGMetric.normLGFLaw p.d) ∧
          (∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
            0 < Assembly.reference D h ∧ Assembly.reference D h < ∞) ∧
          (∀ t : ℝ≥0∞, HigherDimLQGMetric.normLGFLaw p.d
            {h | Assembly.reference D h = t} = 0) ∧
          ∀ m : ℝ≥0∞, SupercriticalLQGUniqueness.IsMedian
            (HigherDimLQGMetric.normLGFLaw p.d) (Assembly.reference D) m ↔ m = 1) ∧
        (∀ E : Assembly.Rule p, IsStrongAssignment p q E →
          (∃ c : ℝ, 0 < c ∧ Assembly.WeylEquivalent E D c) ∧
          (Assembly.Normalized E → Assembly.WeylEquivalent E D 1)) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
          (∀ᵐ ω ∂P, Assembly.OneCompleteGeodesicComponent (D (h ω)) ∧
            Assembly.BoundedSetsEuclideanBounded (D (h ω))) ∧
          ∀ (U : TopologicalSpace.Opens (Space p.d)),
            IsConnected (U : Set (Space p.d)) →
            ∀ (x y : Space p.d), x ∈ U → y ∈ U →
              ∀ᵐ ω ∂P, Assembly.internal (D (h ω)) U x y < ∞ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PositiveQMetric.StatementProvider.theorem12
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PositiveQMetric.STMTREC
-- FROZEN_ANCHOR_SUFFIX_END
