import PositiveQMetric.S12.OriginalSpaceReconstruction
import PositiveQMetric.S12.B_21_Assignment
import PositiveQMetric.Interfaces.I10Adapters

/-!
# SV-12.21: one local Borel assignment with simultaneous Weyl scaling

Proposition 12.18's Borel/local/Weyl conclusion, paper pp. 50–51, text lines
2682–2730: "It admits one Borel assignment on the base field plus continuous
perturbations, with actual intrinsic locality and simultaneous Weyl scaling."

This file closes the two conditional inputs of the backward assembly
`S12.Backward.exists_borel_assignment_of_weighted_buffered_inputs`
(PR-SV-12-B):

* `WeightedIntrinsicEnvelopeInput` is SV-12.13, through the proved adapter
  `Interfaces.i10_weightedEnvelope_of_geometry` (which applies
  `weighted_intrinsic_eq_rationalEnvelope`);
* `OriginalSpaceWeightedBufferedInput` is SV-12.18's last clause, proved in
  `originalSpaceWeightedBuffered_of_epigraph` from the original-space epigraph
  and rational-array convergence of the normalized prelimit metrics of `h`.

The remaining hypotheses are per-field conclusions of other parts: the
Proposition 12.7 / Lemma 12.10 geometry of the limit (SV-11.14–SV-11.16,
SV-11.23), the original-space convergence on the good event (SV-12.18, from
the noise-graph premise of ruling Q6 through `exists_field_borel_version_of_noise_graph_limit`),
and the deterministic rational-link recovery (SV-11.18–SV-11.19).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The original-space good-field predicate of SV-12.18 for one base field:
the limit metric has the Proposition 12.7 / Lemma 12.10 properties, and the
normalized prelimit metrics of this same `h` converge epigraphically to it,
jointly with every rational pair distance (12.4). -/
def OriginalSpaceGoodField {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε b : ℕ → Scale)
    (h : Distribution d) (D : LSCMetric (Space d)) : Prop :=
  LengthMetricInput D.toExtMetric ∧ MetricBallsBoundedInput D.toExtMetric ∧
  LocalIntrinsicRationalDensityInput D.toExtMetric ∧
  BoundedPathGermAccessInput D.toExtMetric ∧
  EpigraphConvergenceInput (fun n => normalizedApproximation ξ ρ (ε n) (b n) h)
    D.toExtMetric ∧
  ∀ p q : Fin d → ℚ,
    D.toExtMetric (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ∞ ∧
    Tendsto (fun n => normalizedApproximation ξ ρ (ε n) (b n) h
        (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
      (𝓝 (D.toExtMetric (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)))

/-- On a good field both backward inputs hold, for the canonical continuity
proof of the limit's ambient identity. -/
theorem backward_inputs_of_originalSpaceGoodField {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (h : Distribution d) (D : LSCMetric (Space d))
    (hgood : OriginalSpaceGoodField ξ ρ ε b h D) (hlink : RationalLinkRecoveryInput d) :
    ∃ hc : Continuous D.toExtMetric.val,
      LengthMetricInput D.toExtMetric ∧
      S12.Backward.WeightedIntrinsicEnvelopeInput D hc ∧
      S12.Backward.OriginalSpaceWeightedBufferedInput ξ ρ ε b h D hc := by
  obtain ⟨hlen, hb, hdens, hgerm, hepi, hrat⟩ := hgood
  let hc := sv12_continuous_val D hb
  exact ⟨hc, hlen, Interfaces.i10_weightedEnvelope_of_geometry D hlen hb hdens hgerm hc,
    originalSpaceWeightedBuffered_of_epigraph ξ ρ ε b hε h D hc hlen hb hdens hepi hrat hlink⟩

/-- **SV-12.21 (Proposition 12.18, Borel/local/Weyl conclusion).** Along the
deterministic subsequence `ε` with normalizers `b`, suppose that almost every
base field (under any law `μ` of the field) is good on the original space
for a base metric `baseMetric h`. Then one Borel rule `A`, defined on every
distribution by the literal buffered LFPP formula and the countable metric
tests, satisfies on one probability-one event, simultaneously for every
continuous `f`: `A_{h+f} = e^{ξf}·D_h`, the length property, actual intrinsic
locality (every intrinsic distance of `A_{h+f}` in an open `U` is the relative
rational envelope of the literal local formula of `h+f` in `U`), and the
simultaneous Weyl rule `A_{h+f+t} = e^{ξt}·A_{h+f}` for every continuous `t`. -/
theorem exists_borel_assignment_of_originalSpace_event {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (μ : Measure (Distribution d)) (baseMetric : Distribution d → LSCMetric (Space d))
    (hgood : ∀ᵐ h ∂μ, OriginalSpaceGoodField ξ ρ ε b h (baseMetric h))
    (hlink : RationalLinkRecoveryInput d) :
    ∃ A : Distribution d → LSCMetric (Space d),
      @Measurable _ _ _ (S12.Backward.metricEpigraphMeasurableSpace _) A ∧
      ∀ᵐ h ∂μ, ∀ f : C(Space d, ℝ),
        (A (HigherDimLQGMetric.addFun h f) : Space d × Space d → ℝ≥0∞) =
          (baseMetric h).toExtMetric.weylScale ξ f ∧
        (A (HigherDimLQGMetric.addFun h f)).toExtMetric.IsLength ∧
        (∀ (U : Set (Space d)), IsOpen U → ∀ p : U × U,
          (A (HigherDimLQGMetric.addFun h f)).toExtMetric.internal U p =
            S12.Backward.localRationalEnvelope U
              (S12.Backward.bufferedLFPPArray ξ ρ ε b U (HigherDimLQGMetric.addFun h f))
              (p.1, p.2)) ∧
        (∀ t : C(Space d, ℝ),
          (A (HigherDimLQGMetric.addFun (HigherDimLQGMetric.addFun h f) t) :
            Space d × Space d → ℝ≥0∞) =
              (A (HigherDimLQGMetric.addFun h f)).toExtMetric.weylScale ξ t) := by
  apply S12.Backward.exists_borel_assignment_of_weighted_buffered_inputs ξ ρ ε b μ baseMetric
  filter_upwards [hgood] with h hh
  exact backward_inputs_of_originalSpaceGoodField ξ ρ ε b hε h (baseMetric h) hh hlink

/-- **SV-12.21, locality.** For every fixed deterministic open `U` there is one
Borel rule of the input restriction to `U` computing the actual intrinsic
metric `A_{h+f}^U` on every good base field `h` and every continuous `f`
(the literal local buffered formula only uses `g|U`). -/
theorem intrinsic_local_rule_of_originalSpace_event {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε b : ℕ → Scale) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0))
    (hlink : RationalLinkRecoveryInput d) (U : TopologicalSpace.Opens (Space d)) :
    ∃ F : HigherDimLQGMetric.DistOn U → Appendix.EpigraphFun (S12.EuclideanPair d),
      @Measurable _ _ _ (borel _) F ∧
      ∀ (h : Distribution d) (D : LSCMetric (Space d)),
        OriginalSpaceGoodField ξ ρ ε b h D →
        ∀ (f : C(Space d, ℝ)) (p : U × U),
          (S12.Backward.borelAssignment ξ ρ ε b
              (HigherDimLQGMetric.addFun h f)).toExtMetric.internal U p =
            F (HigherDimLQGMetric.restrictTo U (HigherDimLQGMetric.addFun h f))
              (WithLp.toLp 2 (p.1, p.2)) := by
  obtain ⟨F, hF, hFeq⟩ := S12.Backward.exists_borel_intrinsic_restriction_rule ξ ρ ε b hε U
  refine ⟨F, hF, fun h D hgood f p => ?_⟩
  obtain ⟨hc, _, henv, hbuffer⟩ :=
    backward_inputs_of_originalSpaceGoodField ξ ρ ε b hε h D hgood hlink
  exact hFeq h D hc henv hbuffer f p

end PositiveQMetric

#print axioms PositiveQMetric.backward_inputs_of_originalSpaceGoodField
#print axioms PositiveQMetric.exists_borel_assignment_of_originalSpace_event
#print axioms PositiveQMetric.intrinsic_local_rule_of_originalSpace_event
