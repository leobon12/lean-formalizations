import PositiveQMetric.Appendix.A12Field
import PositiveQMetric.Appendix.A12Distance

/-!
# Appendix A.1–A.2: field coordinates and constrained distances

Source: `source/positive-q-metric-2026-11-16.pdf`, pp. 98–99,
text lines 5170–5244. The blueprint and source-fidelity findings are in
`blueprint/AP-A12.md`; exact status and reuse are in `planning/reports/AP-A12.md`.

A.1 is stated on the existing distribution/isonormal white-noise carriers.
A.2's compact assertions are fully generic in the ambient Hausdorff space and
metric parameter space. The abstract joint lsc evaluation hypothesis is the
lower-inequality part of epigraph convergence; recovery sequences are unused.

Corrected scope, authorized in the AP-A12 continuation: the actual open
internal-distance clause applies to bounded Euclidean open domains, or more
generally domains with compact closure. This covers every use in the paper.
Metric-continuous curves need not have compact Euclidean traces on unbounded
domains, so the printed compact-exhaustion argument does not prove its stated
unrestricted formulation. Arbitrary domains are also covered when the tested
metric topology controls the ambient topology. Open endpoint targets inside
a fixed compact path constraint remain unrestricted. See the report's
IMPRECISE finding and its citation-by-citation use audit.
-/

open MeasureTheory Set Topology
open scoped ENNReal

namespace PositiveQMetric.Appendix

/-- A.2 on the actual Euclidean carrier: bounded open domains need no
additional topology assumption. Compact exhaustion is constructed here. -/
theorem lemmaA2_euclidean_bounded_open_measurable {d : ℕ} {S : Type*}
    [TopologicalSpace S]
    [MeasurableSpace (S × (HigherDimLFPP.Rd d × HigherDimLFPP.Rd d))]
    [OpensMeasurableSpace (S × (HigherDimLFPP.Rd d × HigherDimLFPP.Rd d))]
    (m : S → EMetricSpace (HigherDimLFPP.Rd d))
    (hm : LowerSemicontinuous (fun p : S × (HigherDimLFPP.Rd d × HigherDimLFPP.Rd d) =>
      testedDistance (m p.1) p.2.1 p.2.2))
    {U : Set (HigherDimLFPP.Rd d)} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    Measurable (fun p : S × (HigherDimLFPP.Rd d × HigherDimLFPP.Rd d) =>
      testedInternalDistance (m p.1) U p.2.1 p.2.2) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  exact lemmaA2_bounded_open_internal_measurable m hm hb.isCompact_closure
    (CompactExhaustion.choice U)

/-- A.2's compact-curve open-domain infimum on a bounded Euclidean domain,
with the actual metric-continuous path definition and constructed exhaustion. -/
theorem lemmaA2_euclidean_bounded_open_curve_measurable {d : ℕ} {S T V : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace T] [CompactSpace T] [TopologicalSpace V] [CompactSpace V]
    (m : S → EMetricSpace (HigherDimLFPP.Rd d))
    (hm : LowerSemicontinuous (fun p : S × (HigherDimLFPP.Rd d × HigherDimLFPP.Rd d) =>
      testedDistance (m p.1) p.2.1 p.2.2))
    {U : Set (HigherDimLFPP.Rd d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (a : S × T → HigherDimLFPP.Rd d) (b : S × V → HigherDimLFPP.Rd d)
    (ha : Continuous a) (hb : Continuous b) :
    Measurable (fun s => ⨅ t, ⨅ v,
      testedInternalDistance (m s) U (a (s, t)) (b (s, v))) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  exact lemmaA2_bounded_open_curve_measurable m hm hUb.isCompact_closure
    (CompactExhaustion.choice U) a b ha hb

/-- The exit-infimum use of A.2 (source line 4353): an arbitrary Euclidean
open endpoint target, with connecting paths constrained to compact K. -/
theorem lemmaA2_euclidean_open_target_measurable {d : ℕ} {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (m : S → EMetricSpace (HigherDimLFPP.Rd d))
    (hm : LowerSemicontinuous (fun p : S × (HigherDimLFPP.Rd d × HigherDimLFPP.Rd d) =>
      testedDistance (m p.1) p.2.1 p.2.2))
    {K O : Set (HigherDimLFPP.Rd d)} (hK : IsCompact K) (hO : IsOpen O)
    (a : S → HigherDimLFPP.Rd d) (ha : Continuous a) :
    Measurable (fun s => ⨅ y : O,
      testedInternalDistance (m s) K (a s) (y : HigherDimLFPP.Rd d)) := by
  let : LocallyCompactSpace O := hO.locallyCompactSpace
  exact lemmaA2_compact_constraint_target_measurable m hm hK (CompactExhaustion.choice O) a ha

end PositiveQMetric.Appendix

#print axioms PositiveQMetric.Appendix.lemmaA1_complete_separable_model
#print axioms PositiveQMetric.Appendix.lemmaA1_countable_test_coordinates
#print axioms PositiveQMetric.Appendix.lemmaA1_retain_entire_field
#print axioms PositiveQMetric.Appendix.lemmaA1_continuous_perturbation
#print axioms PositiveQMetric.Appendix.lemmaA1_white_noise_model
#print axioms PositiveQMetric.Appendix.lemmaA1_white_noise_field_model
#print axioms PositiveQMetric.Appendix.constrainedSpeedInf_eq_internalEDist
#print axioms PositiveQMetric.Appendix.isClosed_constrained_speed_feasible
#print axioms PositiveQMetric.Appendix.lowerSemicontinuous_constrainedSpeedInf
#print axioms PositiveQMetric.Appendix.lowerSemicontinuous_iInf_compact_parameter
#print axioms PositiveQMetric.Appendix.testedInternalDistance_eq_speed
#print axioms PositiveQMetric.Appendix.lemmaA2_compact_internal_lsc
#print axioms PositiveQMetric.Appendix.lemmaA2_compact_internal_measurable
#print axioms PositiveQMetric.Appendix.continuous_ambient_of_compact_range
#print axioms PositiveQMetric.Appendix.ambientInternalDistance_eq_iInf_compact
#print axioms PositiveQMetric.Appendix.lemmaA2_compact_curve_lsc
#print axioms PositiveQMetric.Appendix.lemmaA2_compact_curve_measurable
#print axioms PositiveQMetric.Appendix.lemmaA2_ambient_internal_measurable
#print axioms PositiveQMetric.Appendix.lemmaA2_ambient_curve_measurable
#print axioms PositiveQMetric.Appendix.testedInternalDistance_eq_ambient_of_continuous
#print axioms PositiveQMetric.Appendix.testedInternalDistance_eq_ambient_of_compact_closure
#print axioms PositiveQMetric.Appendix.lemmaA2_bounded_open_internal_measurable
#print axioms PositiveQMetric.Appendix.lemmaA2_open_internal_measurable_of_continuous_ambient
#print axioms PositiveQMetric.Appendix.lemmaA2_bounded_open_curve_measurable
#print axioms PositiveQMetric.Appendix.lemmaA2_open_curve_measurable_of_continuous_ambient
#print axioms PositiveQMetric.Appendix.lemmaA2_euclidean_bounded_open_measurable
#print axioms PositiveQMetric.Appendix.lemmaA2_euclidean_bounded_open_curve_measurable
#print axioms PositiveQMetric.Appendix.testedInternalDistance_eq_iInf_compact_of_compact_closure
#print axioms PositiveQMetric.Appendix.lemmaA2_compact_constraint_target_measurable
#print axioms PositiveQMetric.Appendix.lemmaA2_euclidean_open_target_measurable
