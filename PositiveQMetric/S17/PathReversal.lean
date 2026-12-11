import HigherDimLQGMetric.Coord.RecoveryHelpers

/-!
# Weighted length of a reversed path (helper for SV-17.14 and SV-17.16)

SV-17.14 and SV-17.16 (Lemma 13.25 and Proposition 13.19, paper pp. 73–75,
text lines 3948–3981) concatenate an access path, a middle route and the
*reversal* of a second access path. The weighted cost of the reversal equals
the weighted cost of the original path. The library has the unweighted
statement `LQGMetric.MetricGeometry.pathLength_symm` and the weighted
reflection identity `HigherDimLQGMetric.weightedLength_comp_reflect`; this file
only combines the latter with `Path.extend_symm`.
-/

noncomputable section
set_option autoImplicit false

namespace PositiveQMetric.S17

/-- The weighted length of `γ.symm` equals that of `γ`. -/
theorem pathWeightedLength_symm {X : Type*} [PseudoEMetricSpace X] (w : X → ℝ)
    {x y : X} (γ : Path x y) :
    HigherDimLQGMetric.pathWeightedLength w γ.symm =
      HigherDimLQGMetric.pathWeightedLength w γ := by
  unfold HigherDimLQGMetric.pathWeightedLength
  rw [Path.extend_symm]
  simpa only [zero_add] using
    HigherDimLQGMetric.weightedLength_comp_reflect (w := w) (P := γ.extend) 0 1

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.pathWeightedLength_symm
