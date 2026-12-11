import PositiveQMetric.Metric.Internal
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import LQGMetric.Prob.PolishContinuousMap

/-!
# Explicit earlier-step inputs for the backward SV-17 prover

SV-17.20--21, Lemma 13.26, paper pp. 75--76, lines 4007--4053.
These are conditional interfaces, not proved exports of the producing steps.
The local data carrier is a parameter until the actual Appendix A.4 carrier
and its local intrinsic-array realization are available.
-/

noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric.S17

/-- Actual intrinsic endpoint cost, allowing arbitrary ambient endpoints.
This is precisely the library's infimum over metric-continuous paths in the
buffer, including the value infinity when there is no admissible path. -/
def restorationEndpointCost {X : Type*} (E : ExtMetric X) (U : Set X)
    (x y : X) : ℝ≥0∞ :=
  LQGMetric.MetricGeometry.internalEDist (E.pt '' U) (E.pt x) (E.pt y)

/-- SV-17.20 / 12.11: the actual intrinsic distances are Borel functions of
the local metric data and their endpoints, by rational reconstruction. -/
def LocalIntrinsicEvaluationInput {S X : Type*} [MeasurableSpace S]
    [MeasurableSpace X] (E : S → ExtMetric X) (buffers : ℕ → Set X) : Prop :=
  ∀ k, Measurable (fun z : S × (X × X) =>
    restorationEndpointCost (E z.1) (buffers k) z.2.1 z.2.2)

/-- SV-17.20: on a locally admissible path, endpoint intrinsic distance is
continuous along the path when both endpoints stay inside its open buffer.
Only interior time pairs are used in restoration rationalization. -/
def LocalEndpointContinuityInput {S X : Type*} [TopologicalSpace X]
    (E : S → ExtMetric X) (buffers : ℕ → Set X)
    (admissible : Set (S × C(unitInterval, X))) : Prop :=
  ∀ z ∈ admissible, ∀ k, ∀ s t : ℝ,
    s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
    IccExtend zero_le_one z.2 s ∈ buffers k →
    IccExtend zero_le_one z.2 t ∈ buffers k →
    ContinuousAt (fun st : ℝ × ℝ => restorationEndpointCost (E z.1) (buffers k)
      (IccExtend zero_le_one z.2 st.1) (IccExtend zero_le_one z.2 st.2)) (s, t)

/-- SV-17.20: finite-path local admissibility (local rectifiability and the
local budget bound) is Borel in the local metric data and curve code. -/
def LocalAdmissibilityBorelInput {S X : Type*} [MeasurableSpace S]
    [TopologicalSpace X] [MeasurableSpace C(unitInterval, X)]
    (admissible : Set (S × C(unitInterval, X))) : Prop :=
  MeasurableSet admissible

end PositiveQMetric.S17
