import PositiveQMetric.Metric.ContinuousWeights
import PositiveQMetric.Metric.Internal
import PositiveQMetric.S12.Inputs
import Mathlib.Topology.UniformSpace.UniformConvergence
import PositiveQMetric.S16.Inputs
import PositiveQMetric.S15.GeometryInputs

/-!
# Named upstream inputs consumed by SV-17

These propositions are explicit, source-level obligations from earlier sections;
they are not conclusions about finite networks or universal working events.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PositiveQMetric.S17

/-- SV-11.20, Lemma 12.9, in the clipped geometry retained by SV-12.8,
Lemma 12.14 (paper text lines 2372–2382 and 2520–2546). A successful
clipped annulus connects every pair of actual finite crossing arms in the
closed collector exterior, with the fixed symmetric connector constant.
This records the earlier all-arm event; no contact-chart conclusion is an
assumption. -/
def ClippedSymmetricConnectorInput {d : ℕ} {Λ : Type*}
    (E : ExtMetric (Space d)) (V : RationalCube d)
    (geometry : Λ → S16ClippedAnnulusGeometry d) (good : Set Λ) (C0 : ℝ) : Prop :=
  ∀ l ∈ good,
    S15.AllArmAnnulus E
      {z | (geometry l).radial z ≤ (geometry l).innerRadius}
      {z | (geometry l).radial z < (geometry l).outerRadius}
      (geometry l).working V.openSetᶜ C0

/-- SV-11.16, Proposition 12.7, text lines 2345–2352: every nonsingular endpoint
has arbitrarily short actual internal access to a rational point in each open
neighborhood. In the application `Q` is the existing rational-coordinate set. -/
def LocalRationalAccessInput {X : Type*} [TopologicalSpace X]
    (D : ExtMetric X) (Q : Set X) : Prop :=
  ∀ (U : Set X), IsOpen U → ∀ (x : X) (hx : x ∈ U), D.Nonsingular x →
    ∀ η : ℝ, 0 < η → ∃ (q : X) (hq : q ∈ U), q ∈ Q ∧
      D.internal U (⟨x, hx⟩, ⟨q, hq⟩) < ENNReal.ofReal η

/-- Reuse adapter to the already registered concrete SV-11.16 input consumed
by §12. No new rational point definition is introduced. -/
theorem localRationalAccessInput_of_sv12 {d : ℕ}
    (D : ExtMetric (Space d)) (h : LocalIntrinsicRationalDensityInput D) :
    LocalRationalAccessInput D (Set.range (HigherDimLFPP.ratPt (d := d))) := by
  intro U hU x hx hns η hη
  obtain ⟨q, hq, hcost⟩ := h U hU x hx hns η hη
  exact ⟨HigherDimLFPP.ratPt q, hq, ⟨q, rfl⟩, hcost⟩

/-- SV-11.19 / SV-12.12, Lemma 12.8 and Proposition 12.16, text lines 2355–2375,
2575–2590: buffered recovery of a finite path, keeping rational endpoints fixed,
simultaneously for any finite list of positive continuous weights. The weak-pair
application requires Proposition 13.11 for the original weak-metric sequence;
this input is not restricted to a diagonal LFPP sequence. -/
def RationalBufferedWeightedRecoveryInput {X : Type*} [MetricSpace X]
    (Dn : ℕ → ExtMetric X) (D : ExtMetric X) (Q : Set X) : Prop :=
  ∀ (P : ℝ → X), D.IsCurve P 0 1 → ContinuousOn P (Icc 0 1) →
    D.len P 0 1 < ∞ → P 0 ∈ Q → P 1 ∈ Q →
    ∀ (U : Set X), IsOpen U → MapsTo P (Icc 0 1) U →
    ∀ (m : ℕ) (w : Fin m → PositiveWeight X),
      ∃ Pn : ℕ → ℝ → X,
        (∀ n, (Dn n).IsCurve (Pn n) 0 1 ∧ ContinuousOn (Pn n) (Icc 0 1) ∧
          Pn n 0 = P 0 ∧ Pn n 1 = P 1 ∧ MapsTo (Pn n) (Icc 0 1) U) ∧
        TendstoUniformlyOn Pn P atTop (Icc 0 1) ∧
        Tendsto (fun n => (Dn n).len (Pn n) 0 1) atTop (𝓝 (D.len P 0 1)) ∧
        ∀ k, Tendsto (fun n => (Dn n).weightedLen (w k) (Pn n) 0 1) atTop
          (𝓝 (D.weightedLen (w k) P 0 1))

/-- SV-12.13, weighted intrinsic reconstruction (Proposition 12.11 and
Proposition 12.16, text lines 2491–2517, 2575–2618): joint Borel actual weighted
internal endpoint costs. This is only the upstream conclusion consumed by
SV-17.20; no activity or restoration relation is assumed measurable. -/
def WeightedInternalEvaluationInput {S X : Type*} [MeasurableSpace S]
    [TopologicalSpace X] [MeasurableSpace X]
    (E : S → LSCMetric X) (w : X → ℝ) (U : Set X) : Prop :=
  Measurable (fun zxy : S × (X × X) =>
    (E zxy.1).toExtMetric.weightedDistOn w U zxy.2)

end PositiveQMetric.S17
