import PositiveQMetric.S01.Epigraph
import PositiveQMetric.S12.BridgedLFPPProbability
import PositiveQMetric.Assembly.Vocab

/-!
# A.2 for Borel rules: constrained internal distances are Borel functions of the field

The first block of the measurable output events of SV-18.19 (A.2, Lemma 13.26's
"universally measurable relations"; the selector plan in the report). For a Borel
rule `D` (`BorelRule`, the measurability field of `PreStrong`):

* `s18_measurable_rule`: `D` is a measurable map into `LSCMetric` with A.4's
  epigraph Borel structure (as `S01.measurable_rule_iff_borelRule`);
* `s18_lowerSemicontinuous_eval`: joint lower semicontinuity of `(M, (x,y)) ↦ M(x,y)`
  on `LSCMetric × (X × X)`;
* `s18_measurable_eval_rule`: `(g, (x,y)) ↦ D g (x,y)` is jointly Borel;
* `s18_measurable_internal_rule`: for compact `K` and `x y ∈ K`,
  `g ↦ (D g)[K](x,y)` is Borel (A.2, `lemmaA2_compact_internal_measurable`, through
  S12's tested-metric identification).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly

/-- The Borel σ-algebra on epigraph coordinates (as in `Assembly/Vocab.lean`). -/
local instance s18MeasEpi {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance s18LSCSecondCountable (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

/-- A Borel rule is a measurable map into `LSCMetric`. -/
theorem s18_measurable_rule {p : Parameters} {D : Rule p} (hD : BorelRule D) :
    Measurable D := by
  have hinst : (LSCMetric.instEpigraphMeasurableSpace : MeasurableSpace (LSCMetric (Space p.d))) =
      MeasurableSpace.comap LSCMetric.toEpigraph
        (borel (Appendix.EpigraphFun (Space p.d × Space p.d))) := borel_comap
  unfold BorelRule at hD
  rw [measurable_iff_comap_le, hinst, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp hD

/-- Joint lower semicontinuity of evaluation on `LSCMetric × (X × X)`. -/
theorem s18_lowerSemicontinuous_eval (d : ℕ) :
    LowerSemicontinuous (fun q : LSCMetric (Space d) × (Space d × Space d) => q.1 q.2) := by
  have hc : Continuous fun q : LSCMetric (Space d) × (Space d × Space d) =>
      (LSCMetric.toEpigraph q.1, q.2) :=
    (LSCMetric.isEmbedding_toEpigraph.continuous.comp continuous_fst).prodMk continuous_snd
  exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp hc

/-- Joint Borel measurability of the distances of a Borel rule. -/
theorem s18_measurable_eval_rule {p : Parameters} {D : Rule p} (hD : BorelRule D) :
    Measurable fun z : Distribution p.d × (Space p.d × Space p.d) =>
      (D z.1).toExtMetric z.2 :=
  (s18_lowerSemicontinuous_eval p.d).measurable.comp
    (((s18_measurable_rule hD).comp measurable_fst).prodMk measurable_snd)

/-- **A.2 for Borel rules**: compactly constrained internal distances are Borel
functions of the field. -/
theorem s18_measurable_internal_rule {p : Parameters} {D : Rule p} (hD : BorelRule D)
    {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) :
    Measurable fun g : Distribution p.d => (D g).toExtMetric.internal K (x, y) := by
  have hm : LowerSemicontinuous (fun q : LSCMetric (Space p.d) × (Space p.d × Space p.d) =>
      Appendix.testedDistance (lscEMetric q.1) q.2.1 q.2.2) :=
    (s18_lowerSemicontinuous_eval p.d).comp continuous_id
  have h := Appendix.lemmaA2_compact_internal_measurable (S := LSCMetric (Space p.d))
    (fun M => lscEMetric M) hm hK
  have heq : (fun g : Distribution p.d => (D g).toExtMetric.internal K (x, y)) =
      (fun q : LSCMetric (Space p.d) × (Space p.d × Space p.d) =>
        Appendix.testedInternalDistance (lscEMetric q.1) K q.2.1 q.2.2) ∘
        (fun g => (D g, ((x : Space p.d), (y : Space p.d)))) := by
    funext g
    exact internal_eq_testedInternalDistance (D g) K x y
  rw [heq]
  exact h.comp ((s18_measurable_rule hD).prodMk measurable_const)

end PositiveQMetric

#print axioms PositiveQMetric.s18_measurable_rule
#print axioms PositiveQMetric.s18_lowerSemicontinuous_eval
#print axioms PositiveQMetric.s18_measurable_eval_rule
#print axioms PositiveQMetric.s18_measurable_internal_rule
