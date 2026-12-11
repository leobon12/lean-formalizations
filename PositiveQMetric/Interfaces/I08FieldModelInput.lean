import PositiveQMetric.Interfaces.I08FieldModel
import PositiveQMetric.Interfaces.I08MetricConstruction
import HigherDimLQGMetric.Sphere.Conv

/-!
# I08 with Lemma A.1 discharged

`I08FieldRealizationInput p` (Lemma A.1, SV-11.2's field coordinate) is proved for the actual
pinned field law `normLGFLaw p.d`, using the field model `I08FieldModel` of `I08FieldModel.lean`:
the realization map is the identity of the distribution carrier, so the law is literally
unchanged, and every smooth test pairing is continuous (`I08FieldModel.continuous_pairing`).

`i08_holds_of_successBits` is `i08_holds` with this input discharged; its only remaining named
input is `I08SuccessBitsInput` (Proposition 11.2 / Lemma 2.9 at the law level, owed by §10).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace PositiveQMetric.Interfaces

open Assembly

/-- **Lemma A.1 for the actual field** (paper pp. 98–99, text lines 5170–5211): a Polish
probability-law model of the pinned field with measurable realization map and every smooth test
pairing continuous. No input. -/
theorem i08FieldRealization (p : Parameters) : I08FieldRealizationInput p := by
  have hd : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have : IsProbabilityMeasure (HigherDimLQGMetric.normLGFLaw p.d) :=
    (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd).1
  let ν : Measure (I08FieldModel p.d) :=
    (HigherDimLQGMetric.normLGFLaw p.d).map I08FieldModel.ofDist
  have : IsProbabilityMeasure ν := inferInstance
  exact ⟨I08FieldModel p.d, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨ν, inferInstance⟩, I08FieldModel.toDist, I08FieldModel.measurable_toDist p.d,
    I08FieldModel.map_ofDist _, fun ψ => I08FieldModel.continuous_pairing ψ⟩

/-- **I08 with Lemma A.1 discharged**: under the standing `0 < Q p`, interface I08 holds
conditional only on the law-level Proposition 11.2 / Lemma 2.9 input. -/
theorem i08_holds_of_successBits (p : Parameters) (hQ : 0 < Q p)
    (hbits : I08SuccessBitsInput p) : MetricConstructionStatement p :=
  i08_holds p hQ (i08FieldRealization p) hbits

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i08FieldRealization
#print axioms PositiveQMetric.Interfaces.i08_holds_of_successBits
