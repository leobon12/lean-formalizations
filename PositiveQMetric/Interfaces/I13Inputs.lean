import PositiveQMetric.Interfaces.I10Inputs

/-!
# I13: the remaining §12 input of Lemma 13.34 on the projected canonical class

Interface I13 (`Assembly.ReferenceLawStatement`, Lemma 13.34, text lines
4555–4573, "plus §12 finiteness/separation", assembly row I13) needs exactly two
facts about a canonical rule `D` beyond its `PreStrong` axioms:

* **finiteness** of the reference internal distance `D_h(0,e₁;B₂)`: this is
  Corollary 12.12 (SV-12.5) at the deterministic triple `(B₂, 0, e₁)`. It is
  the already named input `I10DeterministicPointFinitenessInput` of IF-10, reused
  unchanged (no duplicate predicate);
* **Euclidean boundedness of finite metric balls**, Proposition 12.7 (SV-11.15),
  through the large barriers of Lemma 12.2. It is used twice in the proof of
  Lemma 13.34: to make the Weyl weight `exp(ξ t f)` continuous for the metric
  topology (so the Weyl rule computes actual internal distances along the
  Gaussian line), and to keep `0` at positive distance from `{|z| ≥ 1/8}` (the
  crossing term of the band inequality). It is stated below.

Like IF-10's two inputs, this keeps the enhanced-to-projected transfer obligation
of assembly note 7 explicit: SV-11.15 is proved for one realization of the
enhanced coupling (`S11.S11Realization.bounded_balls`, bridged as
`S11.S11Realization.metricBallsBoundedInput`), and must be transferred to an
arbitrary `Canonical` rule through its joint law with the field.
`Interfaces.i13_boundedBalls_of_originalSpaceGood` proves that IF-10's
`I10OriginalSpaceGoodInput` (with the I09 premise) already implies it, and
`Interfaces.i13_inputs_of_geometry` that the I16 geometry of canonical rules does.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces
open Assembly

/-- Producing step **SV-11.15** ("Euclidean boundedness and completeness of
components"), Proposition 12.7 (text lines 2332–2335, 2342–2343): "For every `x`
and finite `R≥0`, `{y | D(x,y)≤R}` is Euclidean bounded." Source proof, line
2342: "The large barriers show that a bounded D-ball is Euclidean bounded:
recovery paths to points beyond a fixed sufficiently large annulus would exceed
its radius" (Lemma 12.2, lines 2206–2216). The predicate is S12's
`MetricBallsBoundedInput`, the same clause as in `OriginalSpaceGoodField`.

Producer: PR-SV-11 proves it on every realization of the enhanced coupling
(`S11.S11Realization.bounded_balls`; bridge
`S11.S11Realization.metricBallsBoundedInput`, `S12/BridgedRealization.lean`).
Remaining obligation (PR-SV-11/PR-SV-12, as for IF-10's inputs): transfer to an
arbitrary projected canonical rule, i.e. for `normLGFLaw`-a.e. pinned field `h`
the finite closed balls of `D h` are Euclidean bounded. -/
def I13CanonicalBoundedBallsInput (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D →
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, MetricBallsBoundedInput (D h).toExtMetric

end PositiveQMetric.Interfaces
