import PositiveQMetric.Interfaces.I10Inputs

/-!
# I16: the §12 geometry inputs on the projected canonical class

Interface I16 (`Assembly.GeometryStatement`, assembly row I16): Lemma 12.2,
Proposition 12.7 and Corollary 12.12, text lines 2206–2216, 2332–2353,
2448–2457. These definitions are hypotheses, not proved results.

What I16 needs about a canonical rule `D`, at the pinned field:

* Corollary 12.12 (SV-12.5) for every deterministic triple `(U, x, y)`: this
  is IF-10's committed `I10DeterministicPointFinitenessInput`, reused unchanged
  (no duplicate predicate). Its countably many rational instances also give the
  finiteness of all rational pairs ((12.4), SV-11.10), so (12.4) is NOT an input.
* Proposition 12.7's bounded balls (SV-11.15, through the large barriers of
  Lemma 12.2): `I16CanonicalBoundedBallsInput` below.
* Proposition 12.7's local intrinsic rational density (SV-11.16):
  `I16CanonicalRationalDensityInput` below.
* Proposition 12.7's length property (SV-11.14) is not an input: it is the
  `PreStrong.length` clause of the I10 reconstruction (assembly edge I10 → I16).

Completeness, geodesics, nonemptiness of the nonsingular set, the single
component and Euclidean boundedness of metric-bounded sets are then proved
deterministically in `I16Geometry.lean`.

Both new predicates keep the enhanced-to-projected transfer obligation of
assembly note 7, exactly as IF-10's inputs: PR-SV-11 proves SV-11.15 and
SV-11.16 on every realization of its enhanced LFPP coupling
(`S11.S11Realization.bounded_balls`, `S11.S11Realization.local_rational_density`,
bridged to exactly these per-field predicates as
`S11.S11Realization.metricBallsBoundedInput` and
`S11.S11Realization.localIntrinsicRationalDensityInput` in
`S12/BridgedRealization.lean`), and the producer
must transfer them to an arbitrary `Canonical` rule through its joint law with
the field. Both follow from IF-10's `I10OriginalSpaceGoodInput` with its I09
premise (`Interfaces.i16_inputs_of_originalSpaceGood`), and from IF-09's
`I09EnhancedLimitInput` alone: there the transfer is PROVED, by Lusin's theorem
(`Interfaces.i16_inputs_of_enhanced`, `I16EnhancedTransfer.lean`).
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
its radius" (Lemma 12.2, lines 2206–2216, SV-11.4). The per-field predicate is
S12's `MetricBallsBoundedInput`, the clause of `OriginalSpaceGoodField`.

Producer: PR-SV-11 on every realization of the enhanced coupling
(`S11.S11Realization.bounded_balls`), with the transfer to an arbitrary
projected canonical rule (assembly note 7). The body is literally that of
IF-13's `I13CanonicalBoundedBallsInput` (uncommitted when this file was
written, hence not imported); the two are interchangeable by `Iff.rfl`. -/
def I16CanonicalBoundedBallsInput (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D →
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, MetricBallsBoundedInput (D h).toExtMetric

/-- Producing step **SV-11.16** ("prove local intrinsic rational density and one
component"), Proposition 12.7 (text lines 2335–2337): "Let `x` be nonsingular,
`U` Euclidean open with `x∈U`, and `η>0`. … There is `q∈RatX∩U` and a `D`-path
inside a compact subset of `U` from `x` to `q` of length `<η`." Source: "For
every nonsingular x, open U ∋ x, and η > 0 there is q ∈ Q^d ∩ U with
D(x, q; U) < η." The per-field predicate is S12's
`LocalIntrinsicRationalDensityInput` (actual internal distance in `U` below
`η`), the clause of `OriginalSpaceGoodField`.

Producer: PR-SV-11 on every realization of the enhanced coupling
(`S11.S11Realization.local_rational_density`), with the transfer to an
arbitrary projected canonical rule (assembly note 7). SV-11.16's second
sentence ("All nonsingular points are in the rational component, hence form one
complete geodesic component") is NOT assumed: `I16Geometry.lean` proves it from
this clause, Corollary 12.12 at rational pairs and the length property. -/
def I16CanonicalRationalDensityInput (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D →
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      LocalIntrinsicRationalDensityInput (D h).toExtMetric

end PositiveQMetric.Interfaces
