import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.Appendix.A34
import PositiveQMetric.S11.Bridges
import PositiveQMetric.S11.SmoothMetric
import HigherDimLQGMetric.Sharp.ScaledMetric

/-!
# I08: vocabulary and the two outstanding construction inputs

The raw coupling records (field copies, limiting field, epigraph coordinate) assume none of
the metric properties and no determination by the field. The two named inputs are:

* `I08FieldRealizationInput` — Lemma A.1's Polish model of the field law with every smooth test
  pairing continuous (producer: AP-A12 / F-0);
* `I08SuccessBitsInput` — the law-level form of Proposition 11.2's success events, as imported by
  SV-11.1 ((12.2)), together with Lemma 2.9 applied to them, as used by SV-11.3 (Lemma 12.1)
  (producers: PR-SV-10 for SV-10.14–.16, E-24 for Lemma 2.9). It is exactly the law-level
  counterpart of PR-SV-11's two inputs `S11SuccessEventInput` and `S11AnnularBlockInput`.

Separation (SV-11.7) is proved in `I08Separation` from I06's inverse crossing moments, and the
triangle inequality (SV-11.8) in `I08Triangle` from PR-SV-11's `S11.epiLimit_triangle`; neither is
an input any more.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

local instance {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

/-- **SV-11.2**, field coordinate, using Lemma A.1 (paper pp. 98–99):
"Every smooth test pairing is a continuous linear functional on the
appropriate local H⁻ˢ space, because the test has finite Hˢ norm."

The producing step's input is "the field's proved Polish carrier". This is
the probability-law specialization of that carrier, with the continuity
needed for the joint field convergence in I08. Producer: AP-A12 / F-0.
The compatible Polish topology in `Appendix.A12Field` does not assert this
continuity and therefore does not yet discharge this input. -/
def I08FieldRealizationInput (p : Parameters) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : MeasurableSpace S),
    PolishSpace S ∧ BorelSpace S ∧
    ∃ (ν : ProbabilityMeasure S) (realize : S → Distribution p.d),
      Measurable realize ∧ (ν : Measure S).map realize = HigherDimLQGMetric.normLGFLaw p.d ∧
      ∀ ψ : Test p.d, Continuous (fun s => realize s ψ)

/-- A raw epigraph coupling; none of its fields assumes any metric axiom. -/
structure I08RawCoupling (p : Parameters) where
  Ω : Type
  measurableSpace : MeasurableSpace Ω
  P : @Measure Ω measurableSpace
  fields : ℕ → Ω → Distribution p.d
  field : Ω → Distribution p.d
  limit : Ω → Appendix.EpigraphFun (Space p.d × Space p.d)

attribute [instance] I08RawCoupling.measurableSpace

/-- The concrete field/epigraph projection of the enhanced extraction of
SV-11.2. In contrast with `IsCoupledLimit`, no metric property is present. -/
def I08IsRawCoupledLimit (p : Parameters) (ε : ℕ → Scale)
    (C : I08RawCoupling p) : Prop :=
  Tendsto ε atTop smallScales ∧ IsProbabilityMeasure C.P ∧
  (∀ n, Measurable (C.fields n) ∧
    C.P.map (C.fields n) = HigherDimLQGMetric.normLGFLaw p.d) ∧
  Measurable C.field ∧ C.P.map C.field = HigherDimLQGMetric.normLGFLaw p.d ∧
  Measurable C.limit ∧ ∀ᵐ ω ∂C.P,
    (∀ ψ : Test p.d, Tendsto (fun n => C.fields n ω ψ) atTop (𝓝 (C.field ω ψ))) ∧
    EpiConverges (fun n => normalizedLFPP p (ε n) (C.fields n ω)) (C.limit ω)

/-- The normalized smooth prelimit metric `D_n = a_ε⁻¹ D_h^ε` of §12 (text line 2152) as a
`ContMetric`. The fallback branch is never used under I01 (`0 < a p ε` for every ε); it only
makes the definition total. Its values are `normalizedLFPP` (`i08_normalizedMetric_apply`). -/
def i08NormalizedMetric (p : Parameters) (ε : Scale) (h : Distribution p.d) :
    HigherDimLQGMetric.ContMetric p.d :=
  if ha : 0 < a p ε then (lfppMetric p.ξ.1 p.ρ ε h).smul (a p ε)⁻¹ (inv_pos.mpr ha)
  else lfppMetric p.ξ.1 p.ρ ε h

/-- The narrow inner cube of the SV-11.3 dyadic annulus at rational centre `z`, level `m`,
template factor `a`: the open cube of radius `a 2^{-m}` about `z`. -/
abbrev i08Inner {d : ℕ} (a : {r : ℚ // 0 < r}) (z : Fin d → ℚ) (m : ℕ) : RationalCube d :=
  s11AnnularInner a (s11DyadicAnnulus z m)

/-- The outer cube of the same annulus: radius `bf 2^{-m}` about `z`. -/
abbrev i08Outer {d : ℕ} (bf : {r : ℚ // 0 < r}) (z : Fin d → ℚ) (m : ℕ) : RationalCube d :=
  S11.s11AnnularOuter bf (s11DyadicAnnulus z m)

/-- **SV-11.1 (Proposition 11.2, imported as (12.2)) and SV-11.3 (Lemma 2.9 applied to the
Proposition 11.2 success labels, as used in Lemma 12.1)**, at the level of the field law.

Paper, Proposition 11.2 (text lines 2123–2135) and §12 item 2 (lines 2155–2162): "Given any
success probability p0 < 1, a deterministic C0 and an annular event of probability at least p0
can be chosen uniformly in sufficiently fine cutoffs, centers, and scales. On this event every two
crossing arms can be joined in a fixed compact working buffer at cost at most
C0 {len_Dn(P) + len_Dn(R)}. … Both statements hold simultaneously for all arms." Item 3
(line 2163): "These events are local modulo constants. The annular density estimate … appl[ies]."
Lemma 2.9 / Lemma 12.1 (lines 2190–2193): "Lemma 2.9 gives a failure bound e^{−BN} for a
prescribed proportion of failures among N separated annuli, with B arbitrarily large when the
marginal success probability is sufficiently close to one."

Formal content. There are dyadic annular templates at rational centre `z` and level `m`: the
arms' band between `i08Inner a z m` and `i08Outer bf z m`, inside the larger compact working
buffer between `i08Inner aw z m` and `i08Outer bw z m` (`aw ≤ a < bf ≤ bw`; Proposition 11.2's
"larger annular buffer V"), measurable success bits `bit k ε z m h` indexed by a success
parameter `k` (encoding the success probability), and connector constants `Ccon k`, such that
* (Lemma 2.9 for the labels) for every rate `B ≥ 0` some parameter `k` makes fewer than half of
  any `N` `L`-separated levels at one rational centre successful with probability at most
  `2 e^{−BN}`, at all sufficiently fine cutoffs (the law-level form of `S11AnnularBlockInput`);
* (Proposition 11.2, (12.2)) on a successful bit, every two crossing arms of the band of the
  normalized prelimit metric are joined inside the working buffer at cost at most `Ccon k` times
  their lengths, plus any positive slack (the law-level form of `S11SuccessEventInput`'s connector
  clause).

Producers: PR-SV-10 (SV-10.14–SV-10.16, Proposition 11.2 with its fine-noise locality) and E-24
(Lemma 2.9, `s11_annularBlockInput_of_labelSystem` reduces the first clause to exhibiting the
success events as an `E24LabelSystem`). The I01/I06/I07 conclusions are available to the producer
as premises. -/
def I08SuccessBitsInput (p : Parameters) : Prop :=
  0 < Q p → NormalizerStatement p → UniformEstimates p → ConnectorEstimates p →
    ∃ (L : ℕ) (aw a bf bw : {r : ℚ // 0 < r}) (Ccon : ℕ → ℝ≥0)
      (bit : ℕ → Scale → (Fin p.d → ℚ) → ℕ → Distribution p.d → Bool),
      0 < L ∧ aw.1 ≤ a.1 ∧ a.1 < bf.1 ∧ bf.1 ≤ bw.1 ∧
      (∀ k ε z m, Measurable (bit k ε z m)) ∧
      (∀ B : ℝ, 0 ≤ B → ∃ k : ℕ, ∀ (z : Fin p.d → ℚ) (N : ℕ) (m : Fin N → ℕ),
        (∀ i j, i < j → m i + L ≤ m j) →
        ∀ᶠ ε in smallScales,
          HigherDimLQGMetric.normLGFLaw p.d
              {h | (((Finset.univ.filter (fun i => bit k ε z (m i) h = true)).card : ℕ) : ℝ)
                < (N : ℝ) / 2} ≤
            ENNReal.ofReal (2 * Real.exp (-B * N))) ∧
      ∀ k ε z m h, bit k ε z m h = true →
        S11PrelimitConnectorEvent (S11.contExtMetric (i08NormalizedMetric p ε h))
          (i08Inner a z m) (i08Outer bf z m)
          (S11.B_band (i08Inner aw z m) (i08Outer bw z m)) (Ccon k)

end PositiveQMetric.Interfaces
