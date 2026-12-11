import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S12.MetricTests
import PositiveQMetric.S12.Inputs
import PositiveQMetric.S15.Inputs

/-!
# I09: the enhanced limit of a coupled LFPP limit (named input)

Proposition 13.10 (text lines 3249–3328) is proved for an *enhanced* canonical
limit: the full driving white noise `W` is retained, together with the rational
LFPP arrays, and §12 supplies the geometry, rational reconstruction and the
conditional products of that limit. `Assembly.IsCoupledLimit` records only a
raw joint `(h, D)` limit (assembly item 7). The single named input below is
the producer obligation of the enhanced extraction: every coupled limit lifts
to an enhanced limit with the SAME joint `(h, D)` law, carrying the §12/§13
facts that SV-15.1–SV-15.5 consume. SV-15.1–SV-15.6 themselves are NOT
assumed: `i09_holds` proves them from this record with the §15 theorems
(`S15.noise_fibers_rational_constant`, `S15.compProd_map_eq_graph`, …) and
SV-12.18 (`exists_field_borel_version_of_noise_graph_limit`).

Carriers. The noise is A.1's canonical coordinate space `ℕ → ℝ` with its
canonical law `stdP`; the field is a Borel function of it. The limiting metric
is coded in A.4's compact metrizable epigraph space (`I09Code`), the carrier of
SV-11.2's epigraph coordinate; `κ` is its regular conditional law given `W`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The Borel sigma field on A.4's epigraph carrier, as in `Assembly.Vocab`. -/
local instance i09EpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

/-- A.4's epigraph code space of extended lsc functions on endpoint pairs. -/
abbrev I09Code (p : Parameters) : Type := Appendix.EpigraphFun (Space p.d × Space p.d)

/-- The actual normalized LFPP rational-pair array, before taking a limit. -/
def i09LFPPArray (p : Parameters) (ε : Scale) (h : Distribution p.d) :
    S12.RationalPairArray p.d :=
  fun q => normalizedLFPP p ε h
    (HigherDimLFPP.ratPt q.1, HigherDimLFPP.ratPt q.2)

/-- The rational-pair evaluations of a metric (the retained array of (12.4)). -/
def i09RationalArray {p : Parameters} (D : MetricValue p) : S12.RationalPairArray p.d :=
  fun q => D.toExtMetric (HigherDimLFPP.ratPt q.1, HigherDimLFPP.ratPt q.2)

/-- An enhanced limit of the coupled LFPP limit `C` along `ε`.

* `φ`, `field`, `κ`, `tendsto`: **SV-11.2** "A deterministic subsequence and a
  common coupling retain, simultaneously: 1. field copies and the limiting field
  coordinate; … 3. every global rational point distance …; 6. one A.4
  epigraph-code coordinate for `D_n` itself. Every coordinate converges a.s.",
  with the white noise `W` retained (Proposition 13.10: "Retain the full driving
  white noise `W`"), and **(12.4)/SV-11.10**: `D_n(p,q) → D(p,q)` for all rational
  `p,q`. Stated as convergence in law of `(W, rational LFPP array of h(W))` to
  `(W, rational array of D)`, with `D` drawn from `κ W`.
* `projection`: assembly item 7 — the enhanced limit has the same joint
  `(h, D)` law as the given raw coupled limit `C` (Lemma A.6 and uniqueness of
  the epigraph limit law).
* `geometry`: almost surely the limit metric is a length metric with
  Euclidean-bounded metric balls (**SV-11.14/SV-11.15**, Proposition 12.7),
  bounded-path germ access and intrinsic rational density (**SV-11.16/SV-11.23**,
  Proposition 12.7/Lemma 12.10), is the rational envelope of its rational array
  (**SV-12.4**, Proposition 12.11, (12.6)), and distinct rational points have
  positive finite distance (**SV-11.14**, Proposition 12.7; SV-15.1's hypothesis).
* `intrinsicMeasurable`: **SV-12.4/12.11 + A.2** (SV-15.3 "their intrinsic
  evaluations are measurable by 12.11/A.2"), S15's
  `BufferedIntrinsicMeasurabilityInput` for this code map. XR-F07: A.2 covers
  bounded open domains; a code map that is the fallback off a Borel good set is
  allowed.
* `product`: **SV-12.17** (Proposition 12.17, disjoint-open clause), S15's
  `DisjointOpenConditionalProductInput`: "After disintegration, local internal
  metrics in disjoint open sets have product conditional kernels given `W`."
* `replica`: **Corollary 13.9** (SV-14.19–SV-14.21) for two conditionally
  independent samples given `W` (SV-15.1): "By 13.9 there is one deterministic
  `M≥1` such that for `ν_w⊗ν_w`-a.e. `(D,E)`, simultaneously on all pairs,
  `M⁻¹D≤E≤MD`" (the upper half, on rational pairs). -/
structure I09EnhancedLimit (p : Parameters) (ε : ℕ → Scale) (C : Coupling p) where
  φ : ℕ → ℕ
  strictMono : StrictMono φ
  field : (ℕ → ℝ) → Distribution p.d
  measurable_field : Measurable field
  metric : I09Code p → MetricValue p
  measurable_metric : Measurable fun m => epi (metric m)
  κ : Kernel (ℕ → ℝ) (I09Code p)
  markov : IsMarkovKernel κ
  tendsto : TendstoInDistribution
    (fun n w => (w, i09LFPPArray p (ε (φ n)) (field w))) atTop id
    (fun _ => LQGDimension.ExistAsm.stdP)
    ((LQGDimension.ExistAsm.stdP ⊗ₘ κ).map fun x => (x.1, i09RationalArray (metric x.2)))
  projection :
    (LQGDimension.ExistAsm.stdP ⊗ₘ κ).map (fun x => (field x.1, epi (metric x.2))) =
      C.P.map fun ω => (C.field ω, epi (C.metric ω))
  geometry : ∀ᵐ m ∂(LQGDimension.ExistAsm.stdP ⊗ₘ κ).map Prod.snd,
    (metric m).toExtMetric.IsLength ∧
    MetricBallsBoundedInput (metric m).toExtMetric ∧
    BoundedPathGermAccessInput (metric m).toExtMetric ∧
    LocalIntrinsicRationalDensityInput (metric m).toExtMetric ∧
    (∀ z, (metric m).toExtMetric z = S12.rationalEnvelope (i09RationalArray (metric m)) z) ∧
    ∀ a b : Fin p.d → ℚ, a ≠ b →
      0 < (metric m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ∧
        (metric m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) < ∞
  intrinsicMeasurable :
    S15.BufferedIntrinsicMeasurabilityInput fun m => (metric m).toExtMetric
  product : S15.DisjointOpenConditionalProductInput LQGDimension.ExistAsm.stdP κ
    fun m => (metric m).toExtMetric
  replica : ∃ c : ℝ≥0, 1 ≤ c ∧
    ∀ᵐ w ∂LQGDimension.ExistAsm.stdP, ∀ᵐ mm ∂(κ w).prod (κ w), ∀ a b : Fin p.d → ℚ,
      (metric mm.2).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ≤
        (c : ℝ≥0∞) * (metric mm.1).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)

/-- The enhanced extraction of SV-11.2 for the specified coupled limit, with
its §12 geometry, the conditional products of SV-12.17 and Corollary 13.9 for
conditional replicas (see `I09EnhancedLimit`). Producers: PR-SV-11 (SV-11.2,
SV-11.10, SV-11.14–SV-11.16, SV-11.23), PR-SV-12 (SV-12.4, SV-12.17), PR-SV-14
(SV-14.19–SV-14.21, Corollary 13.9), and the assembly lift of item 7. The
expected producer has the standing source hypothesis `0 < Q p`. -/
def I09EnhancedLimitInput (p : Parameters) : Prop :=
  ∀ (ε : ℕ → Scale) (C : Coupling p), IsCoupledLimit p ε C →
    Nonempty (I09EnhancedLimit p ε C)

end PositiveQMetric.Interfaces
