import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S18.Inputs
import PositiveQMetric.S18.B_24
import PositiveQMetric.S18.OptimalConstants
import PositiveQMetric.S14.B_Inputs

/-!
# I11: the section results canonical rigidity still takes as inputs

Assembly row I11 (`planning/ASSEMBLY.md`): the canonical part of Proposition 13.31,
paper text lines 4388–4512. These definitions are hypotheses, not proved
results. Each one specializes, without change, the predicate that a landed
section theorem takes as its own input. The predicates are stated on the pinned
field law `normLGFLaw p.d` and on the assembly rules, with only lower
semicontinuity forgotten (`i11Metric`).

These steps are now proved in the library and are not inputs. Each is
conditional on the inputs below.
* SV-18.2 positive-probability buffered extraction: `optimal_buffered_witness`.
* SV-18.5 capped density: `capped_density_of_buffered`.
* SV-18.6 capped-to-buffered conversion: `capped_to_buffered`.
* SV-18.13 optimal constants: `exists_optimal_comparison_constants`,
  `optimal_bounds_input`.
* SV-18.23 suppression: `s18_fixed_threshold_suppression_of_predecessors`.
* SV-18.24–25 contradiction and squeeze: `s18_forward_scalar_unique`.
* SV-14.19 (Corollary 13.9, canonical bi-Lipschitz comparison):
  `S14.canonical_metric_bilipschitz`.

The optimal constants are the literal `optUpper` of each order, so no input
names a comparison constant or asserts that two constants are equal. No input
asserts scalar rigidity, exact covariance or uniqueness among arbitrary strong
assignments.

Producing these inputs for assembly's projected `Canonical` uses the enhanced
lift/closure of SV-11.2 and SV-15.7–SV-15.9 (Proposition 13.11). Bare epigraph
convergence is not claimed to supply that lift (ASSEMBLY.md, reconciliation
item 7).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The pinned field law on which assembly states canonical rigidity. -/
abbrev i11Law (p : Parameters) : Measure (Distribution p.d) :=
  HigherDimLQGMetric.normLGFLaw p.d

/-- Forget only lower semicontinuity, retaining every distance value. -/
def i11Metric {p : Parameters} (D : Rule p) : Distribution p.d → ExtMetric (Space p.d) :=
  fun h => (D h).toExtMetric

/-- The raw unit `s_r(z) = c_r e^{ξ h_r(z)}` of §13 (text lines 4400–4404),
computed literally from a raw profile `c`. The profile is not replaced by the
exact power `r^{ξQ}`. -/
def i11RawUnit (p : Parameters) (c : ℝ → ℝ) : ℝ → Space p.d → Distribution p.d → ℝ :=
  fun r z h => c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r z)

/-- The literal optimal upper constant `C(D,E) = inf {K : E ≤ K D a.s. on all pairs}`
(SV-18.13). The optimal lower constant of `(D,E)` is `(i11Upper p E D)⁻¹`. -/
def i11Upper (p : Parameters) (D E : Rule p) : ℝ :=
  optUpper (i11Law p) (i11Metric D) (i11Metric E)

/-- Producing step **SV-14.18** ("uniform all-point density on prescribed scale
subsets"), in the conclusion form of its sketch
`comparison_of_profile_small_on_dense_blocks`: if arbitrarily large blocks
`{n,…,2n}` contain `≥ δn` levels with `R_(2^-m) = c^E/c^D ≤ R_*`, then
"`E ≤ C_δ R_* D` simultaneously on all pairs", with `C_δ` independent of `R_*`.
Producer: PR-SV-14 (`S14.comparison_of_profile_small_on_dense_blocks`,
`S14.profileDenseComparisonInput_of_comapEquiv`). Feeds SV-14.19 (Corollary 13.9)
in both orders. -/
def I11ProfileDenseInput (p : Parameters) (D E : Rule p) (cD cE : ℝ → ℝ) : Prop :=
  S14.ProfileDenseComparisonInput (i11Law p) (i11Metric D) (i11Metric E) cD cE

/-- Producing step **SV-12.5** (Corollary 12.12, text lines 2448–2451): "Fix
deterministic connected open U and deterministic x,y∈U. Then Dᵁ(x,y)<∞ a.s."
Producer: PR-SV-12 (`ae_intrinsic_lt_top`, stated there for the prelimit
coupling), transferred to the canonical rule. SV-14.19 uses it at the
deterministic pair `(0,e₁)` with `U = univ`. -/
def I11PointFinitenessInput (p : Parameters) (D : Rule p) : Prop :=
  ∀ U : Set (Space p.d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U,
    ∀ᵐ h ∂i11Law p, internal (D h) U x y < ∞

/-- Producing steps **SV-11.14–SV-11.17** (Proposition 12.7), as consumed by
SV-18.2. SV-11.14: "There is a D-geodesic P:[0,1]→X with endpoints x,y and
D(P(s),P(t))=L|s-t|". This is read in arclength on `[0, D(x,y)]`, together with
Euclidean continuity of the metric-topology identity (SV-11.15/SV-11.17).
Producer: PR-SV-11. -/
def I11UnitSpeedGeodesicInput (p : Parameters) (D : Rule p) : Prop :=
  ∀ᵐ h ∂i11Law p, S18UnitSpeedGeodesicInput (i11Metric D h)

/-- The joint translation law of the normalized canonical pair, read on
buffered-witness events at rational centres. SV-18.11: "Translation of the
normalized local pair uses the joint translation law inherited from the LFPP
construction (or exact strong covariance), with the common pinning scalar
removed." SV-18.2 uses it to move a positive-probability witness to centre `0`.
Producer: the §12 construction for canonical pairs (PR-SV-11/PR-SV-15, enhanced
closure under recentering, SV-15.7–SV-15.9). -/
def I11BufferedTranslationInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) : Prop :=
  S18BufferedTranslationInput (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c)

/-- The input of SV-18.5 (Lemma 13.29): **Lemma 2.9** in its prescribed-density
all-point form (SV-02.16–.21, E-24) with the canonical lower crossing quantile
`a_H` (SV-13.3), applied to the local labels of Lemma 13.29. SV-18.5: "Choose
p*>0 sufficiently small to make 'no capped witness + the lower crossing
regularity' a sufficiently high-probability local event whenever the
capped-witness probability is <p*." Producer: E-24 with PR-SV-13 (label
locality and measurability, §13 consequence 4, A.2/A.8). -/
def I11LabelConcentrationInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (C₀ aH AH pStar : ℝ) : Prop :=
  S18LocalLabelConcentrationInput (i11Law p) (i11Metric D) (i11Metric E)
    (i11RawUnit p c) C₀ aH AH pStar

/-- Producing step **SV-15.15** (Lemma 13.14, "exponential density of capped
envelopes"), at good density `15/16`: outside probability `≤ C e^{-Bn}`, at
least `θn` of the `n` scales of a block satisfy the span envelope `A_k ≤ A`.
SV-18.5 consumes it on every unit-speed constrained geodesic. Producer: PR-SV-15
(SV-15.14–SV-15.16). -/
def I11SpanEnvelopeInput (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (AH : ℝ) : Prop :=
  S18SpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AH

/-- Producing step **SV-13.3** ("For the canonical family and each fixed
buffered shape, normalized crossings have every negative moment"), quantiled
on the middle shell. SV-18.6: "Choose a_H>0 so, outside failure q_cap/8, its
middle length is ≥a_Hs." Producer: PR-SV-13. -/
def I11MiddleCrossingQuantileInput (p : Parameters) (D : Rule p) (c : ℝ → ℝ) : Prop :=
  S18MiddleCrossingQuantileInput (i11Law p) (i11Metric D) (i11RawUnit p c)

/-- Producing steps **SV-15.12–SV-15.13** (Lemma 13.13, occupation), quantiled
at a fixed failure (XR-F10: fixed ζ only). SV-18.6: "On a common event of failure
<q_cap/8, first-to-last spans of balls of radius ηr centered at middle contacts
are ≤Hη^βs." Producer: PR-SV-15. -/
def I11ParentOccupationInput (p : Parameters) (D : Rule p) (c : ℝ → ℝ) : Prop :=
  S18ParentOccupationInput (i11Law p) (i11Metric D) (i11RawUnit p c)

/-- The predecessors of **SV-18.23**, at every inner reverse threshold
`b₂ ∈ (1/C, C')`, `b₂ ≥ C'/2`, where `C = C(D,E)` and `C' = C(E,D)`:
* SV-18.3/.14/.15: deterministic menus, bins and label universes with their
  cardinalities, and the fixed-tolerance common environment (XR-F10);
* SV-18.14: capped-to-menu transfer;
* SV-18.15–.19: weighted many-output count;
* SV-18.21 (after SV-18.22's pinning): shifted count;
* SV-18.10–.12 at admissible trial radii (XR-F04): the fixed index shift to
  profile levels.
This is the backward prover's `S18SuppressionPredecessors` (B_24), which is
only the conjunction of those conclusions with their deterministic constants.
It asserts neither suppression nor a probability bound. Producer: PR-SV-18. -/
def I11SuppressionPredecessorsInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) : Prop :=
  ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
    ∃ ι β L : Type, S18SuppressionPredecessors ι β L (i11Law p) id
      (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h)
      (i11Upper p D E) AUp pUp ARev pRev b₂

/-- All remaining inputs for one canonical pair `(D,E)`. One raw profile `c`
gives the common unit, so the forward and reverse density, conversion and
suppression all use the same unit. `cD`, `cE` are the two metrics' own raw
profiles in SV-14.18. The Lemma 13.29 constants `(a_H, A_H, p*)` are fixed
for each order before any threshold. -/
def I11PairInputs (p : Parameters) (D E : Rule p) : Prop :=
  ∃ (c cD cE : ℝ → ℝ) (aUp AUp pUp aRev ARev pRev : ℝ),
    (∀ r, 0 ≤ c r) ∧ (∀ r, 0 < r → 0 < c r) ∧
    (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
    0 < aUp ∧ aUp ≤ AUp ∧ 0 < pUp ∧ 0 < aRev ∧ aRev ≤ ARev ∧ 0 < pRev ∧
    -- SV-14.19 (Corollary 13.9): SV-14.18 in both orders and Corollary 12.12
    I11ProfileDenseInput p D E cD cE ∧ I11ProfileDenseInput p E D cE cD ∧
    I11PointFinitenessInput p D ∧ I11PointFinitenessInput p E ∧
    -- SV-18.2: Proposition 12.7 geodesics and the joint translation law
    I11UnitSpeedGeodesicInput p D ∧ I11UnitSpeedGeodesicInput p E ∧
    I11BufferedTranslationInput p D E c ∧ I11BufferedTranslationInput p E D c ∧
    -- SV-18.5, both orders: Lemma 2.9 labels and Lemma 13.14 spans
    I11LabelConcentrationInput p D E c (i11Upper p D E) aUp AUp pUp ∧
    I11SpanEnvelopeInput p D c AUp ∧
    I11LabelConcentrationInput p E D c (i11Upper p E D) aRev ARev pRev ∧
    I11SpanEnvelopeInput p E c ARev ∧
    -- SV-18.6, reverse order: crossing quantile and occupation
    I11MiddleCrossingQuantileInput p E c ∧ I11ParentOccupationInput p E c ∧
    -- SV-18.23: its SV-18.3–SV-18.22 predecessors
    I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev

/-- The inputs of `i11_holds`: `I11PairInputs` for every pair of canonical
`PreStrong` rules. The producers listed at each input must establish them under
the source's standing hypothesis `0 < Q p`. This declaration discharges none of
them. -/
def I11SectionInputs (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    I11PairInputs p D E

end PositiveQMetric.Interfaces
