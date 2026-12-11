import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S12.Inputs
import PositiveQMetric.S13.B_Inputs
import PositiveQMetric.S14.B_Inputs
import PositiveQMetric.S18.Constrained
import PositiveQMetric.S21.Localization
import PositiveQMetric.S21.Suppression
import PositiveQMetric.S21.UniformWitness

/-!
# I15: the section results strong rigidity still takes as inputs

Assembly row I15 (`planning/ASSEMBLY.md`): Theorem 13.46, paper pp. 95–98, text
lines 5041–5143, with Lemmas 13.44–13.45 (lines 4993–5039). The `…Input`
definitions bundled in `I15SectionInputs` are hypotheses, not proved results
(`I15OptimalConstant` is vocabulary and `I15UniformWitnessInput` an intermediate
statement that is proved). Each input is the conclusion of a producing
blueprint step, stated on the pinned field law `normLGFLaw p.d` and on the
assembly rules with only lower semicontinuity forgotten (`i15Metric`).
Throughout, `Ecan` is the canonical (normalized, strong) rule and `Dcomp` an
arbitrary strong competitor, as in the paper's proof ("Take the optimal `C` in
`E ≤ C D`", `E` canonical, `D` the competitor).

These steps of Theorem 13.46 are already proved in the library (conditional only
on the inputs below) and are therefore **not** inputs:
* SV-21.4, the optimal constant: positive, attained, failure below it
  (`s21_optimal_upper_constant_strong`; positivity from axiom (v)).
* SV-21.8, first paragraph: countable rational-pair localization of every strict
  discrepancy, including `D = ∞` (`s21_rational_pair_localization`).
* SV-21.18, the suppression contradiction (`s21_suppressionData_false`).
* SV-21.19, null templates ⇒ `E = C D` on all pairs, Weyl extension on one event,
  law transfer to every probability space, and the median argument fixing the
  scalar (`s21_competitor_eq_const_mul`, `s21_scalar_eq_one_of_normalized`).
* SV-14.21 (Corollary 13.9 for a canonical/strong pair): `S14.canonical_le_strong`,
  through `s21_upperComparison_of_S14`.
* SV-21.5 (Lemma 13.44) at the macro radius `1`, from Lemma 2.9's labels and
  SV-21.3's envelope: `i15UniformWitness_of_labels_envelope`, including SV-21.4's
  witness recentred at `0` and the radius transfer by exact covariance (proved in
  `I15Dilation.lean`, `I15Translation.lean`).

No input asserts scalar equality, a null template, uniqueness among strong
assignments, or a bound on the optimal constant.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The pinned field law on which all inputs are stated. -/
abbrev i15Law (p : Parameters) : Measure (Distribution p.d) :=
  HigherDimLQGMetric.normLGFLaw p.d

/-- Forget only lower semicontinuity, retaining every distance value. -/
def i15Metric {p : Parameters} (D : Rule p) : Distribution p.d → ExtMetric (Space p.d) :=
  fun h => (D h).toExtMetric

/-- The literal local unit `s_R(0) = R^{ξQ} exp(ξ h_R(0))` of §13 (text lines
4400–4404, §13.12 "At scale/location (r,z)"); equal to `S13.crossingUnit` at a
positive radius (`i15Unit_eq_crossingUnit`). -/
def i15Unit (p : Parameters) (R : ℝ) (h : Distribution p.d) : ℝ :=
  R ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0)

theorem i15Unit_eq_crossingUnit (p : Parameters) {R : ℝ} (hR : 0 < R)
    (h : Distribution p.d) :
    i15Unit p R h = S13.crossingUnit p.ξ.1 (Q p) h ⟨R, hR⟩ 0 := rfl

/-- The literal unit `s_r(z) = r^{ξQ} exp(ξ h_r(z))` at positive radii, set to `0`
at nonpositive radii (where `Real.rpow` may be negative), so that it is a
nonnegative function of `(r, z)` as the S18/S21 label and envelope predicates
require. It agrees with `i15Unit` at center `0` and every positive radius. -/
def i15UnitAt (p : Parameters) (r : ℝ) (z : Space p.d) (h : Distribution p.d) : ℝ :=
  if 0 < r then r ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r z)
  else 0

/-- "`C` is the optimal deterministic constant in `E ≤ C D`" (Lemma 13.44's
premise; SV-21.4's target): `C > 0`, the comparison holds at `C` on all pairs
almost surely, and it fails with positive probability at every `0 < c < C`. -/
def I15OptimalConstant (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
  0 < C ∧
  (∀ᵐ g ∂i15Law p, ∀ x y,
    i15Metric Ecan g (x, y) ≤ ENNReal.ofReal C * i15Metric Dcomp g (x, y)) ∧
  ∀ c : ℝ, 0 < c → c < C → 0 < i15Law p
    {g | ∃ x y, ENNReal.ofReal c * i15Metric Dcomp g (x, y) < i15Metric Ecan g (x, y)}

/-! ### Inputs from other sections -/

/-- Producing step **SV-14.20** (uniform normalized crossing quantiles from
Theorem 11.1/§12, used in SV-14.20–21): for the fixed compact template
`(U, K₁, K₂)` and the canonical raw profile `cE`, the actual constrained crossing
of the dilated template lies between `a cE(r) e^{ξ h_r(0)}` and `b cE(r) e^{ξ h_r(0)}`
with probability at least `3/4` each, at every radius. This is exactly
`S14.CanonicalCrossingQuantilesInput` under the pinned law with field `id`.
Producers: PR-SV-11/PR-SV-12/PR-SV-13 (Theorem 11.1 transferred to the canonical
limit). Consumer: `S14.canonical_le_strong` (Corollary 13.9). -/
def I15CrossingQuantilesInput (p : Parameters) (Ecan : Rule p) (cE : ℝ → ℝ)
    (U K₁ K₂ : Set (Space p.d)) : Prop :=
  S14.CanonicalCrossingQuantilesInput p (i15Law p) id Ecan cE U K₁ K₂

/-- Producing step **SV-14.18**, strong-competitor branch ("uniform all-point
density on prescribed scale subsets"): every strong `D` satisfies the
density-comparison conclusion `E ≤ C_δ R_* D` against the canonical `E`, with
`D`'s exact power profile `r^{ξQ}` and `E`'s raw profile `cE`. This is exactly
`S14.StrongProfileDenseComparisonInput` under the pinned law with field `id`.
Producer: PR-SV-14, `S14.strongProfileDense_of_density` (conditional there on
`S14.AnnularMixedDensityInput`, PR-SV-14's finding F1, and the a.s. geometry
of each pair). Consumer: `S14.canonical_le_strong`. -/
def I15StrongProfileDenseInput (p : Parameters) (Ecan : Rule p) (cE : ℝ → ℝ) : Prop :=
  S14.StrongProfileDenseComparisonInput p (i15Law p) id Ecan cE

/-- Producing step **SV-11.16** (Proposition 12.7): "rational points are
intrinsically dense in every open neighborhood of a nonsingular point", almost
surely for the canonical metric. This is `LocalIntrinsicRationalDensityInput`
(`S12/Inputs.lean`) a.s. under the pinned law. Producer: PR-SV-11, transferred
to the assembly's canonical rule by the enhanced lift (ASSEMBLY.md item 7).
Consumer: SV-21.8, first paragraph (`s21_rational_pair_localization`). -/
def I15RationalDensityInput (p : Parameters) (Ecan : Rule p) : Prop :=
  ∀ᵐ g ∂i15Law p, LocalIntrinsicRationalDensityInput (i15Metric Ecan g)

/-- The inputs that concern the canonical rule alone: Corollary 13.9's two
inputs (SV-14.20 and SV-14.18 with one raw profile `cE` and one compact
template) and Proposition 12.7's rational density. -/
def I15CanonicalInputs (p : Parameters) (Ecan : Rule p) : Prop :=
  (∃ (cE : ℝ → ℝ) (U K₁ K₂ : Set (Space p.d)), (∀ r, 0 < r → 0 < cE r) ∧
    IsCompact U ∧ IsCompact K₁ ∧ IsCompact K₂ ∧
    I15CrossingQuantilesInput p Ecan cE U K₁ K₂ ∧ I15StrongProfileDenseInput p Ecan cE) ∧
  I15RationalDensityInput p Ecan

/-! ### Theorem 13.46-internal inputs (§13.12, not yet proved) -/

/-- The conclusion of **SV-21.5** (Lemma 13.44), an intermediate statement: it is
**proved** from `I15LabelConcentrationInput` and `I15GoodTimeEnvelopeInput` by
`i15UniformWitness_of_labels_envelope` and is not itself an input of `i15_holds`.
Lemma 13.44: "If `C` is the optimal deterministic
constant in `E ≤ C D`, there are `a_H > 0`, `A_H < ∞` and `p_* > 0` such that at
every deterministic radius and every `c ∈ [C/2, C)` a capped annular
`D`-witness with ratio above `c` has probability at least `p_*`." The witness is
the literal `CappedWitness` of Lemma 13.29 (S18 vocabulary) at center `0` and at
the macro radius `1` used by the counting, with the literal unit `s_1(0)`;
`A_H ≥ 2a_H` as in the blueprint. `p_*` is chosen before `c`. Only this radius is
consumed (SV-21.18 uses one fixed macro radius), so the statement is weaker than the
printed "every deterministic radius".
Proof route: `s21_uniform_capped_density` (good-time SV-18.5, PR-SV-21), the radius
transfer by exact covariance `i15_capped_prob_le_one` (`I15Dilation.lean`), and
SV-21.4's buffered witness recentred at `0` (`i15_buffered_at_zero`,
`I15Translation.lean`). -/
def I15UniformWitnessInput (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
  ∃ aH AH pStar : ℝ, 0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧
    ∀ c : ℝ, C / 2 ≤ c → c < C →
      ENNReal.ofReal pStar ≤ i15Law p
        {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 1 c (i15Unit p 1 g) AH}

/-- Producing step **Lemma 2.9 applied to the local labels of Lemma 13.29**
(SV-02.16–.21 / E-24, with SV-13.3's lower crossing quantile; the form consumed by
SV-18.5 and, at good times, by SV-21.5): for every `c ∈ [C/2, C)` there are
`C_c, a_c > 0` such that, for every radius `R`, every `ε < 1/64` and every set `J` of
window levels at which the capped-witness probability is below `p_*`, outside
probability `C_c e^{-a_c |J|}` every point of the capped annulus `K_{0,R}` has local
labels (no ratio-`c` witness plus the lower crossing `a_H s`) at at least half of the
levels of `J`. This is exactly `S18LocalLabelConcentrationInput` (`S18/Inputs.lean`),
the predicate IF-11 takes as `I11LabelConcentrationInput`, with the literal unit.
Producer: E-24 + PR-SV-13 (other sections). Consumer: SV-21.5
(`s21_uniform_capped_density`). -/
def I15LabelConcentrationInput (p : Parameters) (Ecan Dcomp : Rule p)
    (C aH AH pStar : ℝ) : Prop :=
  S18LocalLabelConcentrationInput (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
    (i15UnitAt p) C aH AH pStar

/-- Producing step **SV-21.3** (competitor envelopes and occupation at a good time;
Lemma 13.43's last paragraph with Lemmas 13.13–13.14): outside probability
`C_s e^{-a_s |Win(ε,R)|}`, for every unit-speed constrained competitor geodesic in the
capped annulus `K_{0,R}` and every time that is good for the defect with `α = C/2`,
at most a sixteenth of the window levels violate the visit-span bound `A_H s_r`. This
is exactly `S21GoodTimeSpanEnvelope` (`S21/UniformWitness.lean`) with the literal
unit. Producer: PR-SV-21 (SV-21.3: the occupation half is proved there,
`s21_goodTime_nested_span_bound`; the envelope with core terms is open). Consumer:
SV-21.5. -/
def I15GoodTimeEnvelopeInput (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  S21GoodTimeSpanEnvelope (i15Law p) (i15Metric Dcomp) (i15Metric Ecan) (i15UnitAt p) C AH

/-- Producing steps **SV-21.6, SV-21.9, SV-21.13 and SV-21.17** — the inputs of
SV-21.18 other than SV-21.5 ("Inputs. SV-21.5/6/9/13/17"), after SV-21.8's
field-local template, Proposition 13.42 and SV-21.10–.12/.14–.16 — at one fixed
macro witness (center `0`, radius `R`, unit `s_R(0)`, cap `A_H`) and failure
allowance `p_*/4`. For every sufficiently small deterministic `ε`:
* SV-21.6/.9 (Lemma 13.45 and the visited bin): a near-maximal threshold
  `u_ε ∈ [C/2, C)` whose capped witnesses lie, outside one common failure event
  `bad ε` of probability `≤ p_*/4`, in the lower-count event `event ε`, with
  polynomially many endpoint-menu pairs (`#menu ≤ C_M ε^{-E}`) and
  logarithmically many bins (`#bins ≤ C_B (log ε⁻¹)^a`);
* SV-21.13 (size-stratified lower count): on `event ε` some menu pair and bin have
  `c_count v_ε^k ≤ Σ_{m=r}^{k} q^m A_m` with `v_ε = v₀ (log ε⁻¹)^{-2}`;
* SV-21.17 (Cameron–Martin and Gaussian finite-sum bound): `q^m E[A_m] ≤ C ε^{γ m}`;
with the exponent order `E < γ r` (`γ⌈κ₁k⌉ > 2K₀(B₀+1)+1`). The fields are
literally those of `S21SuppressionData` after its Lemma 13.44 clause.
Producer: PR-SV-21 (SV-21.6 probabilistic part, SV-21.8 field-local templates,
SV-21.9 covering, SV-21.11 fresh contacts (XR-F14), SV-21.12 restorations,
SV-21.14 selector are open there). -/
def I15CountingInput (p : Parameters) (Ecan Dcomp : Rule p) (C AH pStar R : ℝ) : Prop :=
  ∃ (ι β : Type) (menu : ℝ → Finset ι) (bins : ℝ → Finset β)
    (event bad : ℝ → Set (Distribution p.d))
    (A : ℝ → ι → β → ℕ → Distribution p.d → ℝ) (q : ℝ → β → ℝ) (r k a : ℕ)
    (εMax γ v₀ cCount CM CB Cmoment Ecost : ℝ),
    0 < εMax ∧ 0 ≤ γ ∧ 0 < v₀ ∧ 0 < cCount ∧ 0 ≤ CM ∧ 0 ≤ CB ∧ 0 ≤ Cmoment ∧
    Ecost < γ * (r : ℝ) ∧
    (∀ ε ∈ Ioo 0 εMax, ((menu ε).card : ℝ) ≤ CM * ε ^ (-Ecost)) ∧
    (∀ ε ∈ Ioo 0 εMax, ((bins ε).card : ℝ) ≤ CB * (Real.log ε⁻¹) ^ a) ∧
    (∀ ε ∈ Ioo 0 εMax, ∀ b ∈ bins ε, 0 ≤ q ε b) ∧
    (∀ ε ∈ Ioo 0 εMax, ∀ e ∈ menu ε, ∀ b ∈ bins ε,
      ∀ m ∈ Finset.Icc r k, ∀ g, 0 ≤ A ε e b m g) ∧
    (∀ ε ∈ Ioo 0 εMax, ∃ u : ℝ, C / 2 ≤ u ∧ u < C ∧
      {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 R u (i15Unit p R g) AH} ⊆
        bad ε ∪ event ε) ∧
    (∀ ε ∈ Ioo 0 εMax, (i15Law p).real (bad ε) ≤ pStar / 4) ∧
    (∀ ε ∈ Ioo 0 εMax, S21WeightedOutputCount (event ε) (menu ε) (bins ε)
      (A ε) (q ε) r k cCount (v₀ / (Real.log ε⁻¹) ^ 2)) ∧
    (∀ ε ∈ Ioo 0 εMax,
      S21OutputMoment (i15Law p) (menu ε) (bins ε) (A ε) (q ε) r k Cmoment ε γ)

/-- The §13.12 inputs for one canonical/competitor pair. At the optimal constant,
Lemma 13.44's two remaining inputs (Lemma 2.9's labels and SV-21.3's good-time
envelope, with constants `a_H > 0`, `A_H ≥ 2a_H`, `p_* > 0` fixed first; Lemma 13.44
itself is then proved, `i15UniformWitness_of_labels_envelope`); the counting steps
are required only under the strict
discrepancy hypothesis of SV-21.8, i.e. for a positive-probability rational-pair
template (`s21RationalPairTemplate`) at the optimal constant, for every cap
`A_H` and failure level `p_*` (fixed before the counting), at the macro radius `1`
(any fixed radius would do, by exact covariance; `1` matches Lemma 13.44's input). -/
def I15PairInputs (p : Parameters) (Ecan Dcomp : Rule p) : Prop :=
  (∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
    ∃ aH AH pStar : ℝ, 0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧
      I15LabelConcentrationInput p Ecan Dcomp C aH AH pStar ∧
      I15GoodTimeEnvelopeInput p Ecan Dcomp C AH) ∧
  ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
    ∀ τ, 0 < i15Law p (s21RationalPairTemplate (i15Metric Dcomp) (i15Metric Ecan) C τ) →
      ∀ AH pStar : ℝ, 0 < AH → 0 < pStar → I15CountingInput p Ecan Dcomp C AH pStar 1

/-- The inputs of `i15_holds`: for every canonical normalized strong rule, the
canonical inputs, and the §13.12 inputs against every strong competitor. The
producers listed at each input must establish them under the standing
hypothesis `0 < Q p` (part of `Strong`). This declaration discharges none of
them. -/
def I15SectionInputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15CanonicalInputs p Ecan ∧ ∀ Dcomp : Rule p, Strong p Dcomp → I15PairInputs p Ecan Dcomp

end PositiveQMetric.Interfaces
