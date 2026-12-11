import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S04.GeneralAnnuli
import HigherDimLQGMetric.DGZ.Crossing
import LQGMetric.Prob.Quantile

/-!
# Source inputs and intermediate statements for I03

The export `i03_holds_of_section_inputs` (module `I03`) takes three inputs:
`S06AnnularPointExponentInput` (Proposition 6.2),
`S04PointExponentIdentificationInput` (SV-04.12, `Q_p` = (2.9)) and
`S02PinnedAnnularComparisonInput` (Lemma 2.6 with the pinning). The last two
are **proved** in module `I03Pinned` (`i03_pointIdent_holds`,
`i03_pinning_holds`) from IF-02's `I02FieldError`/`I02Reference`, so the
export `i03_holds_of_prop62` there has the single outstanding input
`S06AnnularPointExponentInput`.
The other `…Input` predicates below are intermediate statements; each is now
**proved or derived**: `S04AnnularFiniteCutoffInput` (`i03_finiteCutoff_holds`,
no inputs), `S04AnnularFractionalInput` (`i03_fractional_holds`, no inputs),
`S04LargeRatioAnnulusInput` (`i03_largeRatio_holds`, from the two
identification inputs), `S06AnnularQIdentificationInput`
(`i03_annularQIdentification_holds`, from the same two), `S04AnnularExponentInput`
(`i03_annularExponent_holds`, from PR-SV-04's `annularQ` and the large-ratio
statement), `S06AnnularIdentificationInput` (`i03_identification_holds`).

The sharp observables retain their actual white-noise model. In particular no
equality between a stationary crossing and a pinned crossing is built into a
definition.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The physical scale `2⁻ᵗ`, also defined for negative logarithmic times
(which are legitimate physical scales greater than one). -/
def i03Scale (t : ℝ) : Scale :=
  ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩

/-- The literal lower quantile of the sharp annular crossing. The real
library crossing is positive and finite for a continuous sharp version. -/
def i03SharpQuantile {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ) (H : ℝ≥0 → Space d → Ω → ℝ)
    (A : Annulus d) (q : ℝ≥0∞) (t : ℝ≥0) : ℝ :=
  LQGMetric.lowerQuantile
    (P.map fun ω => HigherDimLQGMetric.DGZ.acrossDist ξ
      (fun z => H t z ω) A.center A.outer.1 A.inner.1) q

/-- The reference `(1,2)` shell used to characterize the source's `Q_a`. -/
def i03ReferenceAnnulus (d : ℕ) : Annulus d :=
  ⟨0, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩

/-- Intermediate statement (steps SV-04.9 and SV-04.11, Proposition 4.4, text
1038–1113: "Every fixed annulus ... has the same exponent."): one finite real
`Q_a` for every fixed annulus and interior quantile. No positivity or
identification is assumed. **Derived** by `i03_annularExponent_holds` from
PR-SV-04's proved `annularQ` results and `S04LargeRatioAnnulusInput`. -/
def S04AnnularExponentInput (p : Parameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (K : NoiseKernel p.d)
    (H : ℝ≥0 → Space p.d → Ω → ℝ),
    IsWhiteNoise P W → (∀ t, IsSharpVersion P W K t (H t)) →
    ∃ Qa : ℝ, ∀ (A : Annulus p.d) (q : ℝ≥0∞), 0 < q → q < 1 →
      Tendsto (fun n : ℕ => Real.log (i03SharpQuantile P p.ξ.1 H A q n) /
        (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - p.ξ.1 * Qa)))

/-- Intermediate statement (step SV-06.16, Proposition 6.2, text 1438–1496:
"Under the source hypotheses `Qp > 0`, necessarily Qa = Qp", with SV-04.12's
identification of `Qp` with the literal pinned `Q p`). The reference-limit
characterization identifies which real number is `Qa`. **Derived** by
`i03_identification_holds` from `S06AnnularQIdentificationInput`. -/
def S06AnnularIdentificationInput (p : Parameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (K : NoiseKernel p.d)
    (H : ℝ≥0 → Space p.d → Ω → ℝ),
    IsWhiteNoise P W → (∀ t, IsSharpVersion P W K t (H t)) →
    ∀ Qa : ℝ,
      Tendsto (fun n : ℕ => Real.log
        (i03SharpQuantile P p.ξ.1 H (i03ReferenceAnnulus p.d) (1 / 2) n) /
        (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - p.ξ.1 * Qa))) →
      0 < Q p → Qa = Q p

/-- Intermediate statement (step SV-04.4, display (4.7), annular adapter
explicitly required in SV-10.9: the unit-band supremum bound "multiplicatively
sandwiches every annular path length", uniformly over the fractional part).
**Proved** with no inputs by `i03_fractional_holds` (`I03Fractional`). -/
def S04AnnularFractionalInput (p : Parameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (K : NoiseKernel p.d)
    (H : ℝ≥0 → Space p.d → Ω → ℝ),
    IsWhiteNoise P W → (∀ t, IsSharpVersion P W K t (H t)) →
    ∀ (A : Annulus p.d) (q : ℝ≥0∞), 0 < q → q < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : ℝ≥0), u ≤ 1 →
        |Real.log (i03SharpQuantile P p.ξ.1 H A q (n + u)) -
          Real.log (i03SharpQuantile P p.ξ.1 H A q n)| ≤
            C * Real.sqrt ((n : ℝ) + 1)

/-- Input of `i03_holds_of_section_inputs`; **proved** by `i03_pinning_holds`
(`I03Pinned`, from IF-02's `i02_field_error`). Producing steps SV-02.9 and
SV-04.11 (Lemma 2.6
and Proposition 4.4, "Proof, cutoff invariance": "Apply Lemma 2.6 only on the
finitely many bounded shell/competitor domains in these arguments. Its compact
supremum error and R7 shift log quantiles by `O(√(n+1))`"), together with the
pinning (2.3) of SV-01.8–.11/SV-02.9: pinning and regularization shift fixed
log quantiles by `O(√(t+1))`. This is their annular specialization at every
real cutoff time: apply the coupling only on the bounded shell, using
first/last-hit truncation, never on all space. Producers: E-21/E-22 (Lemma 2.6
`E21RegularizationCouplingInput`, pinning `E22PinningInput`) with F-0's
actual pinned field, PR-SV-04 (SV-04.11 cutoff invariance). Only a sublinear
log error is asserted (XR-F01: no bounded multiplicative comparison). -/
def S02PinnedAnnularComparisonInput (p : Parameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (K : NoiseKernel p.d)
    (H : ℝ≥0 → Space p.d → Ω → ℝ),
    IsWhiteNoise P W → (∀ t, IsSharpVersion P W K t (H t)) →
    ∀ (A : Annulus p.d) (q : ℝ≥0∞), 0 < q → q < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0,
        |Real.log (Assembly.crossingQuantile p (i03Scale t) A q).toReal -
          Real.log (i03SharpQuantile P p.ξ.1 H A q t)| ≤
            C * Real.sqrt ((t : ℝ) + 1)

/-- Intermediate statement (steps SV-04.1 and SV-04.3: "All these cutoff
distances are positive, finite and measurable"), pinned-convolution annular
quantile specialization at every positive physical scale. **Proved** with no
inputs by `i03_finiteCutoff_holds` (`I03FiniteCutoff`). -/
def S04AnnularFiniteCutoffInput (p : Parameters) : Prop :=
  ∀ (A : Annulus p.d) (q : ℝ≥0∞), 0 < q → q < 1 →
    ∀ ε : Scale, 0 < Assembly.crossingQuantile p ε A q ∧ Assembly.crossingQuantile p ε A q < ∞

/-- Intermediate statement (**derived** by `i03_largeRatio_holds` under
`0 < Q p` from the two identification inputs, by a point-distance upper bound;
it is also the direct output of PR-SV-04's open SV-04.11 item). Producing step
SV-04.11 ("Proof, compact-set upper
bound" and "Proof, other ratios"; Proposition 4.4, text 1084–1113): "Every
fixed annulus `B̄_R(z) \ B_r(z)`, `0<r<R<∞`, has the same exponent."
PR-SV-04 proved this for all ratios `R ≤ 2r`
(`PositiveQMetric.generalAnnulusMedian_annularQ_limit`, `S04/GeneralAnnuli`).
This input is exactly the remaining ratios `R > 2r`, in the same form as that
landed theorem: sharp dyadic model, lower median, the proved `annularQ`.
(Only its upper bound is new: the lower bound follows from
`acrossDist_mono_outer` and the ratio-two case.) Producer: PR-SV-04
continuation (its open item 4, SV-04.11 compact sets / ratios `> 2`). -/
def S04LargeRatioAnnulusInput (p : Parameters) : Prop :=
  ∀ (K : NoiseKernel p.d) (z : Space p.d) (r R : ℝ), 0 < r → 2 * r < R →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex p.d → Ω → ℝ} {Y : ℕ → Space p.d → Ω → ℝ},
      HigherDimLQGMetric.DGZ.IsDyadicRealization K.1 P W Y →
      Tendsto (fun n : ℕ => Real.log (generalAnnulusMedian P p.ξ.1 Y z r R n) /
        Real.log 2 / n) atTop (𝓝 (-(1 - p.ξ.1 * annularQ K p.ξ.1)))

/-- Intermediate statement (**derived** by `i03_annularQIdentification_holds`
from `S06AnnularPointExponentInput` and `S04PointExponentIdentificationInput`).
Producing steps SV-06.16 (Proposition 6.2, text
1438–1476: "If the upper point exponent `Qp` in (4.3) is positive, then
`Qa = Qp`") and SV-04.12 ("For either model, the finite upper point exponent
defined above equals the parameter of (2.9)/(3.2)"), composed: under the
standing hypothesis `Q > 0` the annular exponent of SV-04.9 (PR-SV-04's
`annularQ`, for any admissible sharp kernel) equals the literal pinned `Q p`
of (2.9). Producers: PR-SV-06 (`s06_crossingExponent_eq_upperPointExponent`,
conditional there on §§2, 5 inputs) and PR-SV-03/PR-SV-04
(`upper_point_exponent_eq_shared`, conditional on
`BufferedPointComparisonInput`). -/
def S06AnnularQIdentificationInput (p : Parameters) : Prop :=
  ∀ K : NoiseKernel p.d, 0 < Q p → annularQ K p.ξ.1 = Q p

/-- **The outstanding input** of `i03_holds_of_prop62`. Producing step
SV-06.16, Proposition 6.2 (text
1438–1476): "If the upper point exponent `Qp` in (4.3) is positive, then
`Qa = Qp`." Sharp model: `Qa` is PR-SV-04's proved `annularQ` (SV-04.9) and
`Qp = (1+γ)/ξ`, where `γ` is the normalized-log limit of the sharp reference
point median `b_n` of `D_n(0,e₁;B₂(0))` (for the sharp model the limsup of
(4.3) is a limit, independent of the level: PR-SV-04's
`sharp_point_quantile_tendsto`). Producer: PR-SV-06,
`s06_crossingExponent_eq_upperPointExponent` (`S06/ExponentEquality.lean`),
conditional there on named §§2, 5 inputs. -/
def S06AnnularPointExponentInput (p : Parameters) : Prop :=
  ∀ (K : NoiseKernel p.d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex p.d → Ω → ℝ} {Y : ℕ → Space p.d → Ω → ℝ},
    HigherDimLQGMetric.DGZ.IsDyadicRealization K.1 P W Y → ∀ γ : ℝ,
    Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ) →
    0 < (1 + γ) / p.ξ.1 → annularQ K p.ξ.1 = (1 + γ) / p.ξ.1

/-- Input of `i03_holds_of_section_inputs`; **proved** by
`i03_pointIdent_holds` (`I03Pinned`, from IF-02's `i02_referenceComparison` and
`i02_exponent`). Producing step SV-04.12 (with SV-03.2 and Lemma 2.7,
(2.16)): "For either model, the finite upper point exponent defined above
equals the parameter of (2.9)/(3.2)", i.e. `Qp = Q`. Sharp model, reference
point median, `Qp = (1+γ)/ξ` as in `S06AnnularPointExponentInput`; `Q p` is
the literal pinned (2.9). No positivity is assumed. Producer: PR-SV-03,
`upper_point_exponent_eq_shared` (`S03/SharedExponent.lean`), conditional on
`BufferedPointComparisonInput`, which is E-22's Lemma 2.7
(`e22_reference_point_quantiles`, conditional on §2.1's
`E22ApproximationInput` and `E22PinningInput`); IF-02's
`I02ReferenceQuantileComparisonInput` is the same sharp-to-pinned
reference comparison. -/
def S04PointExponentIdentificationInput (p : Parameters) : Prop :=
  ∀ (K : NoiseKernel p.d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex p.d → Ω → ℝ} {Y : ℕ → Space p.d → Ω → ℝ},
    HigherDimLQGMetric.DGZ.IsDyadicRealization K.1 P W Y → ∀ γ : ℝ,
    Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ) →
    (1 + γ) / p.ξ.1 = Q p

end PositiveQMetric.Interfaces
