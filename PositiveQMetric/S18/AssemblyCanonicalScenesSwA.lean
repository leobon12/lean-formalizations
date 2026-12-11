import PositiveQMetric.S18.AssemblySceneDataSwA
import PositiveQMetric.S18.AssemblyCanonical

/-!
# Proposition 13.31 for canonical pairs, faithful ledger scenes

`s18_prop_13_31_canonical_of_scenes`: for canonical `PreStrong` rules `D, E` under
the pinned law, Proposition 13.31's scalar identity (all pairs, all continuous
perturbations) from `s18_prop_13_31_of_scenes`, with

* the buffered extraction in both orders (`hoptUp`, `hoptRev`) discharged by the
  translation law of canonical pairs (TRANS-1, no hypotheses) and Proposition
  12.7's geodesics (XFER-1's `XferS11Inputs`), `s18_optimalBufferedWitness(_rev)_canonical`;
* Definition 1.1(iii) in both orders from the rules (`i11_weyl`).

What remains: Corollary 13.9 (`hlow`, `hup`, `hnd`), the SV-18.5/.6 inputs
(Lemma 2.9 labels, Lemma 13.14 spans, SV-13.3 crossing quantile, Lemma 13.13
occupation), the scene data `S18SceneData` and the trial-radius transport.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **Proposition 13.31 for canonical pairs, faithful ledger scenes** (`S18SceneDataSwA`). -/
theorem s18_prop_13_31_canonical_of_scenes_swa (p : Parameters) (H : XferS11Inputs p)
    {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) {c : ℝ → ℝ} (hc0 : ∀ r, 0 ≤ c r) (hc : ∀ r, 0 < r → 0 < c r)
    {c₀ C₀ aUp AUp pUp aRev ARev pRev : ℝ}
    (hc₀ : 0 < c₀) (hlow : LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀)
    (hnd : ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ∞)
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hlabelUp : S18LocalLabelConcentrationInput (i11Law p) (i11Metric D) (i11Metric E)
      (i11RawUnit p c) (optUpper (i11Law p) (i11Metric D) (i11Metric E)) aUp AUp pUp)
    (hspanUp : S18SpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (hlabelRev : S18LocalLabelConcentrationInput (i11Law p) (i11Metric E) (i11Metric D)
      (i11RawUnit p c) (optLower (i11Law p) (i11Metric D) (i11Metric E))⁻¹ aRev ARev pRev)
    (hspanRev : S18SpanEnvelopeInput (i11Law p) (i11Metric E) (i11RawUnit p c) ARev)
    (hcrossRev : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric E) (i11RawUnit p c))
    (hoccRev : S18ParentOccupationInput (i11Law p) (i11Metric E) (i11RawUnit p c))
    (X : S18SceneDataSwA (i11Law p) id (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) (optUpper (i11Law p) (i11Metric D) (i11Metric E))
      AUp pUp)
    (htransport : ∀ b₂ : ℝ, (optUpper (i11Law p) (i11Metric D) (i11Metric E))⁻¹ < b₂ →
      (optLower (i11Law p) (i11Metric D) (i11Metric E))⁻¹ / 2 ≤ b₂ →
      b₂ < (optLower (i11Law p) (i11Metric D) (i11Metric E))⁻¹ →
      ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + X.σ ∈ X.Gprof) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ h ∂i11Law p,
      (∀ x y, i11Metric E h (x, y) = ENNReal.ofReal a * i11Metric D h (x, y)) ∧
      ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d),
        i11Metric E (HigherDimLQGMetric.addFun h f) (x, y) =
          ENNReal.ofReal a * i11Metric D (HigherDimLQGMetric.addFun h f) (x, y) :=
  s18_prop_13_31_of_scenes_swa (i11_two_le_dim p) (i11Law p) id (i11_isNormalizedLGF_id p)
    measurable_id (i11Metric D) (i11Metric E) (i11RawUnit p c)
    (fun h f => i11Metric D (HigherDimLQGMetric.addFun h f))
    (fun h f => i11Metric E (HigherDimLQGMetric.addFun h f)) p.ξ.1 hc₀ hlow hup hnd
    (fun r _ _ => mul_nonneg (hc0 r) (Real.exp_pos _).le) haUp haAUp hpUp haRev haARev hpRev
    (s18_optimalBufferedWitness_canonical p H hD hDpre hE hc)
    (s18_optimalBufferedWitness_rev_canonical p H hD hE hEpre hc hc₀ hlow hup hnd)
    hlabelUp hspanUp hlabelRev hspanRev hcrossRev hoccRev X htransport
    (i11_weyl hDpre) (i11_weyl hEpre)

end PositiveQMetric

#print axioms PositiveQMetric.s18_prop_13_31_canonical_of_scenes_swa
