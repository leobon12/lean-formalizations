import PositiveQMetric.S18.ForwardAssembly
import PositiveQMetric.Interfaces.TranslationLaw
import PositiveQMetric.Interfaces.I11Close

/-!
# SV-18.2 for canonical pairs: the translation law discharged

TRANS-1 (`Interfaces/TranslationLaw.lean`, commit 77720ca9c) proves the joint
translation law of canonical pairs with no hypotheses:
`tl_bufferedTranslation_canonical` is literally this packet's
`S18BufferedTranslationInput` for the pinned law, the canonical metrics and the
raw unit `c_R e^{ξ h_R(z)}`, for every raw profile `c`.

* `s18_bufferedTranslation_canonical`: the input, both orders (no hypotheses);
* `s18_optimalBufferedWitness_canonical`, `s18_optimalBufferedWitness_rev_canonical`:
  SV-18.2/SV-18.13's buffered extraction (`optimal_buffered_witness(_rev)`) for a
  canonical `PreStrong` pair, conditional only on XFER-1's bundle `XferS11Inputs`
  (through IF-11's `i11_unitSpeedGeodesic_of_xfer`, Proposition 12.7) and, for the
  reverse order, Corollary 13.9's two-sided comparison and non-degeneracy.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- `S18BufferedTranslationInput` for canonical pairs, both orders, no hypotheses
(TRANS-1). -/
theorem s18_bufferedTranslation_canonical (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (c : ℝ → ℝ) :
    S18BufferedTranslationInput (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c) ∧
      S18BufferedTranslationInput (i11Law p) (i11Metric E) (i11Metric D) (i11RawUnit p c) :=
  ⟨tl_bufferedTranslation_canonical p hD hE c, tl_bufferedTranslation_canonical p hE hD c⟩

theorem i11RawUnit_pos (p : Parameters) {c : ℝ → ℝ} (hc : ∀ r, 0 < r → 0 < c r) :
    ∀ R z h, 0 < R → 0 < i11RawUnit p c R z h :=
  fun R _ _ hR => mul_pos (hc R hR) (Real.exp_pos _)

/-- SV-18.2/SV-18.13 for a canonical `PreStrong` pair: the buffered extraction at
the optimal upper constant, conditional only on XFER-1's `XferS11Inputs`. -/
theorem s18_optimalBufferedWitness_canonical (p : Parameters) (H : XferS11Inputs p)
    {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    {c : ℝ → ℝ} (hc : ∀ r, 0 < r → 0 < c r) :
    S18OptimalBufferedWitnessInput (i11Law p) (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) (optUpper (i11Law p) (i11Metric D) (i11Metric E)) :=
  optimal_buffered_witness (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c)
    (i11RawUnit_pos p hc) (i11_unitSpeedGeodesic_of_xfer H hD hDpre)
    (tl_bufferedTranslation_canonical p hD hE c)

/-- The reverse order (`hoptRev` of PR-SV-18-B's assembly) for a canonical
`PreStrong` pair, conditional on `XferS11Inputs` and Corollary 13.9. -/
theorem s18_optimalBufferedWitness_rev_canonical (p : Parameters) (H : XferS11Inputs p)
    {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    {c : ℝ → ℝ} (hc : ∀ r, 0 < r → 0 < c r) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀)
    (hnd : ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ∞) :
    S18OptimalBufferedWitnessInput (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h)
      (optLower (i11Law p) (i11Metric D) (i11Metric E))⁻¹ :=
  optimal_buffered_witness_rev (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c)
    (i11RawUnit_pos p hc) hc₀ hlow hup hnd (i11_unitSpeedGeodesic_of_xfer H hE hEpre)
    (tl_bufferedTranslation_canonical p hE hD c)

end PositiveQMetric

#print axioms PositiveQMetric.s18_bufferedTranslation_canonical
#print axioms PositiveQMetric.s18_optimalBufferedWitness_canonical
#print axioms PositiveQMetric.s18_optimalBufferedWitness_rev_canonical
