import PositiveQMetric.S18.AssemblyPairPredecessorFieldB
import PositiveQMetric.S18.AssemblyPairPredecessorFieldC

/-!
# The plan-of-record field `pairPredecessors`, independent of the form of the transfer bundle

Ruling Q27(a) retypes `XferS11Inputs.I2` (`S11Prop112`, suspected unsatisfiable) to the allowed-cutoff
form (`XferS11InputsA`, PR-SV-11). The field `ASM5PairPredecessorField` itself is unchanged. Here it
is proved from two consequences that every form of the bundle supplies, with no bundle in the
statement:
* Proposition 12.7's bounded balls for canonical rules (`I13CanonicalBoundedBallsInput p`), which
  give SV-18's a.s. good fields (`s18GoodField_ae_of_balls`);
* Corollary 13.9 for every canonical `PreStrong` pair (`S18PairCor139Input p`).

`s18_pairCor139_of_mixed` supplies the second from `XferS11Inputs`, I06 and field 4; with
`XferS11InputsA` the same three lines run through PR-SV-11's `i11_profileDense_of_splitA`,
`i11_denseSplit_of_densityA`, `i11_pointFiniteness_of_xferA` and INDEP-1's
`asm5_pairMixedLocality_of_xferA` (uncommitted when this file was written, so not imported).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **Corollary 13.9 for every canonical `PreStrong` pair** (comparison constants in both
directions and non-degeneracy), in the form SV-18's per-pair data use it. -/
def S18PairCor139Input (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀ ∧
      UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀ ∧
      ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ⊤

/-- Corollary 13.9 for every canonical pair from XFER-1's bundle, I06 and field 4 of
`Theorem12OpenInputs5` (field 5 is INDEP-1's `asm5_pairMixedLocality_of_xfer`). -/
theorem s18_pairCor139_of_mixed (p : Parameters) (H : XferS11Inputs p) (est : UniformEstimates p)
    (hmix : S01.ASM5PairMixedBoundInput p) : S18PairCor139Input p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨cD, cE, hcD, hcE, hfullDE, hfullED⟩ := hmix D E hD hDpre hE hEpre
  obtain ⟨a, b, ha, hab, hmixDE, hmixED⟩ :=
    Bridges.asm5_pairMixedLocality_of_xfer p H D E hD hDpre hE hEpre
  obtain ⟨hdDE, hdED⟩ := e24_i11DensityInput_both p hfullDE hfullED ha hab hmixDE hmixED
  exact s18_cor139_of_density p H est hD hDpre hE hEpre hcD hcE hdDE hdED

/-- **The plan-of-record field `ASM5PairPredecessorField`** from Proposition 12.7's bounded balls,
Corollary 13.9 for every canonical pair, and SV-18's per-pair data without Corollary 13.9. No form
of the transfer bundle appears. -/
theorem s18_asm5PairPredecessorField_of_cor139 (p : Parameters)
    (hB : I13CanonicalBoundedBallsInput p) (hcor : S18PairCor139Input p)
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ S18PairPredecessorDataN p D E c AUp pUp ARev pRev) :
    S01.ASM5PairPredecessorField p := by
  refine s18_asm5PairPredecessorField_of_balls p hB
    (fun D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀ => ?_)
  obtain ⟨c₀, C₀, hc₀, hlow, hup₀, hnd⟩ := hcor D E hD hDpre hE hEpre
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    hdata D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  exact ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X.toData hc₀ hlow hup₀ hnd⟩

end PositiveQMetric

#print axioms PositiveQMetric.s18_pairCor139_of_mixed
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_cor139
