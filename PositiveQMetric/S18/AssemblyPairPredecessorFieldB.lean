import PositiveQMetric.S18.AssemblyPairPredecessorField
import PositiveQMetric.Interfaces.I13ReferenceLaw

/-!
# The plan-of-record field `pairPredecessors` from Proposition 12.7's bounded balls

`s18_asm5PairPredecessorField_of_data` (`AssemblyPairPredecessorField.lean`) proves
`S01.ASM5PairPredecessorField p` (ruling Q27, `Theorem12OpenInputs5.pairPredecessors`) from the
a.s. good fields of canonical `PreStrong` rules and SV-18's per-pair data. Of the three facts in
`s18GoodField`, Weyl's identity and the length property are part of `PreStrong`; the third,
metric continuity of the identity, follows from Euclidean-bounded metric balls. So the good
fields need only I13's `I13CanonicalBoundedBallsInput p` (Proposition 12.7 for every canonical
rule), which every form of the transfer bundle supplies: `I13CanonicalBoundedBallsInput_holds`
for `XferS11Inputs`, and PR-SV-11's `I13CanonicalBoundedBallsInput_holdsA` for the corrected
`XferS11InputsA` (ruling Q27(a)); IF-10's original-space good event also gives it
(`i13_boundedBalls_of_originalSpaceGood`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The good fields from bounded balls.** For a canonical `PreStrong` rule, Proposition 12.7's
bounded balls give `s18GoodField` almost surely (Weyl's identity and the length property come
from `PreStrong`). -/
theorem s18GoodField_ae_of_balls (p : Parameters) (hB : I13CanonicalBoundedBallsInput p)
    {D : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) :
    ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p D := by
  have hh := i11_isNormalizedLGF_id p
  have hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric := hB D hD
  filter_upwards [hDpre.weyl (i11Law p) id hh.1.isLGFPlusCont,
    hDpre.length (i11Law p) id hh.1.isLGFPlusCont, hballs] with h hW hL hBh
  refine ⟨fun f x y => hW f x y, hL, ?_⟩
  apply LSCMetric.continuous_val_of_bounded_balls
  intro x
  have hb := hBh x 1 ENNReal.one_lt_top
  refine hb.subset fun y hy => ?_
  have hy' : (D h).toExtMetric (y, x) ≤ 1 := hy
  show (D h).toExtMetric (x, y) ≤ 1
  rw [(D h).toExtMetric.comm]
  exact hy'

/-- **The plan-of-record field `ASM5PairPredecessorField` from bounded balls** (I13's input) and
SV-18's per-pair data. -/
theorem s18_asm5PairPredecessorField_of_balls (p : Parameters)
    (hB : I13CanonicalBoundedBallsInput p)
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ S18PairPredecessorData p D E c AUp pUp ARev pRev) :
    S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_data p (fun _ hD hDpre => s18GoodField_ae_of_balls p hB hD hDpre)
    hdata

/-- The same from IF-10's original-space good event (which contains the bounded balls). -/
theorem s18_asm5PairPredecessorField_of_originalSpaceGood (p : Parameters)
    (hfield : FieldDeterminationStatement p) (horiginal : I10OriginalSpaceGoodInput p)
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ S18PairPredecessorData p D E c AUp pUp ARev pRev) :
    S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_balls p (i13_boundedBalls_of_originalSpaceGood p hfield horiginal)
    hdata

end PositiveQMetric

#print axioms PositiveQMetric.s18GoodField_ae_of_balls
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_balls
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_originalSpaceGood
