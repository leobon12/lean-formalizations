import PositiveQMetric.Prelim.E24CappedMeasurable
import PositiveQMetric.Prelim.E24CrossingLocality
import PositiveQMetric.S01.OpenInputs5

/-!
# E-24 round 4: ASM-5's field 6 (`ASM5PairLabelLocalityInput`)

For every canonical `PreStrong` pair `(D, E)` and every profile `c` (no property of `c` is used),
the capped-witness event and the lower-crossing event of Lemma 13.29 are a.e. equal to events
measurable for the field on `ann z (64^j/8) ((4√d+1) 64^j)` modulo constants, in both orders.

* capped witness: §12's local rule (`PreStrong.locality`) gives equal internal metrics on the
  annulus for fields agreeing there modulo constants (`e24_cappedWitness_of_sameInternal`);
  Weyl scaling recentres the unit (`e24_cappedEvent_iff_recentered`); Lemma A.8 with A.2/A.4/A.9
  makes the event null-measurable (`e24_nullMeasurable_cappedEvent`); the fibre-constant
  selection of Lemma A.8 gives the local version (`e24_localVersion_of_fiber`).
* lower crossing: the global boundary-to-boundary distance is the internal one on the middle
  shell (`e24_crossing_iff_internal`), which needs Euclidean continuity of metric curves, i.e.
  bounded metric balls (`I13CanonicalBoundedBallsInput`, the only input).
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Assembly Interfaces

/-- Lemma 13.29's label locality for one ordered pair, constants `a = 1/8`, `b = 4√d + 1`. -/
theorem e24_cappedLabelLocality_bb (p : Parameters) (hBB : I13CanonicalBoundedBallsInput p)
    {A B : Rule p} (hA : Canonical p A) (hApre : PreStrong p A) (hBpre : PreStrong p B)
    (c : ℝ → ℝ) :
    E24CappedLabelLocalityInput p A B c (1 / 8) (4 * Real.sqrt p.d + 1) :=
  ⟨e24_cappedEventLocal_of_meas p hApre hBpre c (fun cc AH z _ =>
      e24_nullMeasurable_cappedEvent p hApre.borel hBpre.borel c z _ cc AH),
    e24_crossingEventLocal_bb p hBB hA hApre c⟩

/-- **ASM-5's field 6, from bounded metric balls of canonical rules.** -/
theorem e24_asm5PairLabelLocality_bb (p : Parameters) (hBB : I13CanonicalBoundedBallsInput p) :
    S01.ASM5PairLabelLocalityInput p := by
  intro D E hD hDpre hE hEpre c _ _
  have hsq := Real.sqrt_nonneg (p.d : ℝ)
  exact ⟨1 / 8, 4 * Real.sqrt p.d + 1, by norm_num, by linarith,
    e24_cappedLabelLocality_bb p hBB hD hDpre hEpre c,
    e24_cappedLabelLocality_bb p hBB hE hEpre hDpre c⟩

/-- **ASM-5's field 6 from `XferS11Inputs`**, which `sv01_21_theorem_1_2_open5` already derives
from the bundle's fields `convBernstein` and `prop112` (and `0 < Q p`). -/
theorem e24_asm5PairLabelLocality (p : Parameters) (H : XferS11Inputs p) :
    S01.ASM5PairLabelLocalityInput p :=
  e24_asm5PairLabelLocality_bb p (I13CanonicalBoundedBallsInput_holds H)

/-- **Field 6 is implied by other fields of ASM-5's bundle**: it follows from `0 < Q p` and the
fields `convBernstein` and `prop112`, through `asm5_xferS11Inputs`, exactly as
`sv01_21_theorem_1_2_open5` derives `xfer`. -/
theorem e24_asm5PairLabelLocality_of_bundle (p : Parameters) (hQ : 0 < Assembly.Q p)
    (h : S01.Theorem12OpenInputs5 p) : S01.ASM5PairLabelLocalityInput p :=
  e24_asm5PairLabelLocality p (S01.asm5_xferS11Inputs p hQ h.convBernstein h.prop112)

end PositiveQMetric
