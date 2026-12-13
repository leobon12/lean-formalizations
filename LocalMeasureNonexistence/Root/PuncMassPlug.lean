import LocalMeasureNonexistence.Root.PuncMass
import LocalMeasureNonexistence.Root.RootedLaw

/-!
# ROOTMASS, unconditional

`ae_rooted_mass_eq` (probe l. 434–438, packet ROOTMASS) from `ae_rooted_mass_eq_of` (P-LM-ROOTMASS) with ROOTLAW's landed
`isAdmissible_rootField`; the term rehearsed in `planning/drafts/P-LM-ROOTMASS/Plug.lean`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Root

variable {d : ℕ}

/-- ROOTMASS (`LM:eq22#pieces`, `LM:eq22`): on `E`, the global mass of the rooted field on `B(z,r)∖{z}` equals the
punctured-ball assignment's total mass. -/
theorem ae_rooted_mass_eq (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U))
    (hloc : IsLocal hd m) (z : Rd d) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ p ∂(hatP d), rootField Q z p ∈ locEvent m →
      m (univD d) (restrictTo (univD d).1 (rootField Q z p)) (Subtype.val ⁻¹' (Metric.ball z r \ {z})) =
        m (puncBall hd z r hr) (restrictTo (puncBall hd z r hr).1 (rootField Q z p)) univ := by
  exact ae_rooted_mass_eq_of isAdmissible_rootField hd Q m hm hloc z r hr

end LocalMeasureNonexistence.Root
