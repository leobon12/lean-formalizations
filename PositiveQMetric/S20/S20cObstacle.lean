import PositiveQMetric.S20.S20cObstacleFrame
import PositiveQMetric.S20.S20CoreCompact

/-!
# S20c-Obstacle: Lemma 13.39's core input 1 from the covering event of SV-20.3

Paper: Lemma 13.39's proof, pp. 89–90, text 4720–4746. Packet S20c-Obstacle; see
`planning/reports/S20c-Obstacle.md`.

`S20cObstacleClassInput` (`S20CoreCompact.lean`) asks for an obstacle frame that is valid, local
and Borel, together with a completed-local event of failure `≤ ε` on which the window fibre is
compact and covers every relevant geodesic piece. The frame is PR-SV-20's code frame
(`S20cCodeData.frame`, `S20cObstacleFrame.lean`), whose validity, locality and Borel structure are
proved there. This file proves the target from the covering event of SV-20.3 stated for that
frame, `S20cCodeEventInput`; compactness of the fibre on the event is PR-SV-20's
`isCompact_internalObstacleWindowFiber` on the almost sure set of Lemma 12.10 and
Proposition 12.7. The covering event itself is reduced further, to the moduli event (span cap,
inverse Hölder bound, occupation modulus, crossing lower bounds), in `S20cObstacleCover.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The covering event of SV-20.3 for PR-SV-20's code frame** (text 4728–4744). For a
canonical, strong, normalized `Ecan` there is a fixed annulus `ann 0 a b ⊇ s20Annulus`
(`a < 1 < b`) such that for every `ε > 0` there are deterministic code data `D` (span, moduli,
window size and separation, cutoff, port band, trace buffer, routing region) and a
completed-local event `G` at `ann 0 a b` of failure `≤ ε` on which almost surely every relevant
geodesic piece is covered by a code of the internal window fibre `s20Fiber`: its trace in the
routing region lies in the code's trace and the two windows lie on the incoming and the outgoing
side of the inner visit. -/
def S20cCodeEventInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ s20Annulus p.d ⊆ ann 0 a b ∧ ∀ ε : ℝ, 0 < ε →
      ∃ D : S20cCodeData p.d, ∃ G : Set (Distribution p.d), S20cCL p a b G ∧
        (normLGFLaw p.d).real Gᶜ ≤ ε ∧
        ∀ᵐ g ∂normLGFLaw p.d, g ∈ G → ∀ J c e t, S20cRelevant (Ecan g).toExtMetric J c e t →
          ∃ o ∈ D.fib (Ecan g).toExtMetric, S20cCovers D.Ω (s20CodeTrace D.K₂ o)
            (s20CodeWindow D.A D.h D.K₂ o false) (s20CodeWindow D.A D.h D.K₂ o true) J c e t

/-- **Lemma 13.39's core input 1 from the covering event.** The frame is PR-SV-20's code frame
(valid, local and Borel: `S20cCodeData.frame_valid`, `S20cCodeData.frame_local`); on the event,
almost surely the fibre is PR-SV-20's compact internal fibre and contains the covering codes. -/
theorem s20cObstacleClassInput_of_codeEvent (p : Parameters) (h : S20cCodeEventInput p) :
    S20cObstacleClassInput p := by
  intro Ecan hcan hE hN
  obtain ⟨a, b, ha, ha1, hb1, hab, hev⟩ := h Ecan hcan hE hN
  refine ⟨a, b, ha, ha1, hb1, fun ε hε => ?_⟩
  obtain ⟨D, G, hG, hGε, hcov⟩ := hev ε hε
  refine ⟨D.frame Ecan, D.frame_valid Ecan, D.frame_local hcan hE hab, G, hG, hGε, ?_⟩
  filter_upwards [hcov, S20cCodeData.ae_sampleGood hcan hE.1] with g hg hgd hgG
  rw [D.frame_fib Ecan g hgd]
  exact ⟨isCompact_internalObstacleWindowFiber (Ecan g) hgd.2 hgd.1 D.hKp D.hKpO D.A D.M D.α D.β
    D.h D.τ D.hA D.χ D.hα D.hβ.le D.hh.le, hg hgG⟩

#print axioms s20cObstacleClassInput_of_codeEvent

end PositiveQMetric
