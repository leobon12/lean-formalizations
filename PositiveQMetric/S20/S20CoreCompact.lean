import PositiveQMetric.S20.S20CoreDefs

/-!
# S20-CoreSplit, piece 1: the compact obstacle class (with the moduli event)

Paper: Lemma 13.39's proof, text 4720–4746. Statement only (open); see `S20CoreAssembly.lean`
and `planning/reports/S20-CoreSplit.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **Piece 1 of Lemma 13.39's core: the compact obstacle class, with the moduli event**
(text 4720–4746). For a canonical, strong, normalized `Ecan` there is a fixed annulus `ann 0 a b`
(`a < 1 < b`, containing the unit averaging sphere) such that for every `ε > 0` there are
* an obstacle frame `Fr` (`S20cFrame`: routing region `Ω ⊆ obox 0 4`, open and connected; a
  compact deterministic geometric class `Env` with deterministic traces, windows and anchors; the
  sample's window fibre `Fib g ⊆ Env`), local and Borel at `ann 0 a b` (`S20cFrameLocal`);
* a completed-local event `G` at `ann 0 a b` of failure `≤ ε`,

such that almost surely on `G` the window fibre is compact and every relevant geodesic piece
(`S20cRelevant`: a finite canonical geodesic through `obox 0 1` with endpoints outside
`obox 0 4`) is covered by an obstacle of the fibre (`S20cCovers`: its trace in `Ω` lies in the
obstacle's trace, the two windows lie on the incoming and outgoing sides of the inner visit).
Paper: the span cap (Lemma 13.37 quantiled, 4728–4731; now `thinShellSpanCapInputR_holds`), the
moduli (13.34) from local lower shell bounds and occupation (4732–4736), the crossing times and
windows (4737–4741), compactness of the class and of the window fibre (4741–4744; PR-SV-20:
`isCompact_obstacleClass`, `isCompact_internalObstacleWindowFiber`), the measurability of its
tests from the local annular field (4744–4746; PR-SV-20:
`measurableSet_internalObstacleWindowCodeGraph`).
**Status: open.** -/
def S20cObstacleClassInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ ∀ ε : ℝ, 0 < ε →
      ∃ Fr : S20cFrame p Ecan, S20cFrameValid Fr ∧ S20cFrameLocal Fr a b ∧
        ∃ G : Set (Distribution p.d), S20cCL p a b G ∧ (normLGFLaw p.d).real Gᶜ ≤ ε ∧
          ∀ᵐ g ∂normLGFLaw p.d, g ∈ G → IsCompact (Fr.Fib g) ∧
            ∀ J c e t, S20cRelevant (Ecan g).toExtMetric J c e t →
              ∃ o ∈ Fr.Fib g, S20cCovers Fr.Ω (Fr.Tr o) (Fr.Wm o) (Fr.Wp o) J c e t

end PositiveQMetric
