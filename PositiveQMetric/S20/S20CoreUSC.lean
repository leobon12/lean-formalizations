import PositiveQMetric.S20.S20CoreConnect

/-!
# S20-CoreSplit, piece 4: upper semicontinuity of the certified cost (proved)

Paper: Lemma 13.39's proof, text 4763–4769 (with Lemma 13.38).
`s20cUSCInput_holds`: from PR-SV-20's `S20ObstacleFamily.persist`, `exists_adm` and
`s20_certifiedCost_usc`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **Piece 4 of Lemma 13.39's core: upper semicontinuity of the certified cost** (text
4763–4769). For every frame and mark slots with a valid routing region, almost surely the certified
cost is upper semicontinuous on the obstacles of the window fibre that miss a filled mark (moving
window anchors reach the limiting anchor at vanishing internal cost — Lemma 13.38 — and forbidden
traces vary upper semicontinuously). With compactness (piece 1) the cost supremum is finite.
**Status: proved** (`s20cUSCInput_holds`). -/
def S20cUSCInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → ∀ Dcomp : Rule p, ∀ c₀ : ℝ,
  ∀ (Fr : S20cFrame p Ecan) (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω), S20cFrameValid Fr →
    ∀ᵐ g ∂normLGFLaw p.d, UpperSemicontinuousOn (S20cCertCost Fr Mk g) (S20cFibM Fr Mk g)

/-- **Piece 4 is proved**: PR-SV-20's persistence of admissible certificates
(`S20ObstacleFamily.persist`, with Lemma 13.38 at the anchors, `anchor_m`/`anchor_p`) and their
existence (`exists_adm`, SV-20.6) give upper semicontinuity (`s20_certifiedCost_usc`). -/
theorem s20cUSCInput_holds (p : Parameters) : S20cUSCInput p := by
  intro Ecan hCan hE Dcomp c₀ Fr Mk hval
  obtain ⟨hΩo, hΩc, -, -⟩ := hval
  filter_upwards [s20c_ae_sample p hCan hE] with g ⟨hcont, hbox, hdense⟩
  exact s20_certifiedCost_usc ((S20cFam Fr Mk g).cost_nonneg (Mk.cat Fr g))
    ((S20cFam Fr Mk g).exists_adm (Mk.cat Fr g) (d' := p.dimension) hcont hbox hdense hΩo hΩc)
    ((S20cFam Fr Mk g).persist (Mk.cat Fr g))

end PositiveQMetric
