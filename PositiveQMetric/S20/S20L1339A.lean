import PositiveQMetric.S20.S20L1339AMarks

/-!
# S20-L1339A: Lemma 13.39 in local form (route A)

Target: `S20NormalizedLocalDetourTemplateInput p` (`S20/S20Block.lean`): Lemma 13.39 at centre `0`
and scale `1` under field 3's template premise, with the success event determined by the field
modulo constants in a fixed annulus, for field 3's pair (canonical strong `Ecan`, strong competitor
`Dcomp`) on the pinned law.

Paper: Lemma 13.39, p. 89–90, text 4712–4777.

**Verdict: CONDITIONAL** on one named hypothesis, `S20L1339ACore p`: the local detour construction
of Lemma 13.39's proof (thin-shell span cap, moduli (13.34), compact obstacle class, missed-box
catalog, connectors, upper semicontinuous certified cost, quantile), taken from the amplified marks
of `S20L1339AMarks` instead of from the template's positive probability, and producing
completed-local events (null-measurable, a.s. functions of the recentred field on an open
`V ⊆ ann 0 a b`) instead of `restrictionSigma` events.

Proved here:
* `s20l_normalized_of_completedLocal`: completed-local events suffice (Lemma A.8's selection,
  `e24_localVersion_of_fiber`; the paper's "completed measurability suffices", 4774);
* `s20NormalizedLocalDetourTemplateInput_of_core`: the target from `S20L1339ACore`, the positive
  probability of the template being amplified by `s20l_marks_of_template`
  (`S20/S20L1339AMarks.lean`).

See `planning/reports/S20-L1339A.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The named hypothesis: Lemma 13.39's local construction, given the amplified marks.**
For a canonical strong normalized `Ecan`, a strong competitor `Dcomp` and strict local marks of
ratio `c''` as provided by `S20L1339AMarks`, and every mark ratio `c₀ > c''`: a fixed Euclidean
annulus `ann 0 a b` containing the unit averaging sphere (`a < 1 < b`) such that for every
`ε > 0` there are a deterministic cost `K` and an event `Ev` of completed-local type — null
measurable, and almost surely a function of the field on an open `V ⊆ ann 0 a b` modulo constants
(recentred on the unit sphere, `e24Recentered`) — of failure probability `≤ ε`, on which every
finite canonical geodesic through `obox 0 1` with endpoints outside `obox 0 4` has a protected
marked replacement of cost `≤ K` (`S20LocalDetours … K 1 0 1`).
Paper: Lemma 13.39's proof, text 4718–4777, minus its amplification sentence (4747–4750, proved
here as `S20L1339AMarks`) and minus its last selection step ("completed measurability suffices",
4774, proved here by Lemma A.8, `e24_localVersion_of_fiber`). -/
def S20L1339ACore (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
  ∀ Dcomp : Rule p, Strong p Dcomp →
  ∀ (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) (x₀ : Space p.d) (a₀ b₀ : ℝ) (L : ℕ),
    S20L1339AMarks p Ecan Dcomp q₁ q₂ c c'' a ρin ρout x₀ a₀ b₀ L →
  ∀ c₀ : ℝ, c'' < c₀ →
    ∃ a' b' : ℝ, 0 < a' ∧ a' < 1 ∧ 1 < b' ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
      ∃ (V : TopologicalSpace.Opens (Space p.d)) (Ev : Set (Distribution p.d))
        (Good : Distribution p.d → Prop),
        (V : Set (Space p.d)) ⊆ ann 0 a' b' ∧ NullMeasurableSet Ev (normLGFLaw p.d) ∧
        (∀ᵐ h ∂normLGFLaw p.d, Good h) ∧
        (∀ h h', Good h → Good h' → e24Recentered V 0 1 h = e24Recentered V 0 1 h' →
          (h ∈ Ev ↔ h' ∈ Ev)) ∧
        (normLGFLaw p.d).real Evᶜ ≤ ε ∧
        ∀ᵐ g ∂normLGFLaw p.d, g ∈ Ev →
          S20LocalDetours (Ecan g).toExtMetric (Dcomp g).toExtMetric c₀ K 1 0 1

/-- **Completed-local events suffice** (Lemma A.8's selection, `e24_localVersion_of_fiber`):
null-measurable events that are almost surely functions of the field modulo constants on `V`
give `restrictionSigma`-measurable events with the same probability and consequence. -/
theorem s20l_normalized_of_completedLocal (p : Parameters) (Ecan Dcomp : Rule p) {c₀ : ℝ}
    (h : ∃ a' b' : ℝ, 0 < a' ∧ a' < 1 ∧ 1 < b' ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
      ∃ (V : TopologicalSpace.Opens (Space p.d)) (Ev : Set (Distribution p.d))
        (Good : Distribution p.d → Prop),
        (V : Set (Space p.d)) ⊆ ann 0 a' b' ∧ NullMeasurableSet Ev (normLGFLaw p.d) ∧
        (∀ᵐ h ∂normLGFLaw p.d, Good h) ∧
        (∀ h h', Good h → Good h' → e24Recentered V 0 1 h = e24Recentered V 0 1 h' →
          (h ∈ Ev ↔ h' ∈ Ev)) ∧
        (normLGFLaw p.d).real Evᶜ ≤ ε ∧
        ∀ᵐ g ∂normLGFLaw p.d, g ∈ Ev →
          S20LocalDetours (Ecan g).toExtMetric (Dcomp g).toExtMetric c₀ K 1 0 1) :
    S20NormalizedLocalDetourInput p Ecan Dcomp c₀ := by
  obtain ⟨a', b', ha', ha1, hb1, hε⟩ := h
  refine ⟨a', b', ha', ha1.trans hb1, fun ε hε0 => ?_⟩
  obtain ⟨K, hK, V, Ev, Good, hV, hEv, hGood, hfib, hP, hdet⟩ := hε ε hε0
  let J : TopologicalSpace.Opens (Space p.d) := ⟨ann 0 a' b', isOpen_ann 0 a' b'⟩
  have hS : Metric.sphere (0 : Space p.d) 1 ⊆ J := by
    intro y hy
    have hy1 : ‖y‖ = 1 := by simpa using hy
    change a' < ‖y - 0‖ ∧ ‖y - 0‖ < b'
    rw [sub_zero, hy1]
    exact ⟨ha1, hb1⟩
  obtain ⟨F, hFm, hFeq⟩ := e24_localVersion_of_fiber p (J := J) (V := V) hV 0 one_pos hS Ev hEv
    Good hGood hfib
  refine ⟨K, hK, F, hFm, ?_, ?_⟩
  · have hc : Fᶜ =ᵐ[normLGFLaw p.d] Evᶜ := hFeq.symm.compl
    rw [measureReal_def, measure_congr hc, ← measureReal_def]
    exact hP
  · filter_upwards [hdet, hFeq] with g hg hgF hgFm
    exact hg (by rw [hgF]; exact hgFm)

/-- **S20-L1339A (CONDITIONAL on `S20L1339ACore`).** Lemma 13.39 at centre 0 and scale 1 under
field 3's template premise, as typed in `S20NormalizedLocalDetourTemplateInput`. The template's
positive probability is amplified here to strict local marks near every rational point at
arbitrarily small scales (`s20l_marks_of_template`: exact covariance, locality of the template
modulo constants, Lemma 2.3), and the completed-local events of the named hypothesis are turned into
`restrictionSigma` events (`s20l_normalized_of_completedLocal`). -/
theorem s20NormalizedLocalDetourTemplateInput_of_core (p : Parameters)
    (hcore : S20L1339ACore p) : S20NormalizedLocalDetourTemplateInput p := by
  intro Ecan hCan hE hNorm Dcomp hD C _hopt τ hτ c₀ hc₀
  obtain ⟨L, hM⟩ := s20l_marks_of_template p Ecan Dcomp hE hD C τ hτ
  exact s20l_normalized_of_completedLocal p Ecan Dcomp
    (hcore Ecan hCan hE hNorm Dcomp hD _ _ _ _ _ _ _ _ _ _ L hM c₀ hc₀)

#print axioms s20NormalizedLocalDetourTemplateInput_of_core
#print axioms s20l_normalized_of_completedLocal
#print axioms s20l_marks_of_template
#print axioms s20l_marks_catalog
#print axioms s20l_ae_marks

end PositiveQMetric
