import PositiveQMetric.S10.LimitShellMeas
import PositiveQMetric.S14.BridgedGuardedLabels

/-!
# PR-SV-10 round 4 (ruling Q28): the guarded bundle `PairSrcInputsG` for every canonical pair

PR-SV-14's round 7 (F21) showed that `PairSrcInputs` is uninhabited and replaced it by the guarded
bundle `PairSrcInputsG` (fine-edge moments at `r > 0` only), which feeds ASM-5's field 4 through
`asm5_pairMixedBound_of_srcG`. With the tight rule profiles `s10lRuleProfile`:

* `hprofE`, `hprofR`, the constants: `s10l_ruleProfile_ratio`, `s10l_ruleProfile_rel`;
* `hinv`: `s10l_pairHinv`; `hmom`: `s10l_pairHmom`;
* `hY`: `s10l_ruleShellMeas` (random-weight measurability, `S10/LimitShellMeas.lean`);
* `hYm`: `s10l_ruleFineEdgeMeas` (every label measurable, everywhere);
* `R`, `hind`: INDEP-1's `pairSrc_hind` (`R = sepR d`).

The only field not proved here is the guarded fine-edge upper moment, stated verbatim as
`S10lRuleFineMomentInput E c` (fields `pm`, `hpm`, `Cm`, `hCm`, `hmomY`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-- The guarded fine-edge moments of `PairSrcInputsG` (its fields `pm`, `hpm`, `Cm`, `hCm`,
`hmomY`, verbatim) for the rule `E` with profile `c`. -/
def S10lRuleFineMomentInput [NeZero p.d] (E : Rule p) (c : ℝ → ℝ) : Prop :=
  ∃ pm : ℝ, 0 < pm ∧ ∃ Cm : ℝ≥0∞, Cm ≠ ⊤ ∧
    ∀ z r, 0 < r → ∀ m b i neg, (∫⁻ ω, fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) c
      z r m b i neg ω ^ pm ∂srcP) ≤ Cm

/-- **`PairSrcInputsG p D E cD cE` with the tight profiles of two canonical rules**, from XFER-1's
bundle, I06's `UniformEstimates` and the guarded fine-edge moments of `E`. -/
theorem s10l_pairSrcInputsG [NeZero p.d] (H : XferS11Inputs p) (est : UniformEstimates p)
    {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (hfine : S10lRuleFineMomentInput E (s10lRuleProfile p E)) :
    Nonempty (PairSrcInputsG p D E (s10lRuleProfile p D) (s10lRuleProfile p E)) := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  obtain ⟨hτ, hτ5, ha, hdecay⟩ := s10l_constants p.d
  obtain ⟨C₀, hC₀, hprofE⟩ := s10l_ruleProfile_ratio est hE
  obtain ⟨Cprof, hCprof, hprofR⟩ := s10l_ruleProfile_rel est hD hE hτ
  obtain ⟨pm, hpm, Cm, hCm, hmomY⟩ := hfine
  obtain ⟨Cinv, hCinv, hmom⟩ := s10l_pairHmom hd H est hD hE ha
  have hshD := s10l_ruleShellMeas H hD
  have hshE := s10l_ruleShellMeas H hE
  exact ⟨{ Q := Q p, τ := 1 / 10, a := 10 * ((p.d : ℝ) + 1), C₀ := C₀, Cprof := Cprof
           hQ := H.hQ, hτ := hτ, hτ5 := hτ5, ha := ha, hdecay := hdecay, hC₀ := hC₀
           hCprof := hCprof, hprofE := hprofE, hprofR := hprofR
           pm := pm, hpm := hpm, Cm := Cm, hCm := hCm
           hYm := s10l_ruleFineEdgeMeas E hE.1 _, hmomY := hmomY
           R := sepR p.d, hind := pairSrc_hind H hE hEpre _
           Cinv := Cinv, hCinv := hCinv, Lm := 0
           hY := fun z r _ m ℓ v => by
             cases m
             · exact ((aemeasurable_const (b := (ENNReal.ofReal _))).div (hshD z r ℓ v)).pow_const _
             · exact ((aemeasurable_const (b := (ENNReal.ofReal _))).div (hshE z r ℓ v)).pow_const _
           hmom := fun z r _ hr ℓ _ m v => hmom z r hr ℓ m v
           hinv := s10l_pairHinv hd H est hD }⟩

/-- **ASM-5's field 4 (`pairMixedBound`) in its frozen form** through PR-SV-14's guarded chain
`asm5_pairMixedBound_of_srcG`: only the guarded fine-edge moments of every canonical
`PreStrong` rule remain. -/
theorem s10l_asm5_pairMixedBoundG (p : Parameters) [NeZero p.d] (H : XferS11Inputs p)
    (est : UniformEstimates p)
    (hin : ∀ D : Rule p, Canonical p D → PreStrong p D →
      S10lRuleFineMomentInput D (s10lRuleProfile p D)) :
    S01.ASM5PairMixedBoundInput p :=
  asm5_pairMixedBound_of_srcG p H fun D E hD hDpre hE hEpre =>
    ⟨s10lRuleProfile p D, s10lRuleProfile p E, s10l_ruleProfile_pos est hD,
      s10l_ruleProfile_pos est hE, s10l_pairSrcInputsG H est hD hE hEpre (hin E hE hEpre),
      s10l_pairSrcInputsG H est hE hD hDpre (hin D hD hDpre)⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.s10l_pairSrcInputsG
#print axioms PositiveQMetric.S14.s10l_asm5_pairMixedBoundG
