import PositiveQMetric.S20.S20AnnularCover
import PositiveQMetric.S21.F3TailDefs

/-!
# S20-Annular, consumer check: field 3's `familyLocal` export

`S20Prop1342LocalExport p` (`S21/F3TailDefs.lean:113`, the field `familyLocal` of
`T21R5F3Remaining`) is Proposition 13.42 at labels with the plateau bound (I1) and local
construction events (I2), given Lemma 13.39 in local form. S20-I1I2 proved it from the named input
`S20AnnularCoverInput` (`s20_prop1342_atLabels_local`); `s20AnnularCoverInput_holds_template_spanCapRA`
(`S20AnnularCover.lean`) discharges that input under exactly the export's premises. So the export
holds with no further hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric Interfaces

/-- **Field 3's `familyLocal` export holds**: `S20Prop1342LocalExport p`, from
`s20AnnularCoverInput_holds_template_spanCapRA` (this packet) and S20-I1I2's
`s20_prop1342_atLabels_local` (the comparison input from `I15OptimalConstant`, the plateau bound in
`cubicalRadius` form by `s20i1_plateau_cubical`). -/
theorem s20Prop1342LocalExport_holds (p : Parameters) : S20Prop1342LocalExport p := by
  intro hN Ecan hcan hE hNorm Dcomp hD C hC τ hτ c₀ cA c₁ hτc₀ hcA hc₀ hcc pr hpr
  have H := s20AnnularCoverInput_holds_template_spanCapRA p hN hcan hE hNorm hD hC τ hτ hτc₀ hcA
    hc₀ hcc
  obtain ⟨gain, cpl, hgain, hcpl, hall⟩ :=
    s20_prop1342_atLabels_local p hE hD ⟨C, hC.1, hC.2.1⟩ H hpr
  refine ⟨gain, hgain, fun ε hε => ?_⟩
  obtain ⟨profiles, b, hb, hplat, hlab⟩ := hall ε hε
  refine ⟨profiles, b, cpl, hb, hcpl, s20i1_plateau_cubical hplat, fun z r hr => ?_⟩
  obtain ⟨Ev, -, hpEv, hloc, hworks⟩ := hlab z r hr
  exact ⟨Ev, hloc, hpEv, hworks⟩

end PositiveQMetric

#print axioms PositiveQMetric.s20Prop1342LocalExport_holds
