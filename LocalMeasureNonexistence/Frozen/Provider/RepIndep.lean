import LocalMeasureNonexistence.RepIndep.Main

/-!
# Provider of `LocalMeasureNonexistence.repIndep` (reserved at the statement freeze)

Implementation module of the frozen anchor `LocalMeasureNonexistence.Frozen.RepIndep`
(`LocalMeasureNonexistence/Frozen/RepIndep.lean`). Export: `LocalMeasureNonexistence.Provider.repIndep`, with exactly the anchor's
statement, proved by `LocalMeasureNonexistence.RepIndep.repIndep_main` (packet RI, `planning/PACKETS-LM.md`). It never imports the
anchor module. While the anchor is DRAFT_SORRY, no module other than the anchor imports this module (quarantine).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

namespace LocalMeasureNonexistence.Provider

open HigherDimLQGMetric

/-- The frozen anchor's statement (`LocalMeasureNonexistence.repIndep`): for every representative `H` of the whole-space LGF and
every independent standard normal `C`, the law of `H + C` is mutually absolutely continuous with `hatHLaw d hd`.

Binder form: the anchor states its hypotheses before the colon, and the pinned guard admits only the sealed body
`by exact LocalMeasureNonexistence.Provider.repIndep`. So the data are implicit here (fixed by unification with the anchor's goal)
and the four hypotheses are auto-parameters discharged `by assumption` from the anchor's own binders; the statement proved is the
anchor's, unchanged. -/
theorem repIndep {d : ℕ} {hd : 2 ≤ d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → DistRd d} {C : Ω → ℝ} (hH : IsWholeSpaceLGF H P := by assumption) (hC : Measurable C := by assumption)
    (hClaw : P.map C = ProbabilityTheory.gaussianReal 0 1 := by assumption)
    (hind : ProbabilityTheory.IndepFun H C P := by assumption) :
    P.map (fun ω => addConst (H ω) (C ω)) ≪ hatHLaw d hd ∧
      hatHLaw d hd ≪ P.map (fun ω => addConst (H ω) (C ω)) :=
  LocalMeasureNonexistence.RepIndep.repIndep_main d hd P H C hH hC hClaw hind

end LocalMeasureNonexistence.Provider
