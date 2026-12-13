import LocalMeasureNonexistence.Final.MainPlug

/-!
# Provider of `LocalMeasureNonexistence.theorem12` (reserved at the statement freeze)

Implementation module of the frozen anchor `LocalMeasureNonexistence.Frozen.Theorem12`
(`LocalMeasureNonexistence/Frozen/Theorem12.lean`). Export: `LocalMeasureNonexistence.Provider.theorem12`, proving the anchor's
statement by `LocalMeasureNonexistence.Final.theorem12_main` (PLUG-LM-4). Binder form as for `repIndep` (ruling LM11): the anchor
binds its hypotheses before the colon and the pinned guard admits only `by exact <export>`, so the data are implicit here (fixed by
unification with the anchor's goal, `Q` through the `by assumption` of `hQ`) and the hypotheses are auto-parameters discharged
`by assumption` from the anchor's own binders. It never imports the anchor module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LocalMeasureNonexistence.Provider

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- The frozen anchor's statement (`LocalMeasureNonexistence.theorem12`), in auto-parameter binder form. -/
theorem theorem12 {d : ℕ} {hd : 2 ≤ d} {Q : ℝ} (hQ : 0 < Q := by assumption) (hQd : Q < Real.sqrt (2 * d) := by assumption)
    {m : (U : Domain d) → DistOn U.1 → Measure U.1}
    (hm : ∀ U : Domain d, Measurable (m U) := by assumption)
    (hloc : ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ (V : Domain d) (hVU : V.1 ≤ U.1), ∀ᵐ ω ∂P, ∀ A : Set V.1, MeasurableSet A →
        m U (h ω) ((fun x : V.1 => (⟨x.1, hVU x.2⟩ : U.1)) '' A) =
          m V (restrictOn hVU (h ω)) A := by assumption)
    (hcov : ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ (Ũ : Domain d) (a : Rd d) (r : ℝ) (hr : 0 < r) (hf : ∀ x ∈ Ũ.1, r • x + a ∈ U.1),
      ∀ᵐ ω ∂P, ∀ A : Set Ũ.1, MeasurableSet A →
        m Ũ (restrictOn (V := Ũ.1) (U := preOpens r a U.1) hf (distAffine hr.ne' a (h ω)) +
            Distribution.ofFun Ũ.1 (fun _ => Q * Real.log r) volume ⊤) A =
          m U (h ω) ((fun x : Ũ.1 => (⟨r • x.1 + a, hf x.1 x.2⟩ : U.1)) '' A) := by assumption) :
    Xor
      (∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h → ∀ᵐ ω ∂P, m U (h ω) = 0)
      (∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
          ∀ᵐ ω ∂P, ∀ O : Set U.1, IsOpen O → O.Nonempty → m U (h ω) O = ∞) ∧
    ((∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
          ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (m U (h ω))) →
      ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h → ∀ᵐ ω ∂P, m U (h ω) = 0) :=
  LocalMeasureNonexistence.Final.theorem12_main d hd Q hQ hQd m hm hloc hcov

end LocalMeasureNonexistence.Provider
