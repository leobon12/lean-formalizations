import LocalMeasureNonexistence.Final.Main
import LocalMeasureNonexistence.Root.Infinite

/-!
# FINAL, unconditional: `theorem12_main` (the frozen LM Theorem 1.2 statement)

`theorem12_main` has exactly the statement of the frozen anchor `LocalMeasureNonexistence.theorem12`
(`LocalMeasureNonexistence/Frozen/Theorem12.lean`, copied by script), proved by `theorem12_main_of` (P-LM-FINAL) with XINF's landed
`Root.hat_inf_of_not_zero`; the plug rehearsed in `planning/drafts/P-LM-FINAL/Compose.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LocalMeasureNonexistence.Final

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **LM Theorem 1.2**, unconditional (the frozen anchor's statement). -/
theorem theorem12_main (d : ℕ) (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    (m : (U : Domain d) → DistOn U.1 → Measure U.1)
    (hm : ∀ U : Domain d, Measurable (m U))
    (hloc : ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ (V : Domain d) (hVU : V.1 ≤ U.1), ∀ᵐ ω ∂P, ∀ A : Set V.1, MeasurableSet A →
        m U (h ω) ((fun x : V.1 => (⟨x.1, hVU x.2⟩ : U.1)) '' A) =
          m V (restrictOn hVU (h ω)) A)
    (hcov : ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ (Ũ : Domain d) (a : Rd d) (r : ℝ) (hr : 0 < r) (hf : ∀ x ∈ Ũ.1, r • x + a ∈ U.1),
      ∀ᵐ ω ∂P, ∀ A : Set Ũ.1, MeasurableSet A →
        m Ũ (restrictOn (V := Ũ.1) (U := preOpens r a U.1) hf (distAffine hr.ne' a (h ω)) +
            Distribution.ofFun Ũ.1 (fun _ => Q * Real.log r) volume ⊤) A =
          m U (h ω) ((fun x : Ũ.1 => (⟨r • x.1 + a, hf x.1 x.2⟩ : U.1)) '' A)) :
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
  theorem12_main_of (fun {d} => Root.hat_inf_of_not_zero) d hd Q hQ hQd m hm hloc hcov

end LocalMeasureNonexistence.Final
