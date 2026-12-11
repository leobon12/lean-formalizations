import PositiveQMetric.Frozen.UpperExponent
import PositiveQMetric.Frozen.IsStrongAssignment
import PositiveQMetric.S01.OpenInputs18
import PositiveQMetric.S18.O1CoreIClk
import PositiveQMetric.S18.O1WitMenuAmp
import PositiveQMetric.S18.O1WitTrialB

/-!
# Provider of `PositiveQMetric.STMTREC.theorem12` (seal, ruling Q77)

Provider identity reserved by STMT-REC and kept by packet FREEZE-1 (ruling Q12): module
`PositiveQMetric.StatementProvider.Theorem12`, export `PositiveQMetric.StatementProvider.theorem12`. The frozen anchor
`PositiveQMetric/Frozen/Theorem12.lean` (Theorem 1.2 in full) is proved here, with exactly the anchor's statement, from recount 18
(`S01/OpenInputs18.lean`: fields 1–3 closed; field 4 via `o16c7e_field_clk`; Lemma 13.28 via `o1final_holds_clk_D`) with both of
its inputs discharged: the construction's insertion room `o1persCoreClk_holds` (`S18/O1CoreIClk.lean`) and Lemma 13.30's witnesses
`o1witMenu_holds_trial` from `o1witTrialB_holds` (`S18/O1WitMenuAmp.lean`, `S18/O1WitTrialB.lean`).

The parameter set is implicit and the premise `0 < Q(ξ)` is filled from the context (`:= by assumption`), so that the frozen anchor's
body is the guard's trivial assembly `by exact PositiveQMetric.StatementProvider.theorem12`. This module never imports the frozen
theorem modules.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.STMTREC

/-- **Theorem 1.2 in full**, with exactly the statement of the frozen anchor `PositiveQMetric.STMTREC.theorem12`. -/
theorem _root_.PositiveQMetric.StatementProvider.theorem12 {p : Assembly.Parameters}
    (hQ : 0 < upperExponent p := by assumption) :
    ∃ q : Scale, upperExponent p = (q.1 : EReal) ∧
      Tendsto (fun ε : Scale => Real.log (Assembly.a p ε) / Real.log ε.1)
        Assembly.smallScales (𝓝 (1 - p.ξ.1 * q.1)) ∧
      (∀ r : Scale, Tendsto
        (fun ε : Scale => Assembly.a p (Assembly.mulScale r ε) / Assembly.a p ε)
        Assembly.smallScales (𝓝 (r.1 ^ (1 - p.ξ.1 * q.1)))) ∧
      ∃ D : Assembly.Rule p,
        IsStrongAssignment p q D ∧
        Assembly.Normalized D ∧
        Assembly.JointConvergence p D ∧
        Assembly.ReferenceConvergence p D ∧
        (AEMeasurable (Assembly.reference D) (HigherDimLQGMetric.normLGFLaw p.d) ∧
          (∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
            0 < Assembly.reference D h ∧ Assembly.reference D h < ∞) ∧
          (∀ t : ℝ≥0∞, HigherDimLQGMetric.normLGFLaw p.d
            {h | Assembly.reference D h = t} = 0) ∧
          ∀ m : ℝ≥0∞, SupercriticalLQGUniqueness.IsMedian
            (HigherDimLQGMetric.normLGFLaw p.d) (Assembly.reference D) m ↔ m = 1) ∧
        (∀ E : Assembly.Rule p, IsStrongAssignment p q E →
          (∃ c : ℝ, 0 < c ∧ Assembly.WeylEquivalent E D c) ∧
          (Assembly.Normalized E → Assembly.WeylEquivalent E D 1)) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
          (∀ᵐ ω ∂P, Assembly.OneCompleteGeodesicComponent (D (h ω)) ∧
            Assembly.BoundedSetsEuclideanBounded (D (h ω))) ∧
          ∀ (U : TopologicalSpace.Opens (Space p.d)),
            IsConnected (U : Set (Space p.d)) →
            ∀ (x y : Space p.d), x ∈ U → y ∈ U →
              ∀ᵐ ω ∂P, Assembly.internal (D (h ω)) U x y < ∞ :=
  PositiveQMetric.sv01_21_frozen_theorem12_open18 p hQ
    ⟨PositiveQMetric.o1persCoreClk_holds p,
      PositiveQMetric.o1witMenu_holds_trial p (PositiveQMetric.o1witTrialB_holds p)⟩

end PositiveQMetric.STMTREC
