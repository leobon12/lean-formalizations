import PositiveQMetric.S09.R7FieldOneT12Four
import PositiveQMetric.S01.OpenInputs8

/-!
# Round 7 (integration corollary): Theorem 1.2 from three fields (`Theorem12OpenInputs8` minus (9.8))

ASM-8 (`S01/OpenInputs8.lean`, f6601ffa9) keeps four named inputs: `convBernstein`, `pairPredecessors`,
`prelimitCoreMoments`, `transferCount`; it supplies `pinnedCore` by T08-VX's `t08vu_pinnedCore` from
`UniformEstimates p`. Round 7 proves `UniformEstimates p` outright (`s09_uniformEstimates_holds`), so:

* `s09_pinnedCore_holds`: `∀ b, S10IntPinnedCore p (s10fA p.d b)` from `0 < Q p` alone;
* `s09_theorem_1_2_open8_noConv`: **Theorem 1.2 from `pairPredecessors`, `prelimitCoreMoments`,
  `transferCount`**, and `s09_frozen_theorem12_open8_noConv`, the frozen conclusion of
  `STMTREC.theorem12` verbatim from the same three fields;
* `s09_theorem_1_2_of_open8`: the same from a `Theorem12OpenInputs8` record, without reading its
  field `convBernstein`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces S11

/-- **The field `pinnedCore` of recount 7 from `0 < Q p` alone** (T08-VX with round 7's
`UniformEstimates`). -/
theorem s09_pinnedCore_holds (p : Parameters) (hQ : 0 < Q p) :
    ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b) :=
  t08vu_pinnedCore hQ (s09_uniformEstimates_holds p hQ)

/-- **Theorem 1.2 from three fields**: `pairPredecessors`, `prelimitCoreMoments`, `transferCount`
(`Theorem12OpenInputs8` without `convBernstein`). -/
theorem s09_theorem_1_2_open8_noConv (p : Parameters) (hQ : 0 < Q p)
    (pairPredecessors : ASM5PairPredecessorField p)
    (prelimitCoreMoments : T131MPrelimitCoreMoments p)
    (transferCount : Asm6TransferCountField p) : Theorem12Statement p :=
  s09_theorem_1_2_open7_four p hQ (s09_pinnedCore_holds p hQ) pairPredecessors prelimitCoreMoments
    transferCount

/-- Theorem 1.2 from a `Theorem12OpenInputs8` record without reading its field `convBernstein`. -/
theorem s09_theorem_1_2_of_open8 (p : Parameters) (hQ : 0 < Q p) (h : Theorem12OpenInputs8 p) :
    Theorem12Statement p :=
  s09_theorem_1_2_open8_noConv p hQ h.pairPredecessors h.prelimitCoreMoments h.transferCount

/-- SV-01.21's frozen conclusion of `STMTREC.theorem12`, verbatim, from `0 < upperExponent p` and the
three fields `pairPredecessors`, `prelimitCoreMoments`, `transferCount`. -/
theorem s09_frozen_theorem12_open8_noConv (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p)
    (pairPredecessors : ASM5PairPredecessorField p)
    (prelimitCoreMoments : T131MPrelimitCoreMoments p)
    (transferCount : Asm6TransferCountField p) :
    ∃ q : Scale, STMTREC.upperExponent p = (q.1 : EReal) ∧
      Tendsto (fun ε : Scale => Real.log (Assembly.a p ε) / Real.log ε.1)
        Assembly.smallScales (𝓝 (1 - p.ξ.1 * q.1)) ∧
      (∀ r : Scale, Tendsto
        (fun ε : Scale => Assembly.a p (Assembly.mulScale r ε) / Assembly.a p ε)
        Assembly.smallScales (𝓝 (r.1 ^ (1 - p.ξ.1 * q.1)))) ∧
      ∃ D : Assembly.Rule p,
        STMTREC.IsStrongAssignment p q D ∧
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
        (∀ E : Assembly.Rule p, STMTREC.IsStrongAssignment p q E →
          (∃ c : ℝ, 0 < c ∧ Assembly.WeylEquivalent E D c) ∧
          (Assembly.Normalized E → Assembly.WeylEquivalent E D 1)) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
          (∀ᵐ ω ∂P, Assembly.OneCompleteGeodesicComponent (D (h ω)) ∧
            Assembly.BoundedSetsEuclideanBounded (D (h ω))) ∧
          ∀ (U : TopologicalSpace.Opens (Space p.d)),
            IsConnected (U : Set (Space p.d)) →
            ∀ (x y : Space p.d), x ∈ U → y ∈ U →
              ∀ᵐ ω ∂P, Assembly.internal (D (h ω)) U x y < ∞ := by
  have hQ' : 0 < Q p := by
    rw [frozen_upperExponent_eq] at hQ
    exact_mod_cast hQ
  exact sv01_21_frozen_theorem12 p hQ (s09_theorem_1_2_open8_noConv p hQ' pairPredecessors
    prelimitCoreMoments transferCount)

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.s09_pinnedCore_holds
#print axioms PositiveQMetric.S01.s09_theorem_1_2_open8_noConv
#print axioms PositiveQMetric.S01.s09_theorem_1_2_of_open8
#print axioms PositiveQMetric.S01.s09_frozen_theorem12_open8_noConv
