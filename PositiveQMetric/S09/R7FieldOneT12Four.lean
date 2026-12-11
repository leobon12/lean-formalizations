import PositiveQMetric.S09.R7FieldOneT12
import PositiveQMetric.S15.T13ACM

/-!
# Round 7 (integration corollary): Theorem 1.2 from four fields of `Theorem12OpenInputs7`

`s09_theorem_1_2_open7_noConv` (round 7) proves Theorem 1.2 from the five fields of
`Theorem12OpenInputs7` other than `convBernstein`. T13-ACM (`S15/T13ACM.lean`, e28e6202f) derives
the field `annulusCoreMoments` from the A-form bundle, `UniformEstimates` and the open prelimit field
(`t13acm_coreMomentsField`, `t13acm_prelimitAnnulus_of_t131m`). Both the bundle (from `pinnedCore`)
and `UniformEstimates` are now unconditional inputs of round 7, so:

* `s09_annulusCoreMoments_holds`: `T15ConvCoreMomentsField p` from `pinnedCore` and
  `prelimitCoreMoments`;
* `s09_theorem_1_2_open7_four`: **Theorem 1.2 from `pinnedCore`, `pairPredecessors`,
  `prelimitCoreMoments`, `transferCount`**;
* `s09_frozen_theorem12_open7_four`: the frozen conclusion of `STMTREC.theorem12`, verbatim, from
  the same four fields.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces S11

/-- **The field `annulusCoreMoments` from `pinnedCore` and `prelimitCoreMoments`** (T13-ACM's
`t13acm_coreMomentsField` with the bundle and `UniformEstimates` of round 7). -/
theorem s09_annulusCoreMoments_holds (p : Parameters) (hQ : 0 < Q p)
    (pinnedCore : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b))
    (prelimitCoreMoments : T131MPrelimitCoreMoments p) : T15ConvCoreMomentsField p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  have hs : S11StdCappedInput p := s10f_stdCappedInput_of_pinnedCore p est pinnedCore
  exact S15.t13acm_coreMomentsField p (s09_xferS11InputsA_holds p hQ hs) est
    (S15.t13acm_prelimitAnnulus_of_t131m p prelimitCoreMoments)

/-- **Theorem 1.2 from four fields of `Theorem12OpenInputs7`**: `pinnedCore`, `pairPredecessors`,
`prelimitCoreMoments`, `transferCount` (`convBernstein` by round 7, `annulusCoreMoments` by T13-ACM). -/
theorem s09_theorem_1_2_open7_four (p : Parameters) (hQ : 0 < Q p)
    (pinnedCore : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b))
    (pairPredecessors : ASM5PairPredecessorField p)
    (prelimitCoreMoments : T131MPrelimitCoreMoments p)
    (transferCount : Asm6TransferCountField p) : Theorem12Statement p :=
  s09_theorem_1_2_open7_noConv p hQ pinnedCore
    (s09_annulusCoreMoments_holds p hQ pinnedCore prelimitCoreMoments) pairPredecessors
    prelimitCoreMoments transferCount

/-- SV-01.21's frozen conclusion of `STMTREC.theorem12`, verbatim, from `0 < upperExponent p` and the
four fields `pinnedCore`, `pairPredecessors`, `prelimitCoreMoments`, `transferCount`. -/
theorem s09_frozen_theorem12_open7_four (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p)
    (pinnedCore : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b))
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
  exact sv01_21_frozen_theorem12 p hQ (s09_theorem_1_2_open7_four p hQ' pinnedCore
    pairPredecessors prelimitCoreMoments transferCount)

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.s09_annulusCoreMoments_holds
#print axioms PositiveQMetric.S01.s09_theorem_1_2_open7_four
#print axioms PositiveQMetric.S01.s09_frozen_theorem12_open7_four
