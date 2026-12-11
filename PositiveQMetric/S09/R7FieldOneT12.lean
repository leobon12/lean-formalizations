import PositiveQMetric.S09.R7FieldOne
import PositiveQMetric.S01.OpenInputs7

/-!
# Round 7: Theorem 1.2 without field `convBernstein`

Every use of `Theorem12OpenInputs7.convBernstein` in `S01/OpenInputs7.lean` is
`asm5_uniformEstimates p hQ h.convBernstein`, `asm6_xferS11InputsA p hQ h.convBernstein hs` or
`T12LS.t12ls_cappedOccupationField p hQ h.convBernstein hs`, and each factors through
`S10B2VanishingInputs p`, now proved (`s09_vanishingInputs_holds`, from the corrected field 1). The
same proofs with these replaced:

* `s09_xferS11InputsA_holds`: `XferS11InputsA p` from `S11StdCappedInput p` alone;
* `s09_theorem_1_2_open7_noConv`: **Theorem 1.2 from the other five fields of
  `Theorem12OpenInputs7`** (`pinnedCore`, `annulusCoreMoments`, `pairPredecessors`,
  `prelimitCoreMoments`, `transferCount`), and `s09_frozen_theorem12_open7_noConv`, the frozen
  conclusion of `STMTREC.theorem12` verbatim from the same five fields.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces S11

/-- **XFER-1's A-form bundle from `S11StdCappedInput p` alone** (`asm6_xferS11InputsA`'s term with
the vanishing inputs proved). -/
theorem s09_xferS11InputsA_holds (p : Parameters) (hQ : 0 < Q p) (hs : S11StdCappedInput p) :
    XferS11InputsA p :=
  s10x_xferS11Inputs_of_vanishingA p hQ (s09_vanishingInputs_holds p)
    (fun _ hε => hs.stdT.elim fun _ hγ => s11Prop112A_of_stdT hγ hε) (asm5_xferI8 p)

/-- **Theorem 1.2 from `Theorem12OpenInputs7` without field `convBernstein`** (the proofs of
`Theorem12OpenInputs7.xfer`, `.canonicalRigidity`, `.strongRigidity` and
`sv01_21_theorem_1_2_open7`, with `UniformEstimates` and the bundle from round 7). -/
theorem s09_theorem_1_2_open7_noConv (p : Parameters) (hQ : 0 < Q p)
    (pinnedCore : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b))
    (annulusCoreMoments : T15ConvCoreMomentsField p)
    (pairPredecessors : ASM5PairPredecessorField p)
    (prelimitCoreMoments : T131MPrelimitCoreMoments p)
    (transferCount : Asm6TransferCountField p) : Theorem12Statement p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  have hs : S11StdCappedInput p := s10f_stdCappedInput_of_pinnedCore p est pinnedCore
  have xfer : XferS11InputsA p := s09_xferS11InputsA_holds p hQ hs
  have hcan : CanonicalRigidityStatement p :=
    asm7_i11_holdsA p xfer est
      (S14.asm5_pairMixedBound_of_srcAG p xfer (S14.s10l_pairSrcInputsG_bothA6 xfer est))
      (Bridges.asm5_pairMixedLocality_of_xferA p xfer)
      (e24_asm5PairLabelLocality_bb p (I13CanonicalBoundedBallsInput_holdsA xfer))
      (t15conv_cappedSpanFieldC p xfer annulusCoreMoments)
      (t15conv_cappedOccupationField p xfer (T12LS.t12ls_localShell p xfer hs))
      pairPredecessors
  have hstr : StrongRigidityStatement p :=
    i15w_asm6_strongRigidity p xfer est (t131m_t21r4Input_of_prelimit p xfer prelimitCoreMoments)
      transferCount
  exact asm7_theorem_1_2_of_rows p hQ est xfer hcan hstr

/-- SV-01.21's frozen conclusion of `STMTREC.theorem12`, verbatim, from `0 < upperExponent p` and the
five fields of `Theorem12OpenInputs7` other than `convBernstein`. -/
theorem s09_frozen_theorem12_open7_noConv (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p)
    (pinnedCore : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b))
    (annulusCoreMoments : T15ConvCoreMomentsField p)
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
  exact sv01_21_frozen_theorem12 p hQ (s09_theorem_1_2_open7_noConv p hQ' pinnedCore
    annulusCoreMoments pairPredecessors prelimitCoreMoments transferCount)

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.s09_xferS11InputsA_holds
#print axioms PositiveQMetric.S01.s09_theorem_1_2_open7_noConv
#print axioms PositiveQMetric.S01.s09_frozen_theorem12_open7_noConv
