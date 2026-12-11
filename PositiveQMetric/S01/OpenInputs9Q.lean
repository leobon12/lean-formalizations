import PositiveQMetric.S01.OpenInputs9
import PositiveQMetric.S21.T131MQChain

/-!
# R4a-CubField: Theorem 1.2 from the open inputs with field 2 in its cubical-buffer form (ruling Q38)

`Theorem12OpenInputs9Q` is `Theorem12OpenInputs9` (`S01/OpenInputs9.lean`, recount 9) with field 2 replaced by
`prelimitCoreMoments : 0 < Q p → T131MPrelimitCoreMomentsQ p` (`S21/T131MQ.lean`, QAUDIT-9 §F1.4: cubical buffers
`cubThick` in place of the Euclidean `cthickening`) and the other two fields verbatim.
`sv01_21_frozen_theorem12_open9Q` is the conclusion of `sv01_21_frozen_theorem12_open9`, verbatim, from
`0 < STMTREC.upperExponent p` and `Theorem12OpenInputs9Q p`.

Field 2 is consumed twice in the proof of `sv01_21_frozen_theorem12_open9` (through `s09_frozen_theorem12_open8_noConv`
→ `s09_theorem_1_2_open8_noConv` → `s09_theorem_1_2_open7_four` → `s09_theorem_1_2_open7_noConv`):

* `t131m_t21r4Input_of_prelimit p xfer _` (the transfer count's chain-core moments, row I15), and
* `s09_annulusCoreMoments_holds p hQ pinnedCore _` (T13-ACM's annulus-core moments, row I11's span field).

The copies below (`Q` suffix) differ from their originals only in calling the cubical consumers of
`S21/T131MQChain.lean`: `t131m_t21r4Input_of_prelimitQ` and `S15.t13acm_coreMomentsFieldQ ∘
S15.t13acm_prelimitAnnulus_of_t131mQ`. Every other input of the original proofs is reused unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces S11

/-- **The field `annulusCoreMoments` from `pinnedCore` and field 2 with cubical buffers**
(`s09_annulusCoreMoments_holds` with T13-ACM's cubical copies). -/
theorem s09_annulusCoreMoments_holdsQ (p : Parameters) (hQ : 0 < Q p)
    (pinnedCore : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b))
    (prelimitCoreMoments : T131MPrelimitCoreMomentsQ p) : T15ConvCoreMomentsField p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  have hs : S11StdCappedInput p := s10f_stdCappedInput_of_pinnedCore p est pinnedCore
  exact S15.t13acm_coreMomentsFieldQ p (s09_xferS11InputsA_holds p hQ hs) est
    (S15.t13acm_prelimitAnnulus_of_t131mQ p prelimitCoreMoments)

/-- **Theorem 1.2 from five fields, field 2 cubical** (`s09_theorem_1_2_open7_noConv` with
`t131m_t21r4Input_of_prelimitQ`). -/
theorem s09_theorem_1_2_open7_noConvQ (p : Parameters) (hQ : 0 < Q p)
    (pinnedCore : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b))
    (annulusCoreMoments : T15ConvCoreMomentsField p)
    (pairPredecessors : ASM5PairPredecessorField p)
    (prelimitCoreMoments : T131MPrelimitCoreMomentsQ p)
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
    i15w_asm6_strongRigidity p xfer est (t131m_t21r4Input_of_prelimitQ p xfer prelimitCoreMoments)
      transferCount
  exact asm7_theorem_1_2_of_rows p hQ est xfer hcan hstr

/-- **Theorem 1.2 from four fields, field 2 cubical** (`s09_theorem_1_2_open7_four`). -/
theorem s09_theorem_1_2_open7_fourQ (p : Parameters) (hQ : 0 < Q p)
    (pinnedCore : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b))
    (pairPredecessors : ASM5PairPredecessorField p)
    (prelimitCoreMoments : T131MPrelimitCoreMomentsQ p)
    (transferCount : Asm6TransferCountField p) : Theorem12Statement p :=
  s09_theorem_1_2_open7_noConvQ p hQ pinnedCore
    (s09_annulusCoreMoments_holdsQ p hQ pinnedCore prelimitCoreMoments) pairPredecessors
    prelimitCoreMoments transferCount

/-- **Theorem 1.2 from three fields, field 2 cubical** (`s09_theorem_1_2_open8_noConv`). -/
theorem s09_theorem_1_2_open8_noConvQ (p : Parameters) (hQ : 0 < Q p)
    (pairPredecessors : ASM5PairPredecessorField p)
    (prelimitCoreMoments : T131MPrelimitCoreMomentsQ p)
    (transferCount : Asm6TransferCountField p) : Theorem12Statement p :=
  s09_theorem_1_2_open7_fourQ p hQ (s09_pinnedCore_holds p hQ) pairPredecessors prelimitCoreMoments
    transferCount

/-- **Recount 9 with field 2 in its cubical-buffer form** (ruling Q38, QAUDIT-9 §F1.4): the fields
of `Theorem12OpenInputs9` with `prelimitCoreMoments` restated by `T131MPrelimitCoreMomentsQ`. -/
structure Theorem12OpenInputs9Q (p : Parameters) : Prop where
  /-- (13.1)'s moments for the CUBICALLY buffered prelimit cores of the normalized LFPP metrics on
  the clipped unit annuli `K_{z,R}` (`8R ≥ 63`): Proposition 8.2 in clipped form, under `Q > 0`.
  Finishing plan field 2 (P1–P3; ruling Q38). Owner: **§8 (PR-SV-08) with §10**. -/
  prelimitCoreMoments : 0 < Q p → T131MPrelimitCoreMomentsQ p
  /-- I11: SV-18.23's predecessors for every canonical pair, at span caps `≥ A₀` and levels
  `≤ p₀`, under `Q > 0`. Finishing plan field 4 (R2, D1–D5). Owner: **PR-SV-18**. -/
  pairPredecessors : 0 < Q p → ASM5PairPredecessorField p
  /-- I15's R5, per positive-probability template: `S21TransferCountData` at some cap above any
  threshold and level below any bound, given SV-21.3's canonical slack density there, under
  `Q > 0`. Finishing plan field 3 (R1, T1–T5). Owner: **PR-SV-21 / T21-R5**. -/
  transferCount : 0 < Q p → Asm6TransferCountField p

/-- Probe (degenerate instance): outside the standing hypothesis the record is trivially
inhabited (as for `Theorem12OpenInputs9`). -/
theorem Theorem12OpenInputs9Q.of_not_pos {p : Parameters} (hQ : ¬ 0 < Q p) :
    Theorem12OpenInputs9Q p :=
  ⟨fun h => absurd h hQ, fun h => absurd h hQ, fun h => absurd h hQ⟩

/-- Probe: under `0 < Q p` the record is exactly the three fields. -/
theorem Theorem12OpenInputs9Q.iff_fields {p : Parameters} (hQ : 0 < Q p) :
    Theorem12OpenInputs9Q p ↔
      T131MPrelimitCoreMomentsQ p ∧ ASM5PairPredecessorField p ∧ Asm6TransferCountField p :=
  ⟨fun h => ⟨h.prelimitCoreMoments hQ, h.pairPredecessors hQ, h.transferCount hQ⟩,
    fun h => ⟨fun _ => h.1, fun _ => h.2.1, fun _ => h.2.2⟩⟩

/-- Theorem 1.2 in ASM-0's form from `Theorem12OpenInputs9Q`. -/
theorem sv01_21_theorem_1_2_open9Q (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs9Q p) : Theorem12Statement p :=
  s09_theorem_1_2_open8_noConvQ p hQ (h.pairPredecessors hQ) (h.prelimitCoreMoments hQ)
    (h.transferCount hQ)

/-- **R4a-CubField: the conclusion of the frozen `STMTREC.theorem12`, verbatim** (that of
`sv01_21_frozen_theorem12_open9`), from its premise `0 < upperExponent p` and
`Theorem12OpenInputs9Q` (field 2 with cubical buffers). -/
theorem sv01_21_frozen_theorem12_open9Q (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs9Q p) :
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
  have hQ' : 0 < Q p := (sv01_frozen_premise_iff p).mp hQ
  exact sv01_21_frozen_theorem12 p hQ (sv01_21_theorem_1_2_open9Q p hQ' h)

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.s09_annulusCoreMoments_holdsQ
#print axioms PositiveQMetric.S01.s09_theorem_1_2_open7_noConvQ
#print axioms PositiveQMetric.S01.s09_theorem_1_2_open7_fourQ
#print axioms PositiveQMetric.S01.s09_theorem_1_2_open8_noConvQ
#print axioms PositiveQMetric.S01.Theorem12OpenInputs9Q.of_not_pos
#print axioms PositiveQMetric.S01.Theorem12OpenInputs9Q.iff_fields
#print axioms PositiveQMetric.S01.sv01_21_theorem_1_2_open9Q
#print axioms PositiveQMetric.S01.sv01_21_frozen_theorem12_open9Q
