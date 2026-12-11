import PositiveQMetric.S01.OpenInputs5O
import PositiveQMetric.S11.OscTight

/-!
# Theorem 1.2 from `Theorem12OpenInputs5M` (PR-SV-11 round 8)

`Theorem12OpenInputs5O` with `S11UnitProp112PaperOsc` replaced by `S11UnitProp112PaperMin`.
Field `prop112` now needs only Proposition 11.2 at unit scale in SV-10.16's cutoff form
(`paper_small`, owner PR-SV-10) and template data (a menu meeting the working set).
* The compact cutoff range is proved via the flat metric (`unit_flat_events`).
* Oscillation tightness is proved (`src_osc_tight`).
* Unbounded constants come from enlarging the label set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces S11

namespace S01

/-- `Theorem12OpenInputs5A` with field `prop112` from the paper's form of Proposition 11.2 at unit
scale and template data. -/
structure Theorem12OpenInputs5M (p : Parameters) : Prop where
  convBernstein : S10yConvBernsteinInputs p
  /-- Field `prop112` of `Theorem12OpenInputs5A`, from **Proposition 11.2 at unit scale in the
  paper's cutoff form** (`paper_small`, owner PR-SV-10) and template data
  (`s11Prop112A_of_unitPaperMin`). -/
  unitProp112 : Nonempty (S11UnitProp112PaperMin p)
  srcReplicaMixedBound : ∀ [NeZero p.d] (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales)
    (I2 : S11.S11Prop112A p ε) (I8 : S11.S11Prop82 p ε) (C : S11.SrcCouplingA p ε I2 I8),
    S14.FullMixedEventBoundOn S14.RatDyadic
      (S15.replicaLaw (C.P.map C.noiseLim) (Interfaces.i09CloseKernelA C))
      (fun x => S14.LSCMetric.toFin (Interfaces.i09CloseCodeA C x.2.1))
      (fun x => S14.LSCMetric.toFin (Interfaces.i09CloseCodeA C x.2.2)) (fun _ => 1)
  pairMixedBound : ASM5PairMixedBoundInput p
  pairMixedLocality : ASM5PairMixedLocalityInput p
  pairLabelLocality : ASM5PairLabelLocalityInput p
  cappedSpan : ASM5CappedSpanField p
  cappedOccupation : ASM5CappedOccupationField p
  pairPredecessors : ASM5PairPredecessorField p
  strongRigidity : StrongRigidityStatement p

theorem Theorem12OpenInputs5M.toO {p : Parameters} (h : Theorem12OpenInputs5M p) :
    Theorem12OpenInputs5O p :=
  ⟨h.convBernstein, h.unitProp112.map S11UnitProp112PaperMin.toPaperOsc, h.srcReplicaMixedBound,
    h.pairMixedBound, h.pairMixedLocality, h.pairLabelLocality, h.cappedSpan, h.cappedOccupation,
    h.pairPredecessors, h.strongRigidity⟩

/-- Theorem 1.2 in ASM-0's form from `Theorem12OpenInputs5M`. -/
theorem sv01_21_theorem_1_2_open5M (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs5M p) : Theorem12Statement p :=
  sv01_21_theorem_1_2_open5O p hQ h.toO

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise and
`Theorem12OpenInputs5M`. -/
theorem sv01_21_frozen_theorem12_open5M (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs5M p) :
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
              ∀ᵐ ω ∂P, Assembly.internal (D (h ω)) U x y < ∞ :=
  sv01_21_frozen_theorem12_open5O p hQ h.toO

end S01

end PositiveQMetric

#print axioms PositiveQMetric.S01.Theorem12OpenInputs5M.toO
#print axioms PositiveQMetric.S01.sv01_21_theorem_1_2_open5M
#print axioms PositiveQMetric.S01.sv01_21_frozen_theorem12_open5M
