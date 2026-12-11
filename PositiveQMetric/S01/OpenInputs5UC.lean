import PositiveQMetric.S01.OpenInputs5AU
import PositiveQMetric.S11.EventMeasurable

/-!
# Theorem 1.2 from `Theorem12OpenInputs5UC` (PR-SV-11 round 8)

`Theorem12OpenInputs5U` with its field `unitProp112 : Nonempty (S11UnitProp112 p)` replaced by
`Nonempty (S11UnitProp112Core p)`: the measurability of S11's event sets is proved
(`S11.measurableSet_s11EventsAt`, `S11.s11_template_events_measurable`), so the cutoff-free
unit-scale input keeps only Proposition 11.2 at unit scale (`unit_small`) and Lemma 2.9's locality
(`permitted`) as named inputs. The other nine fields are those of `Theorem12OpenInputs5A`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces S11

/-- **`XferS11InputsA` from (9.8) and the cutoff-free unit-scale input without measurability.** -/
theorem s11_xferS11InputsA_of_unitCore (p : Parameters) (hQ : 0 < Q p)
    (hb : S10yConvBernsteinInputs p) (U : S11UnitProp112Core p) : XferS11InputsA p :=
  s11_xferS11InputsA_of_unit p hQ hb U.toUnit

namespace S01

/-- `Theorem12OpenInputs5U` with the measurability field of the unit-scale input discharged. -/
structure Theorem12OpenInputs5UC (p : Parameters) : Prop where
  convBernstein : S10yConvBernsteinInputs p
  /-- Field `prop112` of `Theorem12OpenInputs5A`, from one cutoff-free input without the
  measurability field (`s11Prop112A_of_unitCore`). Owner: **PR-SV-10** (Proposition 11.2,
  `unit_small`) with PR-SV-11 / E-24 (`permitted`). -/
  unitProp112 : Nonempty (S11UnitProp112Core p)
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

theorem Theorem12OpenInputs5UC.toU {p : Parameters} (h : Theorem12OpenInputs5UC p) :
    Theorem12OpenInputs5U p :=
  ⟨h.convBernstein, h.unitProp112.map S11UnitProp112Core.toUnit, h.srcReplicaMixedBound,
    h.pairMixedBound, h.pairMixedLocality, h.pairLabelLocality, h.cappedSpan, h.cappedOccupation,
    h.pairPredecessors, h.strongRigidity⟩

/-- Theorem 1.2 in ASM-0's form from `Theorem12OpenInputs5UC`. -/
theorem sv01_21_theorem_1_2_open5UC (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs5UC p) : Theorem12Statement p :=
  sv01_21_theorem_1_2_open5U p hQ h.toU

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise and
`Theorem12OpenInputs5UC`. -/
theorem sv01_21_frozen_theorem12_open5UC (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs5UC p) :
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
  sv01_21_frozen_theorem12_open5U p hQ h.toU

end S01

end PositiveQMetric

#print axioms PositiveQMetric.s11_xferS11InputsA_of_unitCore
#print axioms PositiveQMetric.S01.Theorem12OpenInputs5UC.toU
#print axioms PositiveQMetric.S01.sv01_21_theorem_1_2_open5UC
#print axioms PositiveQMetric.S01.sv01_21_frozen_theorem12_open5UC
