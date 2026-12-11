import PositiveQMetric.S01.OpenInputs5A
import PositiveQMetric.S11.E24SourceUnitAll
import PositiveQMetric.S11.XferProp82

/-!
# Theorem 1.2 with field `prop112` from one cutoff-free unit-scale input (ruling Q27)

Packet PR-SV-11 round 8.

* `Interfaces.XferS11Inputs.toA`: the old bundle gives the new one (`S11Prop112.toA`).
* `s10x_xferS11InputsA_final`, `s11_xferS11InputsA_I8_free`: `s10x_xferS11Inputs_final` and
  round 7's `s11_xferS11Inputs_I8_free` for `XferS11InputsA` (`I8` by the empty core family,
  ruling Q27(b)).
* `s11_xferS11InputsA_of_unit`: `XferS11InputsA p` from `0 < Q p`, (9.8) and the cutoff-free
  input `S11UnitProp112 p` (`S11/E24SourceUnitAll.lean`).
* `Theorem12OpenInputs5U`: `Theorem12OpenInputs5A` with field `prop112` replaced by
  `Nonempty (S11UnitProp112 p)`; `sv01_21_theorem_1_2_open5U` and
  `sv01_21_frozen_theorem12_open5U` give Theorem 1.2 from it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces S11

/-- The old bundle gives the allowed-cutoff bundle. -/
theorem Interfaces.XferS11Inputs.toA {p : Parameters} (H : XferS11Inputs p) :
    XferS11InputsA p :=
  ⟨H.hQ, H.I1, H.I2c, H.I3, fun ε hε => (H.I2 ε hε).map S11Prop112.toA, H.I8⟩

/-- **`s10x_xferS11Inputs_final` for `XferS11InputsA`.** -/
theorem s10x_xferS11InputsA_final (p : Parameters) (hQ : 0 < Q p)
    (hloc : S10xLocalizedInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)) :
    XferS11InputsA p := by
  obtain ⟨h1, h2, h3⟩ := s10x_theorem_11_1_S11_final p hQ hloc
  exact ⟨hQ, h1, h2, h3, hI2, hI8⟩

/-- **`XferS11InputsA` with `I8` discharged** (the empty core family). -/
theorem s11_xferS11InputsA_I8_free (p : Parameters) (hQ : 0 < Q p)
    (hloc : S10xLocalizedInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε)) :
    XferS11InputsA p :=
  s10x_xferS11InputsA_final p hQ hloc hI2 (s11Prop82_nonempty p)

/-- **`XferS11InputsA` from (9.8) and the cutoff-free unit-scale Proposition 11.2.** -/
theorem s11_xferS11InputsA_of_unit (p : Parameters) (hQ : 0 < Q p)
    (hb : S10yConvBernsteinInputs p) (U : S11UnitProp112 p) : XferS11InputsA p :=
  S01.asm5_xferS11InputsA p hQ hb (s11Prop112A_of_unit U)

namespace S01

/-- `Theorem12OpenInputs5A` with field `prop112` replaced by the cutoff-free unit-scale input
`S11UnitProp112 p` (Proposition 11.2 at unit scale for the fine field, uniformly over cutoffs
`≤ s₀`, with measurability of S11's events and Lemma 2.9's locality at allowed cutoffs). -/
structure Theorem12OpenInputs5U (p : Parameters) : Prop where
  convBernstein : S10yConvBernsteinInputs p
  /-- Field `prop112` of `Theorem12OpenInputs5A`, from one cutoff-free input
  (`s11Prop112A_of_unit`). Owner: **PR-SV-10** (Proposition 11.2) with PR-SV-11 / E-24. -/
  unitProp112 : Nonempty (S11UnitProp112 p)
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

theorem Theorem12OpenInputs5U.toA {p : Parameters} (h : Theorem12OpenInputs5U p) :
    Theorem12OpenInputs5A p :=
  ⟨h.convBernstein, s11Prop112A_of_unit h.unitProp112.some, h.srcReplicaMixedBound,
    h.pairMixedBound, h.pairMixedLocality, h.pairLabelLocality, h.cappedSpan, h.cappedOccupation,
    h.pairPredecessors, h.strongRigidity⟩

/-- Theorem 1.2 in ASM-0's form from `Theorem12OpenInputs5U`. -/
theorem sv01_21_theorem_1_2_open5U (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs5U p) : Theorem12Statement p :=
  sv01_21_theorem_1_2_open5A p hQ h.toA

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise and
`Theorem12OpenInputs5U`. -/
theorem sv01_21_frozen_theorem12_open5U (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs5U p) :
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
  sv01_21_frozen_theorem12_open5A p hQ h.toA

end S01

end PositiveQMetric

#print axioms PositiveQMetric.Interfaces.XferS11Inputs.toA
#print axioms PositiveQMetric.s10x_xferS11InputsA_final
#print axioms PositiveQMetric.s11_xferS11InputsA_I8_free
#print axioms PositiveQMetric.s11_xferS11InputsA_of_unit
#print axioms PositiveQMetric.S01.Theorem12OpenInputs5U.toA
#print axioms PositiveQMetric.S01.sv01_21_theorem_1_2_open5A
#print axioms PositiveQMetric.S01.sv01_21_frozen_theorem12_open5A
#print axioms PositiveQMetric.S01.sv01_21_theorem_1_2_open5U
#print axioms PositiveQMetric.S01.sv01_21_frozen_theorem12_open5U
