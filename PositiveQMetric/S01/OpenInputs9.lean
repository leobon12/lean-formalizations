import PositiveQMetric.S09.R7FieldOneT12Three

/-!
# ASM-9: Theorem 1.2's open list after round 7 (recount 9, the plan of record)

Finishing plan (`planning/FINISHING-PLAN.md`, ruling Q35), task **L2 ASM-9**. Starting point:
`Theorem12OpenInputs8` (`S01/OpenInputs8.lean`, f6601ffa9), four fields.

* `convBernstein` (`S10yConvBernsteinInputs p`): **dropped**. PR-SV-09's round 7 (236f4ffb1) proves
  `UniformEstimates p` from `0 < Q p` alone (`s09_uniformEstimates_holds`), and
  `s09_frozen_theorem12_open8_noConv` (`S09/R7FieldOneT12Three.lean`) gives the frozen conclusion from
  the other three fields. The literal field is over-quantified (`s09_literal_iff_gap`), so recount 9
  does **not** imply recount 8; only the converse `Theorem12OpenInputs9.of8` holds.

The other three fields are kept, each now **under the standing hypothesis `0 < Q p`** (finishing
plan §B.2, PR-SV-08 round 5 item 1: the paper proves each of them only for `Q > 0`, and every
consumer has `0 < Q p` on hand):

* `prelimitCoreMoments : 0 < Q p → T131MPrelimitCoreMoments p` (`S21/T131M.lean`);
* `pairPredecessors : 0 < Q p → ASM5PairPredecessorField p` (`S01/OpenInputs5.lean`);
* `transferCount : 0 < Q p → Asm6TransferCountField p` (`S01/Asm6I15.lean`).

`sv01_21_frozen_theorem12_open9` is the frozen conclusion of `STMTREC.theorem12`, verbatim, from
`0 < STMTREC.upperExponent p` and `Theorem12OpenInputs9 p`.

Instantiation probes (finishing plan §C.2) of the one new statement, `Theorem12OpenInputs9 p`:
* degenerate instance — for `Q p ≤ 0` the record is inhabited by trivial data
  (`Theorem12OpenInputs9.of_not_pos`); harmless, since the frozen premise `0 < upperExponent p` is
  equivalent to `0 < Q p` (`sv01_frozen_premise_iff`), so the record is only ever opened where the
  premise holds;
* under `0 < Q p` the record asks exactly the three fields, no more and no less
  (`Theorem12OpenInputs9.iff_fields`, `Theorem12OpenInputs9.iff`), so adding the hypothesis neither
  weakens nor strengthens what the seal must prove;
* singular/thick point and vacuity by trivial data: no new binder is introduced; the fields' own
  binders are those of recount 8 (statuses in finishing plan §A.2 and audit A1).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces S11

/-- The frozen premise `0 < upperExponent p` is exactly the standing hypothesis `0 < Q p`. -/
theorem sv01_frozen_premise_iff (p : Parameters) :
    0 < STMTREC.upperExponent p ↔ 0 < Q p := by
  rw [frozen_upperExponent_eq]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- **Recount 9: the named inputs still open for Theorem 1.2** (from `Theorem12OpenInputs8`:
`convBernstein` discharged by PR-SV-09 round 7; each remaining field carries the standing
hypothesis `0 < Q p`). -/
structure Theorem12OpenInputs9 (p : Parameters) : Prop where
  /-- (13.1)'s moments for the buffered prelimit cores of the normalized LFPP metrics on the
  clipped unit annuli `K_{z,R}` (`8R ≥ 63`): Proposition 8.2 in clipped form, under `Q > 0`.
  Finishing plan field 2 (P1–P3). Owner: **§8 (PR-SV-08) with §10**. -/
  prelimitCoreMoments : 0 < Q p → T131MPrelimitCoreMoments p
  /-- I11: SV-18.23's predecessors for every canonical pair, at span caps `≥ A₀` and levels
  `≤ p₀`, under `Q > 0`. Finishing plan field 4 (R2, D1–D5). Owner: **PR-SV-18**. -/
  pairPredecessors : 0 < Q p → ASM5PairPredecessorField p
  /-- I15's R5, per positive-probability template: `S21TransferCountData` at some cap above any
  threshold and level below any bound, given SV-21.3's canonical slack density there, under
  `Q > 0`. Finishing plan field 3 (R1, T1–T5). Owner: **PR-SV-21 / T21-R5**. -/
  transferCount : 0 < Q p → Asm6TransferCountField p

/-- The record from the three fields at every `p` with `0 < Q p`. -/
theorem Theorem12OpenInputs9.of_fields {p : Parameters}
    (hpre : 0 < Q p → T131MPrelimitCoreMoments p)
    (hpair : 0 < Q p → ASM5PairPredecessorField p)
    (htr : 0 < Q p → Asm6TransferCountField p) : Theorem12OpenInputs9 p :=
  ⟨hpre, hpair, htr⟩

/-- **Recount 8 gives recount 9** (drop `convBernstein`, weaken each field by the premise), so
recount 9 asks no more than recount 8. -/
theorem Theorem12OpenInputs9.of8 {p : Parameters} (h : Theorem12OpenInputs8 p) :
    Theorem12OpenInputs9 p :=
  ⟨fun _ => h.prelimitCoreMoments, fun _ => h.pairPredecessors, fun _ => h.transferCount⟩

/-- Probe (degenerate instance): outside the standing hypothesis the record is trivially
inhabited. -/
theorem Theorem12OpenInputs9.of_not_pos {p : Parameters} (hQ : ¬ 0 < Q p) :
    Theorem12OpenInputs9 p :=
  ⟨fun h => absurd h hQ, fun h => absurd h hQ, fun h => absurd h hQ⟩

/-- Probe: under `0 < Q p` the record is exactly the three fields. -/
theorem Theorem12OpenInputs9.iff_fields {p : Parameters} (hQ : 0 < Q p) :
    Theorem12OpenInputs9 p ↔
      T131MPrelimitCoreMoments p ∧ ASM5PairPredecessorField p ∧ Asm6TransferCountField p :=
  ⟨fun h => ⟨h.prelimitCoreMoments hQ, h.pairPredecessors hQ, h.transferCount hQ⟩,
    fun h => ⟨fun _ => h.1, fun _ => h.2.1, fun _ => h.2.2⟩⟩

/-- Probe: the record is the conditional conjunction of the three fields, at every `p`. -/
theorem Theorem12OpenInputs9.iff {p : Parameters} :
    Theorem12OpenInputs9 p ↔ (0 < Q p →
      T131MPrelimitCoreMoments p ∧ ASM5PairPredecessorField p ∧ Asm6TransferCountField p) :=
  ⟨fun h hQ => (Theorem12OpenInputs9.iff_fields hQ).mp h,
    fun h => ⟨fun hQ => (h hQ).1, fun hQ => (h hQ).2.1, fun hQ => (h hQ).2.2⟩⟩

/-- Theorem 1.2 in ASM-0's form from `Theorem12OpenInputs9`. -/
theorem sv01_21_theorem_1_2_open9 (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs9 p) : Theorem12Statement p :=
  s09_theorem_1_2_open8_noConv p hQ (h.pairPredecessors hQ) (h.prelimitCoreMoments hQ)
    (h.transferCount hQ)

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise
`0 < upperExponent p` and `Theorem12OpenInputs9` (`s09_frozen_theorem12_open8_noConv` at
`hQ' : 0 < Q p`). -/
theorem sv01_21_frozen_theorem12_open9 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs9 p) :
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
  exact s09_frozen_theorem12_open8_noConv p hQ (h.pairPredecessors hQ')
    (h.prelimitCoreMoments hQ') (h.transferCount hQ')

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.sv01_frozen_premise_iff
#print axioms PositiveQMetric.S01.Theorem12OpenInputs9.of_fields
#print axioms PositiveQMetric.S01.Theorem12OpenInputs9.of8
#print axioms PositiveQMetric.S01.Theorem12OpenInputs9.of_not_pos
#print axioms PositiveQMetric.S01.Theorem12OpenInputs9.iff_fields
#print axioms PositiveQMetric.S01.Theorem12OpenInputs9.iff
#print axioms PositiveQMetric.S01.sv01_21_theorem_1_2_open9
#print axioms PositiveQMetric.S01.sv01_21_frozen_theorem12_open9
