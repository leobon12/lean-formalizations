import PositiveQMetric.S01.OpenInputs5B
import PositiveQMetric.S01.Asm6S10LimitSrcPinFreeG
import PositiveQMetric.S01.Asm6S10LimitFineMoment
import PositiveQMetric.S01.Asm6I15
import PositiveQMetric.Bridges.IndepPairMixedLocalityA
import PositiveQMetric.Prelim.E24PairLabelLocality

/-!
# ASM-6: Theorem 1.2 from today's providers on the corrected transfer bundle (recount 6)

`Theorem12OpenInputs5B` (f9764ccd2) has ten fields. Five are now supplied by committed theorems on
the A-form transfer bundle `XferS11InputsA p` (built from fields `convBernstein` and `stdCapped`
exactly as in `sv01_21_theorem_1_2_open5B`) and `UniformEstimates p` (from `convBernstein`, I06):

* `srcReplicaMixedBound` (field 3): `S14.s10l_asm5_srcReplicaMixedBoundG_fullA6` — PR-SV-10's
  `s10l_asm5_srcReplicaMixedBoundG_full` (9a7086558) for `XferS11InputsA` and the A-form source
  couplings `SrcCouplingA`;
* `pairMixedBound` (field 4): `S14.asm5_pairMixedBound_of_srcAG` with
  `S14.s10l_pairSrcInputsG_bothA6` — PR-SV-10's `s10l_pairSrcInputsG_both` (3584e8ab0) on the A-form;
* `pairMixedLocality` (field 5): INDEP-1's `Bridges.asm5_pairMixedLocality_of_xferA` (f9764ccd2);
* `pairLabelLocality` (field 6): E-24's `e24_asm5PairLabelLocality_bb` (b8fa5ada6) with bounded
  balls `Interfaces.I13CanonicalBoundedBallsInput_holdsA`;
* `strongRigidity` (field 10, I15): `Interfaces.asm6_strongRigidity` (`S01/Asm6I15.lean`): R1 from
  `s10l_i15_powerFineEdgeA6` + `i15_hloc_strong`, R2 from `t21r2_localSublevel`, R3 from
  `e24_i15_R3_xferA`, R4 from `t21r4_chainCoreMoments_canonical`, R6 from
  `s21_constants_order_annular`, R7 for `d ≤ 3` from `s21_unitWindowDecoupling_d3`; it leaves T21-R4's
  `T21R4Input p` and the per-template inputs R5 and R7 (`d ≥ 4`).

The `…A6` declarations are generated A-copies (`S01/Asm6*.lean`, generator
`planning/drafts/ASM-6/acopy6.py`, PR-SV-11's `acopy.py` reusing the committed `A112/` copies): the
original proofs, with `XferS11Inputs`/`S11Prop112`/`SrcCoupling` replaced by their A-forms.

`Theorem12OpenInputs6` has the eight remaining named inputs, each with its owner.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces S11

/-- **The A-form transfer bundle from fields 1–2 of `Theorem12OpenInputs5B`** (`0 < Q p`,
(9.8) and PR-SV-10's capped-menu input), as in `sv01_21_theorem_1_2_open5B`. -/
theorem asm6_xferS11InputsA (p : Parameters) (hQ : 0 < Q p) (hb : S10yConvBernsteinInputs p)
    (hs : S11StdCappedInput p) : XferS11InputsA p :=
  asm5_xferS11InputsA p hQ hb fun _ hε => hs.stdT.elim fun _ hγ => s11Prop112A_of_stdT hγ hε

/-- **Recount 6: the named inputs still open for Theorem 1.2** (from `Theorem12OpenInputs5B`,
with fields `srcReplicaMixedBound`, `pairMixedBound`, `pairMixedLocality`, `pairLabelLocality`
discharged and `strongRigidity` reduced to `coreMoments`, `transferCount`, `unitWindow`). -/
structure Theorem12OpenInputs6 (p : Parameters) : Prop where
  /-- I05, I06 and `XferS11InputsA`'s Theorem 11.1(1)–(3): Proposition 9.3 / (9.8) for the
  convolution objective on deterministic menu families. Owner: **PR-SV-09** (§9 round 6:
  `s09_conv_networkBernsteinInput_split`, one block-data hypothesis left). -/
  convBernstein : S10yConvBernsteinInputs p
  /-- `XferS11InputsA.I2` (Proposition 11.2 in S11's allowed-cutoff form, every cutoff
  sequence): PR-SV-10's SV-10.14 capped-menu input for the source model's fine field on the
  standard annulus, plus menu-point tightness (`S11StdCappedInput.stdT`, `s11Prop112A_of_stdT`).
  Owner: **PR-SV-10** (`s11StdCappedInput_of_s10br` / `…_of_residual` give it from
  `s10br_cappedMenu`'s hypotheses), translation PR-SV-11. -/
  stdCapped : S11StdCappedInput p
  /-- I11: Lemma 13.14's span envelope, length-capped. Owner: **PR-SV-15**
  (`constrained_lemma_13_14_chain`, uncommitted). -/
  cappedSpan : ASM5CappedSpanField p
  /-- I11: Lemma 13.13's occupation for capped parents, every radius and cap. Owner:
  **PR-SV-15** (`i11_cappedParentOccupation`, uncommitted, from Lemma 12.9's shell density). -/
  cappedOccupation : ASM5CappedOccupationField p
  /-- I11: SV-18.23's predecessors for every canonical pair. Owner: **PR-SV-18**
  (`S18SceneDataSwA` / `AssemblyPairPredecessorField*`, uncommitted). -/
  pairPredecessors : ASM5PairPredecessorField p
  /-- I15's R4 input: (13.1)'s core moments for the canonical limit metric at unit scale over
  every clipped template (`T21UnitClippedCoreMoments`), every canonical strong rule; T21-R4
  proves `S21ChainCoreMoments` from it and the converse. Owner: **§10/§12 (PR-SV-10, PR-SV-11)
  with PR-SV-08's orthant forms** (T21-R4's report; also the moment part of PR-SV-15's
  `AnnulusCoreMomentsInput`). -/
  coreMoments : T21R4Input p
  /-- I15's R5 input, per positive-probability template: `S21TransferCountData` at some cap above
  any threshold and level below any bound, given SV-21.3's canonical slack density there.
  Owner: **T21-R5 / PR-SV-21** (`t21r5_transferCountData`, uncommitted). -/
  transferCount : Asm6TransferCountField p
  /-- I15's R7 input, per positive-probability template, `d ≥ 4` only:
  `S21UnitWindowDecoupling` (proved for `d ≤ 3`). Owner: **PR-SV-21** (ruling Q28's R7 task). -/
  unitWindow : Asm6UnitWindowField p

/-- `Theorem12OpenInputs6` gives `Theorem12OpenInputs5B`. -/
theorem Theorem12OpenInputs6.to5B {p : Parameters} (hQ : 0 < Q p) (h : Theorem12OpenInputs6 p) :
    Theorem12OpenInputs5B p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have est : UniformEstimates p := asm5_uniformEstimates p hQ h.convBernstein
  have xfer : XferS11InputsA p := asm6_xferS11InputsA p hQ h.convBernstein h.stdCapped
  exact ⟨h.convBernstein, h.stdCapped,
    fun ε hε I2 I8 C => S14.s10l_asm5_srcReplicaMixedBoundG_fullA6 p xfer est ε hε I2 I8 C,
    S14.asm5_pairMixedBound_of_srcAG p xfer (S14.s10l_pairSrcInputsG_bothA6 xfer est),
    Bridges.asm5_pairMixedLocality_of_xferA p xfer,
    e24_asm5PairLabelLocality_bb p (I13CanonicalBoundedBallsInput_holdsA xfer),
    h.cappedSpan, h.cappedOccupation, h.pairPredecessors,
    asm6_strongRigidity p xfer est h.coreMoments h.transferCount h.unitWindow⟩

/-- Theorem 1.2 in ASM-0's form from `Theorem12OpenInputs6`. -/
theorem sv01_21_theorem_1_2_open6 (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs6 p) : Theorem12Statement p :=
  sv01_21_theorem_1_2_open5B p hQ (h.to5B hQ)

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise
`0 < upperExponent p` and `Theorem12OpenInputs6`. -/
theorem sv01_21_frozen_theorem12_open6 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs6 p) :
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
  exact sv01_21_frozen_theorem12_open5B p hQ (h.to5B hQ')

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.asm6_xferS11InputsA
#print axioms PositiveQMetric.S01.Theorem12OpenInputs6.to5B
#print axioms PositiveQMetric.S01.sv01_21_theorem_1_2_open6
#print axioms PositiveQMetric.S01.sv01_21_frozen_theorem12_open6
#print axioms PositiveQMetric.S14.s10l_asm5_srcReplicaMixedBoundG_fullA6
#print axioms PositiveQMetric.S14.s10l_pairSrcInputsG_bothA6
#print axioms PositiveQMetric.S14.s10l_i15_powerFineEdgeA6
#print axioms PositiveQMetric.Interfaces.asm6_strongRigidity
