import PositiveQMetric.S01.OpenInputs7
import PositiveQMetric.S08.VertexUnits
import PositiveQMetric.S15.T13ACM

/-!
# ASM-8: Theorem 1.2's open list after field 2 closed (recount 8)

Starting point: `Theorem12OpenInputs7` (`S01/OpenInputs7.lean`, b351593e2), six fields. Two of
them are now supplied by committed theorems from the other fields:

* `pinnedCore` (`∀ b, S10IntPinnedCore p (s10fA p.d b)`): **dropped** —
  `S11.t08vu_pinnedCore` (T08-VX, 7c67dc9b7) proves it from `0 < Q p` and `UniformEstimates p`,
  and `UniformEstimates p` is `asm5_uniformEstimates p hQ convBernstein` (I06 from the bundle).
* `annulusCoreMoments` (`T15ConvCoreMomentsField p`): **dropped** — T13-ACM (e28e6202f) proves
  it from the A-form bundle, `UniformEstimates p` and the prelimit annulus moments, which are an
  instance of `prelimitCoreMoments` (`S15.t13acm_prelimitAnnulus_of_t131m`). The packet's
  `t13acm_coreMomentsField_of_open7` takes a whole `Theorem12OpenInputs7`, which already contains
  `annulusCoreMoments`; its body is `S15.t13acm_coreMomentsField_of_fields`, used here instead.

The other four fields are kept: no committed theorem supplies them from inhabited inputs.
* `convBernstein`: PR-SV-09's round-7 files `S09/R7*.lean` are not committed.
* `pairPredecessors`: every committed producer (`s18_asm5PairPredecessorField_of_menus`,
  `_of_cor139`, `_of_meshMenus`, `_of_pathMenus`, `_of_balls`, `_of_mixed`, …) needs SV-18's
  per-pair data. T18-PDc (`t18pdc_dataR_suppression`, 55211468d) shows the data's label core is
  circular where singular points are dense. Ruling Q33's repair (PR-SV-18-c8) is not committed.
* `prelimitCoreMoments`: no committed producer of `T131MPrelimitCoreMoments`.
* `transferCount`: the committed routes go through `T21R5InputR`, which is uninhabited
  (`t21r5w_not_inputR`, cd0b62d75); ruling Q33's repair (T21-R5R2) is not committed.

`Theorem12OpenInputs8` has the four remaining named inputs; `sv01_21_frozen_theorem12_open8` is
the frozen `STMTREC.theorem12` conclusion, verbatim, from `0 < STMTREC.upperExponent p` and them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces S11

/-- **Recount 8: the named inputs still open for Theorem 1.2** (from `Theorem12OpenInputs7`:
`pinnedCore` discharged by T08-VX, `annulusCoreMoments` by T13-ACM). -/
structure Theorem12OpenInputs8 (p : Parameters) : Prop where
  /-- I05, I06 and `XferS11InputsA`'s Theorem 11.1(1)–(3): Proposition 9.3 / (9.8) for the
  convolution objective on deterministic menu families. Owner: **PR-SV-09** (§9; round-7 files
  `S09/R7*.lean` uncommitted). Unchanged from `Theorem12OpenInputs7`. -/
  convBernstein : S10yConvBernsteinInputs p
  /-- I11: SV-18.23's predecessors for every canonical pair, at span caps `≥ A₀` and levels
  `≤ p₀`. Kept as typed: every committed producer needs SV-18's per-pair data, whose label core
  is circular where singular points are dense (`t18pdc_dataR_suppression`, ruling Q33).
  Owner: **PR-SV-18** (PR-SV-18-c8: insertion at path contact times, data indexed by `b₂`).
  Unchanged from `Theorem12OpenInputs7`. -/
  pairPredecessors : ASM5PairPredecessorField p
  /-- (13.1)'s moments for the buffered prelimit cores of the normalized LFPP metrics on the
  clipped unit annuli `K_{z,R}` (`8R ≥ 63`): Proposition 8.2 in clipped form. It now also feeds
  the annulus core moments (`S15.t13acm_prelimitAnnulus_of_t131m`, one clip). Owner: **§8
  (PR-SV-08) with §10**. Unchanged from `Theorem12OpenInputs7`. -/
  prelimitCoreMoments : T131MPrelimitCoreMoments p
  /-- I15's R5, per positive-probability template: `S21TransferCountData` at some cap above any
  threshold and level below any bound, given SV-21.3's canonical slack density there. The
  committed reductions go through `T21R5InputR`, which is uninhabited (`t21r5w_not_inputR`).
  Owner: **PR-SV-21 / T21-R5** (T21-R5R2, ruling Q33). Unchanged from `Theorem12OpenInputs7`. -/
  transferCount : Asm6TransferCountField p

/-- `UniformEstimates p` (Theorem 11.1(1), I06) from field `convBernstein`. -/
theorem Theorem12OpenInputs8.estimates {p : Parameters} (hQ : 0 < Q p)
    (h : Theorem12OpenInputs8 p) : UniformEstimates p :=
  asm5_uniformEstimates p hQ h.convBernstein

/-- **Field `pinnedCore` of recount 7, discharged** by T08-VX's `t08vu_pinnedCore`. -/
theorem Theorem12OpenInputs8.pinnedCore {p : Parameters} (hQ : 0 < Q p)
    (h : Theorem12OpenInputs8 p) : ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b) :=
  t08vu_pinnedCore hQ (h.estimates hQ)

/-- **Field `annulusCoreMoments` of recount 7, discharged** by T13-ACM from fields
`convBernstein`, `pinnedCore` (through `S11StdCappedInput`) and `prelimitCoreMoments`. -/
theorem Theorem12OpenInputs8.annulusCoreMoments {p : Parameters} (hQ : 0 < Q p)
    (h : Theorem12OpenInputs8 p) : T15ConvCoreMomentsField p :=
  S15.t13acm_coreMomentsField_of_fields p hQ h.convBernstein
    (s10f_stdCappedInput_of_pinnedCore p (h.estimates hQ) (h.pinnedCore hQ))
    (S15.t13acm_prelimitAnnulus_of_t131m p h.prelimitCoreMoments)

/-- **Recount 8 gives recount 7.** -/
theorem Theorem12OpenInputs8.to7 {p : Parameters} (hQ : 0 < Q p) (h : Theorem12OpenInputs8 p) :
    Theorem12OpenInputs7 p :=
  ⟨h.convBernstein, h.pinnedCore hQ, h.annulusCoreMoments hQ, h.pairPredecessors,
    h.prelimitCoreMoments, h.transferCount⟩

/-- **Recount 7 gives recount 8** (the four fields are a subset of recount 7's six), so recount 8
asks no more than recount 7. -/
theorem Theorem12OpenInputs8.of7 {p : Parameters} (h : Theorem12OpenInputs7 p) :
    Theorem12OpenInputs8 p :=
  ⟨h.convBernstein, h.pairPredecessors, h.prelimitCoreMoments, h.transferCount⟩

/-- Theorem 1.2 in ASM-0's form from `Theorem12OpenInputs8`. -/
theorem sv01_21_theorem_1_2_open8 (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs8 p) : Theorem12Statement p :=
  sv01_21_theorem_1_2_open7 p hQ (h.to7 hQ)

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise
`0 < upperExponent p` and `Theorem12OpenInputs8`. -/
theorem sv01_21_frozen_theorem12_open8 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs8 p) :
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
  exact sv01_21_frozen_theorem12_open7 p hQ (h.to7 hQ')

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.Theorem12OpenInputs8.estimates
#print axioms PositiveQMetric.S01.Theorem12OpenInputs8.pinnedCore
#print axioms PositiveQMetric.S01.Theorem12OpenInputs8.annulusCoreMoments
#print axioms PositiveQMetric.S01.Theorem12OpenInputs8.to7
#print axioms PositiveQMetric.S01.Theorem12OpenInputs8.of7
#print axioms PositiveQMetric.S01.sv01_21_theorem_1_2_open8
#print axioms PositiveQMetric.S01.sv01_21_frozen_theorem12_open8
