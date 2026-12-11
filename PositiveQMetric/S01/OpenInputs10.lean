import PositiveQMetric.S01.OpenInputs9Q
import PositiveQMetric.S08.ClipMultiFaceDil
import PositiveQMetric.S08.GeodAttachLocal
import PositiveQMetric.S21.T21R5R4G
import PositiveQMetric.S18.PathInsertFieldDC4
import PositiveQMetric.S18.T18PDbClose

/-!
# Recount 10: Theorem 1.2 from an explicit list of the remaining open inputs (orchestrator, 12-11)

Each field of `Theorem12OpenInputs10` is one open statement; every other input of Theorem 1.2 is discharged here by a proved
theorem. Field 1 is closed (§9 round 7). Field 2 (cubical buffers, ruling Q38) is reduced to the cube-exterior Proposition 8.2 at
margin 0 (`s01_prelimitCoreMomentsQ_of_margin0`, P2c). Field 3 is reduced to the guarded R4 tail (`T21R5TailFieldBandsR4G`,
rulings Q39–Q44; R6-EnvGuard). Field 4 is reduced to the repaired record (R-D4, ruling Q44; R6-F4Record) at T1's collar menus
(`t08ga_hmenu`), plus the null-measurability of the shifted crossing event; its other inputs (`I13CanonicalBoundedBallsInput`,
`S18PairCor139Input`) are proved from `0 < Q p`. Fields 3 and 4 are bundles whose clauses are being proved separately.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry S01

/-- Field 4's record data at T1's collar menus: the `hdata` hypothesis of
`s18_asm5PairPredecessorField_of_pathMenusPdC4`, verbatim, with the collar points and sets of `t08ga_hmenu`. -/
def T12F4RecordData (p : Parameters) : Prop := ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
          S18MenuOutputG p D c AUp pUp (t08gaPt₁ p D c) (t08gaPt₂ p D c) (t08gaU₁ p D c) (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ →
          ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
          S18PairPredecessorDataRPdC4 p D E c AUp pUp ARev pRev (t08gaPt₁ p D c) (t08gaPt₂ p D c) (t08gaU₁ p D c)
            (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂

/-- **Recount 10: the remaining open inputs of Theorem 1.2, one field each.** -/
structure Theorem12OpenInputs10 (p : Parameters) : Prop where
  /-- Field 2: the cube-exterior Proposition 8.2 at margin 0 (one template; task P2b0-Margin0). -/
  cornerMargin0 : 0 < Q p → S08Prop82CubeExtMargin p.d fun _ => 0
  /-- Field 3: the guarded R4 tail (density of certified labels and the step clauses). -/
  transferTail : 0 < Q p → T21R5TailFieldBandsR4G p
  /-- Field 4: the repaired predecessor record at T1's collar menus. -/
  predecessorRecord : 0 < Q p → T12F4RecordData p
  /-- Field 4: null-measurability of the shifted middle-shell crossing event. -/
  shiftedCrossingNullMeas : 0 < Q p → S18ShiftedCrossingNullMeas p

/-- Recount 10 gives recount 9 (cubical form): every input other than the four fields is a proved theorem. -/
theorem theorem12OpenInputs9Q_of_10 (p : Parameters) (h : Theorem12OpenInputs10 p) :
    Theorem12OpenInputs9Q p where
  prelimitCoreMoments := fun hQ => s01_prelimitCoreMomentsQ_of_margin0 p hQ (h.cornerMargin0 hQ)
  pairPredecessors := fun hQ =>
    s18_asm5PairPredecessorField_of_pathMenusPdC4 p (h.shiftedCrossingNullMeas hQ)
      (I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ))
      (S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ) (s09_uniformEstimates_holds p hQ))
      (t08gaPt₁ p) (t08gaPt₂ p) (t08gaU₁ p) (t08gaU₂ p) (t08ga_hmenu p hQ) (h.predecessorRecord hQ)
  transferCount := fun hQ => t21r5r4g_asm6TransferCountField_of_tailFieldBandsR4G p (h.transferTail hQ)

/-- **Theorem 1.2 (the frozen conclusion, verbatim) from recount 10's four open inputs.** -/
theorem sv01_21_frozen_theorem12_open10 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs10 p) :
    type_of% (sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_10 p h)) :=
  sv01_21_frozen_theorem12_open9Q p hQ (theorem12OpenInputs9Q_of_10 p h)

end PositiveQMetric

#print axioms PositiveQMetric.sv01_21_frozen_theorem12_open10
