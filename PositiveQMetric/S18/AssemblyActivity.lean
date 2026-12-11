import PositiveQMetric.S18.AssemblyOutputEventsI11
import PositiveQMetric.S17.PathTests
import PositiveQMetric.Appendix.A12
import PositiveQMetric.S01.Scaling

/-!
# The activity clause of the output events: Borel rational activity for Borel rules

The third clause of the SV-18.19 output event (activity count, needed by the ledger's
active sets, SV-18.21). Activity of a label is S17's rational test
(`RationalActiveInterval`, Lemma 13.26's proved-equivalent rational form of the active
interval) for the **unweighted** rules at the base field, along the base path:

* `weightedDistOn_one_eq_internalEDist`: constant weight `1` gives the actual internal
  distance at every pair of points;
* `s18_weightedInternalEvaluation_rule`: S17's `WeightedInternalEvaluationInput` for a Borel
  rule, weight `1`, bounded open `U` (A.2, `lemmaA2_euclidean_bounded_open_measurable`);
* `s18_measurableSet_rationalActive_rule`: the rational activity of the field/code pair is
  Borel (S17's `measurableSet_rationalActive`);
* `s18_measurableSet_rationalActive_unit`: the same with the threshold `b·u(z)` scaled by a
  Borel unit (countable union over rational thresholds), so that the clause is invariant
  under the common Weyl factor.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric LQGMetric.MetricGeometry

/-- Constant weight `1` gives the actual internal distance, at every pair of points. -/
theorem weightedDistOn_one_eq_internalEDist {α : Type*} (D : ExtMetric α) (U : Set α)
    (x y : α) :
    D.weightedDistOn (fun _ => (1 : ℝ)) U (x, y) =
      internalEDist (D.pt '' U) (D.pt x) (D.pt y) := by
  unfold ExtMetric.weightedDistOn weylDistOn
  rw [← internalWith_edist]
  unfold internalWith
  refine iInf_congr fun P => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => ?_
  rw [curveLengthWith_edist]
  have hle : HigherDimLQGMetric.weightedLength ((fun _ => (1 : ℝ)) ∘ D.val) P 0 1 ≤
      ENNReal.ofReal 1 * curveLength P 0 1 :=
    HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength fun _ _ => le_rfl
  have hge : ENNReal.ofReal 1 * curveLength P 0 1 ≤
      HigherDimLQGMetric.weightedLength ((fun _ => (1 : ℝ)) ∘ D.val) P 0 1 :=
    HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength zero_le_one fun _ _ => le_rfl
  rw [ENNReal.ofReal_one, one_mul] at hle hge
  exact le_antisymm hle hge

local instance s18ActLSCSecondCountable (d : ℕ) :
    SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

local instance s18ActEpi {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

/-- **S17's `WeightedInternalEvaluationInput` for a Borel rule** (weight `1`, bounded open
`U`). -/
theorem s18_weightedInternalEvaluation_rule {p : Parameters} {E : Rule p} (hE : BorelRule E)
    {U : Set (Space p.d)} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    S17.WeightedInternalEvaluationInput E (fun _ => 1) U := by
  have hm : LowerSemicontinuous (fun q : LSCMetric (Space p.d) × (Space p.d × Space p.d) =>
      Appendix.testedDistance (lscEMetric q.1) q.2.1 q.2.2) :=
    (s18_lowerSemicontinuous_eval p.d).comp continuous_id
  have h := Appendix.lemmaA2_euclidean_bounded_open_measurable (S := LSCMetric (Space p.d))
    (fun M => lscEMetric M) hm hU hb
  have heq : (fun z : Distribution p.d × (Space p.d × Space p.d) =>
      (E z.1).toExtMetric.weightedDistOn (fun _ => 1) U z.2) =
      (fun q : LSCMetric (Space p.d) × (Space p.d × Space p.d) =>
        Appendix.testedInternalDistance (lscEMetric q.1) U q.2.1 q.2.2) ∘
        (fun z => (E z.1, z.2)) := by
    funext z
    simp only [Function.comp_apply]
    rw [weightedDistOn_one_eq_internalEDist]
    unfold Appendix.testedInternalDistance
    have hset : ((E z.1).toExtMetric.pt '' U : Set (E z.1).toExtMetric.Space) =
        (Appendix.ambientPoint ⁻¹' U : Set (Appendix.TestedMetricSpace (lscEMetric (E z.1)))) :=
      Set.image_id U
    rw [hset]
    rfl
  unfold S17.WeightedInternalEvaluationInput
  rw [heq]
  exact h.comp (((s18_measurable_rule hE).comp measurable_fst).prodMk measurable_snd)

/-- **Rational activity of a field/code pair is Borel** for Borel rules (unweighted,
bounded open activity region). -/
theorem s18_measurableSet_rationalActive_rule {p : Parameters} {D E : Rule p}
    (hD : BorelRule D) (hE : BorelRule E) {U : Set (Space p.d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (b c1 : ℝ) :
    letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
    MeasurableSet {z : Distribution p.d × C(unitInterval, Space p.d) |
      S17.RationalActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric (fun _ => 1) U b c1
        (Set.IccExtend zero_le_one z.2)} := by
  letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
  haveI : BorelSpace C(unitInterval, Space p.d) := ⟨rfl⟩
  exact S17.measurableSet_rationalActive D E (s18_measurable_rule hD)
    (ContinuousMap.const _ 1) hU (s18_weightedInternalEvaluation_rule hE hU hb) b c1

/-- The rational activity with the threshold scaled by a Borel unit is Borel: the strict
lower bound `b·u(z) < D-length` is the countable union over rationals `q > b·u(z)`. -/
theorem s18_measurableSet_rationalActive_unit {p : Parameters} {D E : Rule p}
    (hD : BorelRule D) (hE : BorelRule E) {U : Set (Space p.d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (b c1 : ℝ) {u : Distribution p.d → ℝ} (hu : Measurable u) :
    letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
    MeasurableSet {z : Distribution p.d × C(unitInterval, Space p.d) |
      S17.RationalActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric (fun _ => 1) U
        (b * u z.1) c1 (Set.IccExtend zero_le_one z.2)} := by
  letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
  have hset : {z : Distribution p.d × C(unitInterval, Space p.d) |
      S17.RationalActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric (fun _ => 1) U
        (b * u z.1) c1 (Set.IccExtend zero_le_one z.2)} =
      ⋃ q : ℚ, ({z : Distribution p.d × C(unitInterval, Space p.d) | b * u z.1 < q} ∩
        {z | S17.RationalActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric (fun _ => 1) U
          q c1 (Set.IccExtend zero_le_one z.2)}) := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨s, t, hs0, hst, ht1, hmaps, hlow, hratio⟩
      -- a rational strictly between the threshold and the length
      have hlt : ENNReal.ofReal (b * u z.1) < (D z.1).toExtMetric.weightedLen (fun _ => 1)
          (Set.IccExtend zero_le_one z.2) s t := hlow
      obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ, b * u z.1 < q ∧ ENNReal.ofReal q <
          (D z.1).toExtMetric.weightedLen (fun _ => 1) (Set.IccExtend zero_le_one z.2) s t := by
        by_cases htop : (D z.1).toExtMetric.weightedLen (fun _ => 1)
            (Set.IccExtend zero_le_one z.2) s t = ⊤
        · obtain ⟨q, hq⟩ := exists_rat_gt (b * u z.1)
          exact ⟨q, hq, htop ▸ ENNReal.ofReal_lt_top⟩
        · set ℓ := ((D z.1).toExtMetric.weightedLen (fun _ => 1)
            (Set.IccExtend zero_le_one z.2) s t).toReal with hℓ
          have hℓeq : ENNReal.ofReal ℓ = (D z.1).toExtMetric.weightedLen (fun _ => 1)
              (Set.IccExtend zero_le_one z.2) s t := ENNReal.ofReal_toReal htop
          rw [← hℓeq] at hlt
          have hbl' := ENNReal.ofReal_lt_ofReal_iff'.mp hlt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hbl'.1
          refine ⟨q, hq1, ?_⟩
          rw [← hℓeq]
          exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hq2, hbl'.2⟩
      exact ⟨q, hq1, s, t, hs0, hst, ht1, hmaps, hq2, hratio⟩
    · rintro ⟨q, hq, s, t, hs0, hst, ht1, hmaps, hlow, hratio⟩
      refine ⟨s, t, hs0, hst, ht1, hmaps, ?_, hratio⟩
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hq.le) hlow
  rw [hset]
  refine MeasurableSet.iUnion fun q => (measurableSet_lt (hu.const_mul b |>.comp measurable_fst)
    measurable_const).inter ?_
  exact s18_measurableSet_rationalActive_rule hD hE hU hb q c1

/-- Rational activity is invariant under a common scaling of both metrics and of the
threshold. -/
theorem rationalActive_scale_iff {X : Type*} (D E : ExtMetric X) {l : ℝ} (hl : 0 < l)
    (U : Set X) (b c1 : ℝ) (P : ℝ → X) :
    S17.RationalActiveInterval (D.scale l hl) (E.scale l hl) (fun _ => 1) U (l * b) c1 P ↔
      S17.RationalActiveInterval D E (fun _ => 1) U b c1 P := by
  have h0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.mpr hl).ne'
  have hT : ENNReal.ofReal l ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb : ∀ len : ℝ≥0∞, ENNReal.ofReal (l * b) < ENNReal.ofReal l * len ↔
      ENNReal.ofReal b < len := by
    intro len
    rcases le_or_gt b 0 with hb0 | hb0
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hl.le hb0),
        ENNReal.ofReal_of_nonpos hb0]
      rw [ENNReal.mul_pos_iff]
      exact ⟨fun h => h.2, fun h => ⟨ENNReal.ofReal_pos.mpr hl, h⟩⟩
    · rw [ENNReal.ofReal_mul hl.le]
      exact ENNReal.mul_lt_mul_iff_right h0 hT
  unfold S17.RationalActiveInterval
  refine exists_congr fun q => exists_congr fun r => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [ExtMetric.weightedLen_scale, ExtMetric.weightedDistOn_scale, hb]
  refine and_congr_right fun _ => ?_
  rw [mul_left_comm]
  exact ENNReal.mul_lt_mul_iff_right h0 hT

end PositiveQMetric

#print axioms PositiveQMetric.weightedDistOn_one_eq_internalEDist
#print axioms PositiveQMetric.s18_weightedInternalEvaluation_rule
#print axioms PositiveQMetric.s18_measurableSet_rationalActive_rule
#print axioms PositiveQMetric.s18_measurableSet_rationalActive_unit
#print axioms PositiveQMetric.rationalActive_scale_iff
