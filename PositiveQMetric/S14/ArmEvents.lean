import PositiveQMetric.Appendix.A9
import LQGMetric.Meas.UM

/-!
# Borel arm tests and universal success events

SV-14.16, Proposition 13.8, paper text lines 3175–3212. Arms are coded
by actual Euclidean continuous curves and countable metric-speed tests.
The distance family is the compact-constrained coordinate supplied by A.2;
no assumption that a general open internal metric is lsc is made.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric

namespace PositiveQMetric.S14

/-- The literal boundary and finite metric-speed tests on unit-time curve
codes. When the range type is the closed band, containment is part of its type. -/
def ArmCode {X : Type*} [TopologicalSpace X] (D : X → X → ℝ≥0∞)
    (inner outer : Set X) (P : C(unitInterval, X)) : Prop :=
  P 0 ∈ inner ∧ P 1 ∈ outer ∧ ∃ N : ℕ,
    Appendix.MetricSpeedBound D (IccExtend zero_le_one P) (N : ℝ≥0) 0 1

/-- SV-14.16: the full arm relation is Borel jointly in its constrained
metric coordinate and its curve code. -/
theorem measurableSet_armCode {S X : Type*} [MeasurableSpace S]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (D : S → X → X → ℝ≥0∞)
    (hDt : ∀ s, LowerSemicontinuous (fun p : X × X => D s p.1 p.2))
    (hDm : Measurable (fun p : S × (X × X) => D p.1 p.2.1 p.2.2))
    (inner outer : Set X) (hi : MeasurableSet inner) (ho : MeasurableSet outer) :
    MeasurableSet {p : S × C(unitInterval, X) | ArmCode (D p.1) inner outer p.2} := by
  have hspeed (N : ℕ) : MeasurableSet {p : S × C(unitInterval, X) |
      Appendix.MetricSpeedBound (D p.1) (IccExtend zero_le_one p.2) (N : ℝ≥0) 0 1} := by
    apply Appendix.measurableSet_metricSpeedBound _ _ _ zero_le_one
    · exact fun p => hDt p.1
    · exact hDm.comp (measurable_fst.fst.prodMk measurable_snd)
    · intro p
      exact p.2.continuous.Icc_extend'
    · intro t
      exact (continuous_eval_const (projIcc 0 1 zero_le_one t)).measurable.comp measurable_snd
    · exact measurable_const
  have h0 : MeasurableSet {p : S × C(unitInterval, X) | p.2 0 ∈ inner} :=
    hi.preimage ((continuous_eval_const 0).measurable.comp measurable_snd)
  have h1 : MeasurableSet {p : S × C(unitInterval, X) | p.2 1 ∈ outer} :=
    ho.preimage ((continuous_eval_const 1).measurable.comp measurable_snd)
  convert h0.inter (h1.inter (MeasurableSet.iUnion hspeed)) using 1
  ext p
  simp only [ArmCode, mem_inter_iff, mem_iUnion, mem_ofPred_eq]

/-- SV-14.16: arm lengths are actual partition lengths and are Borel on
the same curve-code carrier. This is the rational-partition theorem A.9. -/
theorem measurable_armCode_length {S X : Type*} [MeasurableSpace S]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (D : S → X → X → ℝ≥0∞)
    (hDt : ∀ s, LowerSemicontinuous (fun p : X × X => D s p.1 p.2))
    (hDm : Measurable (fun p : S × (X × X) => D p.1 p.2.1 p.2.2)) :
    Measurable (fun p : S × C(unitInterval, X) =>
      curveLengthWith (D p.1) (IccExtend zero_le_one p.2) 0 1) := by
  apply Appendix.measurable_curveCode_length zero_le_one
    (fun p : S × C(unitInterval, X) => D p.1) (fun p => p.2)
  · exact fun p => hDt p.1
  · exact hDm.comp (measurable_fst.fst.prodMk measurable_snd)
  · intro t
    exact (continuous_eval_const t).measurable.comp measurable_snd

/-- The two-arm universal success test is universally measurable once its
literal arm and intrinsic-cost relations have passed their Borel tests.
The quantifier ranges over all codes, on one event. -/
theorem allArm_success_universallyMeasurable
    {S P : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace P] [StandardBorelSpace P]
    (armD armE : S → P → Prop) (connect : S → P → P → Prop)
    (seed : S → P → Prop)
    (hD : MeasurableSet {p : S × P | armD p.1 p.2})
    (hE : MeasurableSet {p : S × P | armE p.1 p.2})
    (hconnect : MeasurableSet {p : S × (P × P) | connect p.1 p.2.1 p.2.2})
    (hseed : MeasurableSet {p : S × P | seed p.1 p.2}) :
    LQGMetric.UMeasurableSet {s | (∀ p q, armD s p → armE s q → connect s p q) ∧
      ∀ p, armD s p → seed s p} := by
  have hrel : MeasurableSet {p : S × (P × P) |
      armD p.1 p.2.1 → armE p.1 p.2.2 → connect p.1 p.2.1 p.2.2} := by
    convert (hD.preimage (measurable_fst.prodMk measurable_snd.fst)).compl.union
      ((hE.preimage (measurable_fst.prodMk measurable_snd.snd)).compl.union hconnect) using 1
    ext p
    simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq, imp_iff_not_or]
  have hpair : LQGMetric.UMeasurableSet
      {s | ∀ pq : P × P, armD s pq.1 → armE s pq.2 → connect s pq.1 pq.2} :=
    LQGMetric.UMeasurableSet.setOf_forall hrel
  have hseedrel : MeasurableSet {p : S × P | armD p.1 p.2 → seed p.1 p.2} := by
    convert hD.compl.union hseed using 1
    ext p
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  have hseed' : LQGMetric.UMeasurableSet {s | ∀ p, armD s p → seed s p} :=
    LQGMetric.UMeasurableSet.setOf_forall hseedrel
  convert hpair.inter hseed' using 1
  ext s
  simp only [mem_inter_iff, mem_ofPred_eq, Prod.forall]

/-- A completed-local universal success test admits a Borel representative
under the local-block law, and pulling it back preserves its probability.
This is the version needed before applying independence to local blocks. -/
theorem allArm_success_local_version {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω) [IsFiniteMeasure μ]
    (block : Ω → S) (hb : Measurable block) {success : Set S}
    (hs : LQGMetric.UMeasurableSet success) :
    ∃ A : Set S, MeasurableSet A ∧
      block ⁻¹' success =ᵐ[μ] block ⁻¹' A ∧ μ (block ⁻¹' success) = μ (block ⁻¹' A) := by
  have hn := hs (μ.map block) inferInstance
  obtain ⟨A, _, hA, heq⟩ := hn.exists_measurable_superset_ae_eq
  have hp : block ⁻¹' success =ᵐ[μ] block ⁻¹' A := by
    exact ae_of_ae_map hb.aemeasurable heq.symm
  exact ⟨A, hA, hp, measure_congr hp⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.measurableSet_armCode
#print axioms PositiveQMetric.S14.measurable_armCode_length
#print axioms PositiveQMetric.S14.allArm_success_universallyMeasurable
#print axioms PositiveQMetric.S14.allArm_success_local_version
