import PositiveQMetric.Appendix.A9Speed
import PositiveQMetric.Appendix.A9Weighted
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lemma A.9: compact curve codes and lengths

The source is `source/positive-q-metric-2026-11-16.pdf`, Lemma A.9,
pp. 103–104 (text lines 5466–5506). The results are independent of the field
and use the existing general partition definitions from `HigherDimLQGMetric`.
-/

noncomputable section

open Set Filter Topology BoundedContinuousFunction
open scoped ENNReal
open HigherDimLQGMetric

namespace PositiveQMetric.Appendix

/-- The exact distance-coordinate fact needed from the Borel/epigraph model
of Appendix A.4: distance evaluation is jointly measurable in the code and endpoints. -/
def DistanceEvaluationMeasurable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (D : Z → X → X → ℝ≥0∞) : Prop :=
  Measurable (fun zxy : Z × (X × X) => D zxy.1 zxy.2.1 zxy.2.2)

/-- Lemma A.9 (pp. 103–104): a compact range and a common modulus give a compact
family of curves in the uniform topology. The time space may be any compact metric space. -/
theorem isCompact_curveCodes {S X : Type*} [MetricSpace S] [CompactSpace S]
    [MetricSpace X] {K : Set X} (hK : IsCompact K) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    IsCompact {P : C(S, X) | (∀ t, P t ∈ K) ∧
      ∀ s t, dist (P s) (P t) ≤ ω (dist s t)} := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact S X
  let A : Set (S →ᵇ X) := {P | (∀ t, P t ∈ K) ∧
    ∀ s t, dist (P s) (P t) ≤ ω (dist s t)}
  have hclosed : IsClosed A := by
    have hr : IsClosed {P : S →ᵇ X | ∀ t, P t ∈ K} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun t => hK.isClosed.preimage (continuous_eval_const t)
    have hm : IsClosed {P : S →ᵇ X |
        ∀ s t, dist (P s) (P t) ≤ ω (dist s t)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_le ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const
    exact hr.inter hm
  have hequi : Equicontinuous ((↑) : A → S → X) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hw := hω.eventually (gt_mem_nhds hε)
    obtain ⟨δ, hδ, hδω⟩ := Metric.mem_nhdsWithin_iff.mp hw
    refine ⟨δ, hδ, fun s hs P => ?_⟩
    by_cases hst : t = s
    · simpa only [hst, dist_self] using hε
    apply lt_of_le_of_lt (P.property.2 t s)
    apply hδω
    constructor
    · simpa [Metric.mem_ball, Real.dist_eq,
        abs_of_nonneg (dist_nonneg : 0 ≤ dist t s), dist_comm] using hs
    · exact dist_pos.mpr hst
  exact e.toHomeomorph.isCompact_preimage.mpr
    (BoundedContinuousFunction.arzela_ascoli₂ K hK A hclosed (fun P t hP => hP.1 t) hequi)

/-- Lemma A.9 (pp. 103–104), directly on the compact curve-code carrier:
length is the supremum of rational partition sums with the endpoints included. -/
theorem curveCode_length_eq_rational {X : Type*} [TopologicalSpace X]
    {a b : ℝ} (hab : a ≤ b) (D : X → X → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun xy : X × X => D xy.1 xy.2)) (P : C(Icc a b, X)) :
    curveLengthWith D (IccExtend hab P) a b =
      rationalPartitionSup (fun s t => D (IccExtend hab P s) (IccExtend hab P t)) a b :=
  curveLength_eq_rational D hD _ P.continuous.Icc_extend' a b

/-- Lemma A.9: the weighted rational partition formula on the compact
curve-code carrier. Continuity of the weight is needed only on the curve range. -/
theorem curveCode_weightedLength_eq_rational {X : Type*} [TopologicalSpace X]
    {a b : ℝ} (hab : a ≤ b) (D : X → X → ℝ≥0∞)
    (hD : LowerSemicontinuous (fun xy : X × X => D xy.1 xy.2))
    (w : X → ℝ) (P : C(Icc a b, X)) {K : Set X}
    (hw : ContinuousOn w K) (hPK : ∀ t, P t ∈ K) :
    weightedLengthWith D w (IccExtend hab P) a b =
      rationalPartitionSup (fun s t => infAlong w (IccExtend hab P) s t *
        D (IccExtend hab P s) (IccExtend hab P t)) a b := by
  apply weightedLength_eq_rational D hD w _ P.continuous.Icc_extend'
  exact hw.comp_continuous P.continuous.Icc_extend' fun t => hPK (projIcc a b hab t)

/-- Lemma A.9: the length of a compact curve code is Borel jointly with
the distance code. `DistanceEvaluationMeasurable` records the exact Appendix A.4 input. -/
theorem measurable_curveCode_length {Z X : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [MeasurableSpace X] {a b : ℝ} (hab : a ≤ b)
    (D : Z → X → X → ℝ≥0∞) (P : Z → C(Icc a b, X))
    (hDt : ∀ z, LowerSemicontinuous (fun xy : X × X => D z xy.1 xy.2))
    (hDm : DistanceEvaluationMeasurable D)
    (hPm : ∀ t, Measurable (fun z => P z t)) :
    Measurable (fun z => curveLengthWith (D z) (IccExtend hab (P z)) a b) := by
  exact measurable_curveLength D _ a b hDt hDm
    (fun z => (P z).continuous.Icc_extend') (fun t => hPm (projIcc a b hab t))

/-- Lemma A.9: weighted length is Borel on compact curve codes, jointly
with measurable continuous weights. All values, including infinity, are retained. -/
theorem measurable_curveCode_weightedLength {Z X : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [MeasurableSpace X] {a b : ℝ} (hab : a ≤ b)
    (D : Z → X → X → ℝ≥0∞) (w : Z → X → ℝ) (P : Z → C(Icc a b, X))
    (hDt : ∀ z, LowerSemicontinuous (fun xy : X × X => D z xy.1 xy.2))
    (hDm : DistanceEvaluationMeasurable D) (hPm : ∀ t, Measurable (fun z => P z t))
    {K : Set X} (hw : ∀ z, ContinuousOn (w z) K) (hPK : ∀ z t, P z t ∈ K)
    (hwm : Measurable (fun zx : Z × X => w zx.1 zx.2)) :
    Measurable (fun z => weightedLengthWith (D z) (w z) (IccExtend hab (P z)) a b) := by
  apply measurable_weightedLength D w _ a b hDt hDm
    (fun z => (P z).continuous.Icc_extend') (fun t => hPm (projIcc a b hab t))
  · intro z
    exact (hw z).comp_continuous (P z).continuous.Icc_extend'
      fun t => hPK z (projIcc a b hab t)
  · intro t
    exact hwm.comp (measurable_id.prodMk (hPm (projIcc a b hab t)))

/-- Lemma A.9: the length lower inequality for uniformly converging
compact curve codes and epigraph-converging distances. -/
theorem curveCode_length_le_liminf {X : Type*} [MetricSpace X]
    {a b : ℝ} (hab : a ≤ b) {D : X → X → ℝ≥0∞} {Dn : ℕ → X → X → ℝ≥0∞}
    (P : C(Icc a b, X)) (Pn : ℕ → C(Icc a b, X))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n xy => (Dn n xy.1 xy.2 : EReal)) (fun xy => (D xy.1 xy.2 : EReal)))
    (hP : TendstoUniformly (fun n t => Pn n t) P atTop) :
    curveLengthWith D (IccExtend hab P) a b ≤
      liminf (fun n => curveLengthWith (Dn n) (IccExtend hab (Pn n)) a b) atTop := by
  apply curveLength_le_liminf_of_epigraph hD
  intro t ht
  exact hP.tendsto_at (projIcc a b hab t)

/-- Lemma A.9: weighted lower semicontinuity on the compact curve-code
carrier, for weights fixed or converging uniformly on the common compact range. -/
theorem curveCode_weightedLength_le_liminf {X : Type*} [MetricSpace X]
    {a b : ℝ} (hab : a ≤ b) {D : X → X → ℝ≥0∞} {Dn : ℕ → X → X → ℝ≥0∞}
    {w : X → ℝ} {wn : ℕ → X → ℝ} (P : C(Icc a b, X)) (Pn : ℕ → C(Icc a b, X))
    {K : Set X} (hK : IsCompact K)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n xy => (Dn n xy.1 xy.2 : EReal)) (fun xy => (D xy.1 xy.2 : EReal)))
    (hPK : ∀ t, P t ∈ K) (hPnK : ∀ n t, Pn n t ∈ K)
    (hP : TendstoUniformly (fun n t => Pn n t) P atTop)
    (hw : ContinuousOn w K) (hwn : ∀ n, ContinuousOn (wn n) K)
    (hwlim : TendstoUniformlyOn wn w atTop K) :
    weightedLengthWith D w (IccExtend hab P) a b ≤
      liminf (fun n => weightedLengthWith (Dn n) (wn n) (IccExtend hab (Pn n)) a b) atTop := by
  apply weightedLength_le_liminf_of_epigraph hK hD
    P.continuous.Icc_extend'.continuousOn (fun n => (Pn n).continuous.Icc_extend'.continuousOn)
    (fun t _ => hPK (projIcc a b hab t)) (fun n t _ => hPnK n (projIcc a b hab t))
  · exact (hP.comp (projIcc a b hab)).tendstoUniformlyOn
  · exact hw
  · exact hwn
  · exact hwlim

end PositiveQMetric.Appendix
