import PositiveQMetric.Metric.Internal
import PositiveQMetric.Metric.Weighted
import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.S12.WeightedRecovery
import PositiveQMetric.S12.RationalReconstruction

/-!
# SV-17.1: comparison of the actual metrics and their curve costs

This proves the comparison in (13.14), paper text lines 3693–3702. All
constrained distances below are the actual path infima `ExtMetric.internal`,
including compact constraints; they are not restrictions of endpoint distance.
The generic partition and weighted Darboux calculus is reused from
`HigherDimLQGMetric.Metric.Partition` and `Metric.WeightedLength`.
-/

noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- Literal pointwise comparison (13.14); no curve consequences are fields. -/
structure MetricComparable {X : Type*} (D E : ExtMetric X) (c C : ℝ) : Prop where
  lower_pos : 0 < c
  constants_le : c ≤ C
  lower : ∀ x y, ENNReal.ofReal c * D (x, y) ≤ E (x, y)
  upper : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)

namespace ExtMetric
variable {X : Type*} {D E : ExtMetric X}

/-- Pointwise upper comparison transfers to every partition length. -/
theorem len_le_mul_of_dist_le {k : ℝ≥0∞}
    (h : ∀ x y, E (x, y) ≤ k * D (x, y)) (P : ℝ → X) (a b : ℝ) :
    E.len P a b ≤ k * D.len P a b := by
  rw [E.len_eq_curveLengthWith, D.len_eq_curveLengthWith,
    ← curveLengthWith_const_mul]
  exact curveLengthWith_mono fun _ _ _ _ _ => h _ _

/-- Pointwise lower comparison transfers to every partition length. -/
theorem mul_len_le_of_dist_le {k : ℝ≥0∞}
    (h : ∀ x y, k * D (x, y) ≤ E (x, y)) (P : ℝ → X) (a b : ℝ) :
    k * D.len P a b ≤ E.len P a b := by
  rw [E.len_eq_curveLengthWith, D.len_eq_curveLengthWith,
    ← curveLengthWith_const_mul]
  exact curveLengthWith_mono fun _ _ _ _ _ => h _ _

/-- The identity between the two metric topologies is Lipschitz under a finite
upper comparison. This does not identify either topology with a Euclidean one. -/
theorem lipschitz_identity_of_dist_le {k : ℝ≥0}
    (h : ∀ x y, E (x, y) ≤ (k : ℝ≥0∞) * D (x, y)) :
    LipschitzWith k (E.pt ∘ D.val) := by
  intro x y
  exact h (D.val x) (D.val y)

/-- Upper comparison of the literal path infima, with their own curve topologies. -/
theorem internal_le_mul_of_dist_le {k : ℝ≥0} (hk : k ≠ 0)
    (h : ∀ x y, E (x, y) ≤ (k : ℝ≥0∞) * D (x, y))
    (S : Set X) (p : S × S) :
    E.internal S p ≤ (k : ℝ≥0∞) * D.internal S p := by
  rw [D.internal_eq_iInf_len]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hk) ENNReal.coe_ne_top]
  refine le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun hP =>
    le_iInf fun hS => le_iInf fun ha => le_iInf fun hb => ?_
  have hc : E.IsCurve P a b := ⟨hP.1,
    (lipschitz_identity_of_dist_le h).continuous.comp_continuousOn hP.2⟩
  have hi := E.internal_le_len S hc hS
  simpa only [ha, hb] using hi.trans (len_le_mul_of_dist_le h P a b)

/-- Weighted lengths obey exactly the same pointwise metric comparison. -/
theorem weightedLen_le_mul_of_dist_le {k : ℝ≥0∞}
    (h : ∀ x y, E (x, y) ≤ k * D (x, y))
    (w : X → ℝ) (P : ℝ → X) (a b : ℝ) :
    E.weightedLen w P a b ≤ k * D.weightedLen w P a b := by
  unfold weightedLen weightedLength
  rw [← partitionSup_const_mul]
  apply partitionSup_mono
  intro u v _ _ _
  change infAlong (w ∘ E.val) (E.pt ∘ P) u v * E.len P u v ≤
    k * (infAlong (w ∘ D.val) (D.pt ∘ P) u v * D.len P u v)
  rw [mul_left_comm k]
  exact mul_le_mul' le_rfl (len_le_mul_of_dist_le h P u v)

/-- Weighted lower comparison, including infinite lengths. -/
theorem mul_weightedLen_le_of_dist_le {k : ℝ≥0∞}
    (h : ∀ x y, k * D (x, y) ≤ E (x, y))
    (w : X → ℝ) (P : ℝ → X) (a b : ℝ) :
    k * D.weightedLen w P a b ≤ E.weightedLen w P a b := by
  unfold weightedLen weightedLength
  rw [← partitionSup_const_mul]
  apply partitionSup_mono
  intro u v _ _ _
  change k * (infAlong (w ∘ D.val) (D.pt ∘ P) u v * D.len P u v) ≤
    infAlong (w ∘ E.val) (E.pt ∘ P) u v * E.len P u v
  rw [mul_left_comm k]
  exact mul_le_mul' le_rfl (mul_len_le_of_dist_le h P u v)

/-- Weighted constrained path infima respect a finite pointwise upper comparison. -/
theorem weightedDistOn_le_mul_of_dist_le {k : ℝ≥0} (hk : k ≠ 0)
    (h : ∀ x y, E (x, y) ≤ (k : ℝ≥0∞) * D (x, y))
    (w : X → ℝ) (S : Set X) (x y : X) :
    E.weightedDistOn w S (x, y) ≤ (k : ℝ≥0∞) * D.weightedDistOn w S (x, y) := by
  unfold weightedDistOn weylDistOn
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hk) ENNReal.coe_ne_top]
  refine le_iInf fun P => le_iInf fun hc => le_iInf fun h0 => le_iInf fun h1 =>
    le_iInf fun hS => ?_
  let Q : ℝ → X := D.val ∘ P
  have hQ : E.IsCurve Q 0 1 := ⟨zero_le_one,
    (lipschitz_identity_of_dist_le h).continuous.comp_continuousOn hc⟩
  have hQS : MapsTo Q (Icc 0 1) S := by
    intro t ht
    obtain ⟨z, hz, heq⟩ := hS ht
    change D.val (P t) ∈ S
    rw [← heq]
    exact hz
  change E.weightedDistOn w S (x, y) ≤ (k : ℝ≥0∞) * D.weightedLen w Q 0 1
  have hi := E.weightedDistOn_le_weightedLen w S hQ hQS
  have hQ0 : Q 0 = x := congrArg D.val h0
  have hQ1 : Q 1 = y := congrArg D.val h1
  simpa only [hQ0, hQ1] using
    hi.trans (weightedLen_le_mul_of_dist_le h w Q 0 1)

end ExtMetric

namespace MetricComparable
variable {X : Type*} {D E : ExtMetric X} {c C : ℝ}

/-- Both metric length inequalities in SV-17.1, without a finiteness restriction. -/
theorem length_compare (h : MetricComparable D E c C) (P : ℝ → X) (a b : ℝ) :
    ENNReal.ofReal c * D.len P a b ≤ E.len P a b ∧
      E.len P a b ≤ ENNReal.ofReal C * D.len P a b :=
  ⟨ExtMetric.mul_len_le_of_dist_le h.lower P a b,
    ExtMetric.len_le_mul_of_dist_le h.upper P a b⟩

/-- Both weighted length inequalities for a common weight (in particular every
positive continuous weight in SV-17.1). -/
theorem weightedLength_compare (h : MetricComparable D E c C)
    (w : X → ℝ) (P : ℝ → X) (a b : ℝ) :
    ENNReal.ofReal c * D.weightedLen w P a b ≤ E.weightedLen w P a b ∧
      E.weightedLen w P a b ≤ ENNReal.ofReal C * D.weightedLen w P a b :=
  ⟨ExtMetric.mul_weightedLen_le_of_dist_le h.lower w P a b,
    ExtMetric.weightedLen_le_mul_of_dist_le h.upper w P a b⟩

/-- Solving the lower comparison for D gives a finite inverse upper constant. -/
theorem inverse_upper (h : MetricComparable D E c C) (x y : X) :
    D (x, y) ≤ (ENNReal.ofReal c)⁻¹ * E (x, y) := by
  calc
    D (x, y) = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * D (x, y)) :=
      (ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr h.lower_pos).ne'
        ENNReal.ofReal_ne_top).symm
    _ ≤ (ENNReal.ofReal c)⁻¹ * E (x, y) := mul_le_mul' le_rfl (h.lower x y)

/-- Comparability identifies the metric-continuous curve classes. -/
theorem isCurve_iff (h : MetricComparable D E c C) (P : ℝ → X) (a b : ℝ) :
    D.IsCurve P a b ↔ E.IsCurve P a b := by
  have hc0 : Real.toNNReal c ≠ 0 := (Real.toNNReal_pos.mpr h.lower_pos).ne'
  have hi : ∀ x y, D (x, y) ≤ ((Real.toNNReal c)⁻¹ : ℝ≥0) * E (x, y) := by
    simpa only [ENNReal.coe_inv hc0, ENNReal.ofNNReal_toNNReal] using h.inverse_upper
  have hu : ∀ x y, E (x, y) ≤ (Real.toNNReal C : ℝ≥0∞) * D (x, y) := h.upper
  constructor
  · intro hp
    exact ⟨hp.1, (ExtMetric.lipschitz_identity_of_dist_le hu).continuous.comp_continuousOn hp.2⟩
  · intro hp
    exact ⟨hp.1, (ExtMetric.lipschitz_identity_of_dist_le hi).continuous.comp_continuousOn hp.2⟩

/-- Both comparisons for actual internal distances in every constraint. -/
theorem internal_compare (h : MetricComparable D E c C) (S : Set X) (p : S × S) :
    ENNReal.ofReal c * D.internal S p ≤ E.internal S p ∧
      E.internal S p ≤ ENNReal.ofReal C * D.internal S p := by
  have hc0 : Real.toNNReal c ≠ 0 := (Real.toNNReal_pos.mpr h.lower_pos).ne'
  have hC0 : Real.toNNReal C ≠ 0 :=
    (Real.toNNReal_pos.mpr (h.lower_pos.trans_le h.constants_le)).ne'
  have hi : ∀ x y, D (x, y) ≤ (((Real.toNNReal c)⁻¹ : ℝ≥0) : ℝ≥0∞) * E (x, y) := by
    simpa only [ENNReal.coe_inv hc0, ENNReal.ofNNReal_toNNReal] using h.inverse_upper
  constructor
  · have hrev := ExtMetric.internal_le_mul_of_dist_le (inv_ne_zero hc0) hi S p
    have hrev' : D.internal S p ≤ (ENNReal.ofReal c)⁻¹ * E.internal S p := by
      simpa only [ENNReal.coe_inv hc0, ENNReal.ofNNReal_toNNReal] using hrev
    calc
      ENNReal.ofReal c * D.internal S p ≤
          ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * E.internal S p) :=
        mul_le_mul' le_rfl hrev'
      _ = E.internal S p := ENNReal.mul_inv_cancel_left
        (ENNReal.ofReal_pos.mpr h.lower_pos).ne' ENNReal.ofReal_ne_top
  · exact ExtMetric.internal_le_mul_of_dist_le hC0 h.upper S p

/-- The weighted version uses the same actual constrained paths. -/
theorem weightedDistOn_compare (h : MetricComparable D E c C)
    (w : X → ℝ) (S : Set X) (x y : X) :
    ENNReal.ofReal c * D.weightedDistOn w S (x, y) ≤ E.weightedDistOn w S (x, y) ∧
      E.weightedDistOn w S (x, y) ≤ ENNReal.ofReal C * D.weightedDistOn w S (x, y) := by
  have hc0 : Real.toNNReal c ≠ 0 := (Real.toNNReal_pos.mpr h.lower_pos).ne'
  have hC0 : Real.toNNReal C ≠ 0 :=
    (Real.toNNReal_pos.mpr (h.lower_pos.trans_le h.constants_le)).ne'
  have hi : ∀ x y, D (x, y) ≤ (((Real.toNNReal c)⁻¹ : ℝ≥0) : ℝ≥0∞) * E (x, y) := by
    simpa only [ENNReal.coe_inv hc0, ENNReal.ofNNReal_toNNReal] using h.inverse_upper
  constructor
  · have hrev := ExtMetric.weightedDistOn_le_mul_of_dist_le (inv_ne_zero hc0) hi w S x y
    have hrev' : D.weightedDistOn w S (x, y) ≤
        (ENNReal.ofReal c)⁻¹ * E.weightedDistOn w S (x, y) := by
      simpa only [ENNReal.coe_inv hc0, ENNReal.ofNNReal_toNNReal] using hrev
    calc
      ENNReal.ofReal c * D.weightedDistOn w S (x, y) ≤
          ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * E.weightedDistOn w S (x, y)) :=
        mul_le_mul' le_rfl hrev'
      _ = E.weightedDistOn w S (x, y) := ENNReal.mul_inv_cancel_left
        (ENNReal.ofReal_pos.mpr h.lower_pos).ne' ENNReal.ofReal_ne_top
  · exact ExtMetric.weightedDistOn_le_mul_of_dist_le hC0 h.upper w S x y

/-- Finite-distance components coincide. -/
theorem finiteDist_iff (h : MetricComparable D E c C) (x y : X) :
    D.FiniteDist x y ↔ E.FiniteDist x y := by
  constructor
  · intro hf
    exact (h.upper x y).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  · intro hf
    exact (h.inverse_upper x y).trans_lt (ENNReal.mul_lt_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h.lower_pos).ne').lt_top hf)

/-- Finite variation, hence rectifiability once continuity is imposed, agrees. -/
theorem finiteLength_iff (h : MetricComparable D E c C) (P : ℝ → X) (a b : ℝ) :
    D.len P a b < ∞ ↔ E.len P a b < ∞ := by
  constructor
  · intro hf
    exact (h.length_compare P a b).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  · intro hf
    exact (ExtMetric.len_le_mul_of_dist_le h.inverse_upper P a b).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h.lower_pos).ne').lt_top hf)

/-- Finite-distance comparability preserves nonsingular points. -/
theorem nonsingular_iff (h : MetricComparable D E c C) (x : X) :
    D.Nonsingular x ↔ E.Nonsingular x := by
  simp only [ExtMetric.Nonsingular, h.finiteDist_iff]

/-- Both continuity and finite length agree, so the rectifiable curve classes
are the same actual metric-continuous paths. -/
theorem rectifiable_iff (h : MetricComparable D E c C) (P : ℝ → X) (a b : ℝ) :
    (D.IsCurve P a b ∧ D.len P a b < ∞) ↔
      (E.IsCurve P a b ∧ E.len P a b < ∞) :=
  and_congr (h.isCurve_iff P a b) (h.finiteLength_iff P a b)

/-- Every D-ball is contained in a finite E-ball, so Euclidean boundedness
of finite metric balls transfers from E to D. -/
theorem metricBallsBounded_transfer [PseudoMetricSpace X]
    (h : MetricComparable D E c C) (hE : MetricBallsBoundedInput E) :
    MetricBallsBoundedInput D := by
  intro x R hR
  apply (hE x (ENNReal.ofReal C * R)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)).subset
  intro y hy
  exact (h.upper x y).trans (mul_le_mul' le_rfl hy)

/-- SV-17.1: transfer the exact upstream rational access property by dividing
E-access costs by c. -/
theorem localIntrinsicRationalDensity_transfer {d : ℕ}
    {D E : ExtMetric (Space d)} {c C : ℝ} (h : MetricComparable D E c C)
    (hE : LocalIntrinsicRationalDensityInput E) : LocalIntrinsicRationalDensityInput D := by
  intro U hU x hx hxs eta heta
  obtain ⟨q, hq, hcost⟩ := hE U hU x hx ((h.nonsingular_iff x).mp hxs)
    (c * eta) (mul_pos h.lower_pos heta)
  refine ⟨q, hq, ?_⟩
  rw [ENNReal.ofReal_mul h.lower_pos.le] at hcost
  exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr h.lower_pos).ne'
    ENNReal.ofReal_ne_top).mp ((h.internal_compare U (⟨x, hx⟩, ⟨_, hq⟩)).1.trans_lt hcost)

/-- SV-17.1: the same germ radii supplied for E apply to D after scaling the
path cap by C and the access budget by c. The chosen radii remain independent
of the tested path, as required in Lemma 12.10. -/
theorem boundedPathGermAccess_transfer {d : ℕ}
    {D E : ExtMetric (Space d)} {c C : ℝ} (h : MetricComparable D E c C)
    (hE : BoundedPathGermAccessInput E) : BoundedPathGermAccessInput D := by
  intro x hxs U W hU hxU hW hxW T eta heta
  obtain ⟨rho, r, hrho, hrr, hcl, hgerm⟩ := hE x ((h.nonsingular_iff x).mp hxs)
    U W hU hxU hW hxW (C * T) (c * eta) (mul_pos h.lower_pos heta)
  refine ⟨rho, r, hrho, hrr, hcl, ?_⟩
  intro P a b hP hfin hT hnear hfar
  have hEfin : E.len P a b < ∞ := (h.finiteLength_iff P a b).mp hfin
  have hC : 0 < C := h.lower_pos.trans_le h.constants_le
  have hECap : (E.len P a b).toReal ≤ C * T := by
    calc
      (E.len P a b).toReal ≤ (ENNReal.ofReal C * D.len P a b).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
          (h.length_compare P a b).2
      _ = C * (D.len P a b).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le]
      _ ≤ C * T := mul_le_mul_of_nonneg_left hT hC.le
  obtain ⟨s, hs, hmem, hcost⟩ := hgerm P a b ((h.isCurve_iff P a b).mp hP)
    hEfin hECap hnear hfar
  refine ⟨s, hs, hmem, ?_⟩
  rw [ENNReal.ofReal_mul h.lower_pos.le] at hcost
  exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr h.lower_pos).ne'
    ENNReal.ofReal_ne_top).mp
      ((h.internal_compare (U ∩ W) (⟨x, hxU, hxW⟩, ⟨P s, hmem⟩)).1.trans_lt hcost)

/-- SV-17.1: the transferred access and germ arguments give the exact
Proposition 12.11 reconstruction of the actual D-internal distance. -/
theorem intrinsic_eq_rationalEnvelope_of_comparable {d : ℕ}
    (D : LSCMetric (Space d)) (E : ExtMetric (Space d)) {c C : ℝ}
    (h : MetricComparable D.toExtMetric E c C)
    (hbounded : MetricBallsBoundedInput E) (hgerm : BoundedPathGermAccessInput E)
    (hdensity : LocalIntrinsicRationalDensityInput E)
    {U : Set (Space d)} (hU : IsOpen U) (z : U × U) :
    D.toExtMetric.internal U z = rationalEnvelope U (D.toExtMetric.internal U) z :=
  intrinsic_eq_rationalEnvelope D (h.metricBallsBounded_transfer hbounded)
    (h.boundedPathGermAccess_transfer hgerm) (h.localIntrinsicRationalDensity_transfer hdensity) hU z

end MetricComparable
namespace LSCMetric
variable {X : Type*} [TopologicalSpace X]

/-- Lower semicontinuity removes the endpoint from the left-side variation
bound. This is the no-jump argument needed for Euclidean path codes. -/
private theorem dist_le_left_open_variation (D : LSCMetric X) {P : ℝ → X}
    {a b x y : ℝ} (hP : ContinuousOn P (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hyx : y < x) :
    D (P y, P x) ≤ eVariationOn (D.toExtMetric.pt ∘ P) (Icc a b ∩ Ico y x) := by
  let V := eVariationOn (D.toExtMetric.pt ∘ P) (Icc a b ∩ Ico y x)
  haveI : NeBot (𝓝[Ico y x] x) := by
    rw [nhdsWithin_Ico_eq_nhdsLT hyx]
    infer_instance
  have hc := (hP x hx).mono (show Ico y x ⊆ Icc a b from fun r hr =>
    ⟨hy.1.trans hr.1, hr.2.le.trans hx.2⟩)
  apply (D.lowerSemicontinuous.isClosed_preimage V).mem_of_tendsto
    (tendsto_const_nhds.prodMk_nhds hc.tendsto)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact eVariationOn.edist_le (D.toExtMetric.pt ∘ P)
    ⟨hy, le_rfl, hyx⟩ ⟨⟨hy.1.trans hr.1, hr.2.le.trans hx.2⟩, hr⟩

/-- The symmetric right-side no-jump estimate. -/
private theorem dist_le_right_open_variation (D : LSCMetric X) {P : ℝ → X}
    {a b x y : ℝ} (hP : ContinuousOn P (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
    D (P y, P x) ≤ eVariationOn (D.toExtMetric.pt ∘ P) (Icc a b ∩ Ioc x y) := by
  let V := eVariationOn (D.toExtMetric.pt ∘ P) (Icc a b ∩ Ioc x y)
  haveI : NeBot (𝓝[Ioc x y] x) := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hxy]
    infer_instance
  have hc := (hP x hx).mono (show Ioc x y ⊆ Icc a b from fun r hr =>
    ⟨hx.1.trans hr.1.le, hr.2.trans hy.2⟩)
  apply (D.lowerSemicontinuous.isClosed_preimage V).mem_of_tendsto
    (tendsto_const_nhds.prodMk_nhds hc.tendsto)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact eVariationOn.edist_le (D.toExtMetric.pt ∘ P)
    ⟨hy, hxy, le_rfl⟩ ⟨⟨hx.1.trans hr.1.le, hr.2.trans hy.2⟩, hr⟩

/-- SV-17.1: every ambient-continuous finite-variation path is continuous for
its separating lsc metric, including at the two endpoints. No bounded-ball
assumption is required in this direction. -/
theorem continuousOn_of_finite_len (D : LSCMetric X) {P : ℝ → X} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) (hfin : D.toExtMetric.len P a b < ∞) :
    ContinuousOn (D.toExtMetric.pt ∘ P) (Icc a b) := by
  have hBV : BoundedVariationOn (D.toExtMetric.pt ∘ P) (Icc a b) := hfin.ne
  intro x hx
  apply tendsto_iff_edist_tendsto_0.mpr
  have hl := hBV.tendsto_eVariationOn_Ico_zero x
  have hr := hBV.tendsto_eVariationOn_Ioc_zero x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[Icc a b] x) (𝓝 0) from tendsto_const_nhds)
    (by simpa only [zero_add] using hl.add hr)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change D (P y, P x) ≤ _
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · exact (D.dist_le_left_open_variation hP hx hy hyx).trans le_self_add
  · rw [show D (P y, P y) = 0 from D.toExtMetric.self (P y)]
    exact bot_le
  · exact (D.dist_le_right_open_variation hP hx hy hxy).trans le_add_self

end LSCMetric
end PositiveQMetric

#print axioms PositiveQMetric.MetricComparable.length_compare
#print axioms PositiveQMetric.MetricComparable.weightedLength_compare
#print axioms PositiveQMetric.MetricComparable.internal_compare
#print axioms PositiveQMetric.MetricComparable.weightedDistOn_compare
#print axioms PositiveQMetric.MetricComparable.isCurve_iff
#print axioms PositiveQMetric.MetricComparable.finiteDist_iff
#print axioms PositiveQMetric.MetricComparable.finiteLength_iff
#print axioms PositiveQMetric.MetricComparable.nonsingular_iff
#print axioms PositiveQMetric.MetricComparable.rectifiable_iff
#print axioms PositiveQMetric.MetricComparable.metricBallsBounded_transfer
#print axioms PositiveQMetric.MetricComparable.localIntrinsicRationalDensity_transfer
#print axioms PositiveQMetric.MetricComparable.boundedPathGermAccess_transfer
#print axioms PositiveQMetric.MetricComparable.intrinsic_eq_rationalEnvelope_of_comparable
#print axioms PositiveQMetric.LSCMetric.continuousOn_of_finite_len
