import PositiveQMetric.S15.Inputs
import PositiveQMetric.S15.Geodesic
import PositiveQMetric.S13.Geodesics
import PositiveQMetric.S13.CanonicalProfile
import PositiveQMetric.Appendix.A12
import PositiveQMetric.S15.LocalLengths
import PositiveQMetric.S11.B_Inputs

/-!
# Discharging S15 inputs by landed predecessors

* `geodesicExistenceInput_of_length`: the geodesic-existence input of SV-15.2
  (Proposition 12.7) follows from the landed SV-13.10 theorem
  `S13.exists_unit_geodesic` once the metric is a length metric with bounded
  metric balls and the rational distance is positive and finite.
* `rawProfileRatioInput_of_canonical`: the raw profile ratio (13.2) used in
  SV-15.13–SV-15.14 is exactly the landed SV-13.3 theorem
  `S13.canonicalProfile_ratio_bound` (conditional there on Theorem 11.1's
  `Assembly.UniformEstimates` and the §12 normalizer input
  `CanonicalProfileLimitInput`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- SV-15.2's geodesic-existence input from SV-13.10. -/
theorem geodesicExistenceInput_of_length {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    (μ : Measure Z) (D : Z → LSCMetric (Space d)) (p q : Space d) (L : Z → ℝ≥0)
    (h : ∀ᵐ z ∂μ, (D z).toExtMetric.IsLength ∧ MetricBallsBoundedInput (D z).toExtMetric ∧
      0 < L z ∧ (D z).toExtMetric (p, q) = L z) :
    GeodesicExistenceInput μ (fun z => (D z).toExtMetric) p q L := by
  filter_upwards [h] with z ⟨hL, hb, hpos, hpq⟩
  have hfin : (D z) (p, q) < ⊤ := by
    change (D z).toExtMetric (p, q) < ⊤
    rw [hpq]; exact ENNReal.coe_lt_top
  obtain ⟨γ, hγ0, hγ1, hγc, hγs⟩ := S13.exists_unit_geodesic (D z) hL hb hfin
  have hLt : ((D z) (p, q)).toReal = (L z : ℝ) := by
    change ((D z).toExtMetric (p, q)).toReal = _
    rw [hpq]; rfl
  rw [hLt] at hγ1 hγc hγs
  have hmaps : ∀ s : unitInterval, (L z : ℝ) * s ∈ Icc (0 : ℝ) (L z) := fun s =>
    ⟨mul_nonneg (L z).coe_nonneg s.2.1, mul_le_of_le_one_right (L z).coe_nonneg s.2.2⟩
  let P : C(unitInterval, Space d) :=
    ⟨fun s => γ ((L z : ℝ) * s), hγc.comp_continuous (by fun_prop) hmaps⟩
  refine ⟨P, hpos, ?_, ?_, fun s t => ?_⟩
  · change γ ((L z : ℝ) * ((0 : unitInterval) : ℝ)) = p
    simpa using hγ0
  · change γ ((L z : ℝ) * ((1 : unitInterval) : ℝ)) = q
    simpa using hγ1
  · change (D z) (γ ((L z : ℝ) * s), γ ((L z : ℝ) * t)) = _
    rw [hγs _ (hmaps s) _ (hmaps t), ← mul_sub, abs_mul, abs_of_nonneg (L z).coe_nonneg,
      ENNReal.ofReal_mul (L z).coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- (13.2) from SV-13.3. -/
theorem rawProfileRatioInput_of_canonical (p : Assembly.Parameters)
    (hU : Assembly.UniformEstimates p) (c : ℝ → ℝ)
    (hc : S13.CanonicalProfileLimitInput p c) :
    RawProfileRatioInput c p.ξ.1 (Assembly.Q p) :=
  S13.canonicalProfile_ratio_bound p hU c hc


/-- SV-15.3's buffered-intrinsic measurability input from the landed Lemma A.2
(`lemmaA2_euclidean_bounded_open_measurable`): for a metric code space with
jointly lower semicontinuous evaluation (Lemma A.4 epigraph codes), the actual
internal distances in rational polycubes are measurable. -/
theorem bufferedIntrinsicMeasurability_of_lsc {d : ℕ} {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (D : Z → ExtMetric (Space d))
    (hD : LowerSemicontinuous (fun p : Z × (Space d × Space d) => D p.1 (p.2.1, p.2.2))) :
    BufferedIntrinsicMeasurabilityInput D := by
  intro V p q
  let m : Z → EMetricSpace (Space d) := fun z => (inferInstance : EMetricSpace (D z).Space)
  have hm : LowerSemicontinuous (fun w : Z × (Space d × Space d) =>
      Appendix.testedDistance (m w.1) w.2.1 w.2.2) := hD
  have hb : Bornology.IsBounded V.openSet :=
    V.isCompact_closure.isBounded.subset subset_closure
  have hA := Appendix.lemmaA2_euclidean_bounded_open_measurable (d := d) m hm V.isOpen hb
  have hcomp := hA.comp (measurable_id.prodMk (measurable_const (a :=
    ((HigherDimLFPP.ratPt p : Space d), (HigherDimLFPP.ratPt q : Space d)))))
  convert hcomp using 1
  funext z
  change LQGMetric.MetricGeometry.internalEDist _ _ _ =
    Appendix.testedInternalDistance (m z) V.openSet _ _
  unfold Appendix.testedInternalDistance
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨y, hy, rfl⟩


/-- S11's bounded-ball clause from S12's (finite radii). -/
theorem b_boundedBallsInput_of_metricBalls {d : ℕ} (D : ExtMetric (Space d))
    (hb : MetricBallsBoundedInput D) : S11.B_BoundedBallsInput D :=
  fun x R _ => hb x (ENNReal.ofReal R) ENNReal.ofReal_lt_top

/-- S11's finite-pair geodesic clause (SV-11.14) from the landed SV-13.10
theorem `S13.exists_unit_geodesic`: length metric plus bounded metric balls. -/
theorem b_geodesicInput_of_length {d : ℕ} (D : LSCMetric (Space d))
    (hL : D.toExtMetric.IsLength) (hb : MetricBallsBoundedInput D.toExtMetric) :
    S11.B_GeodesicInput D.toExtMetric := by
  intro x y hfin
  obtain ⟨γ, hγ0, hγ1, hγc, hγs⟩ := S13.exists_unit_geodesic D hL hb hfin
  set L := ((D : Space d × Space d → ℝ≥0∞) (x, y)).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLeq : ENNReal.ofReal L = D.toExtMetric (x, y) := ENNReal.ofReal_toReal hfin.ne
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, L * s ∈ Icc (0 : ℝ) L := fun s hs =>
    ⟨mul_nonneg hL0 hs.1, mul_le_of_le_one_right hL0 hs.2⟩
  have hspeed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      D.toExtMetric (γ (L * s), γ (L * t)) = D.toExtMetric (x, y) * ENNReal.ofReal |s - t| := by
    intro s hs t ht
    have h := hγs _ (hmaps s hs) _ (hmaps t ht)
    change D.toExtMetric (γ (L * s), γ (L * t)) = _ at h
    rw [h, ← mul_sub, abs_mul, abs_of_nonneg hL0, ENNReal.ofReal_mul hL0, hLeq]
  have hspeed' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edist (D.toExtMetric.pt (γ (L * s))) (D.toExtMetric.pt (γ (L * t))) =
        ((D.toExtMetric (x, y)).toNNReal : ℝ≥0∞) * ENNReal.ofReal |s - t| := by
    intro s hs t ht
    rw [ENNReal.coe_toNNReal hfin.ne]
    exact hspeed s hs t ht
  refine ⟨fun s => γ (L * s), ⟨zero_le_one, ?_⟩, by simpa using hγ0, by simpa using hγ1, ?_,
    hspeed⟩
  · have hlip : LipschitzOnWith (D.toExtMetric (x, y)).toNNReal
        (D.toExtMetric.pt ∘ fun s => γ (L * s)) (Icc 0 1) := by
      intro s hs t ht
      rw [Function.comp_apply, Function.comp_apply, hspeed' s hs t ht, edist_dist, Real.dist_eq]
    exact hlip.continuousOn
  · have h := variation_subinterval_of_constant_speed (P := D.toExtMetric.pt ∘ fun s => γ (L * s))
      (a := 0) (b := 1) (s := 0) (t := 1) _ hspeed' le_rfl zero_le_one le_rfl
    rw [ExtMetric.len, LQGMetric.MetricGeometry.curveLength, h, sub_zero, ENNReal.ofReal_one,
      mul_one, ENNReal.coe_toNNReal hfin.ne]

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.geodesicExistenceInput_of_length
#print axioms PositiveQMetric.S15.rawProfileRatioInput_of_canonical
#print axioms PositiveQMetric.S15.bufferedIntrinsicMeasurability_of_lsc
#print axioms PositiveQMetric.S15.b_geodesicInput_of_length
