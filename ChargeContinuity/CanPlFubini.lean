import ChargeContinuity.StatementCheckAssignment
import PositiveQMetric.S17.B2_22

/-!
# Definition 1.1, part 3: from fixed points to almost all points

* `measurable_intDist`: for a bounded open `U`, `(D, x, y) ↦ D(x,y;U)` is a Borel function on metrics × points.
* `ae_ae_finite`: if `D_ω(x,y;U) < ∞` almost surely for all fixed `x ≠ y` in a bounded open `U`, then almost surely it is finite for Lebesgue almost all `x ∈ B₁`, `y ∈ B₂`; `B₁`, `B₂` are disjoint subsets of `U`.
* `exists_bounded_connected`: two closed balls in a connected open set lie in a bounded connected open subset.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance
open scoped ENNReal

namespace ChargeContinuity.CanPl

variable {d : ℕ}

theorem secondCountable_metrics : SecondCountableTopology (LSCMetric (Space d)) := LSCMetric.isEmbedding_toEpigraph.secondCountableTopology

/-- `D(x,y;U)` is a Borel function of the metric and the two points, `U` open and bounded. -/
theorem measurable_intDist {U : Set (Space d)} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    Measurable fun p : LSCMetric (Space d) × (Space d × Space d) => AllChargeCovariance.intDist p.1.toExtMetric U p.2.1 p.2.2 := by
  have := secondCountable_metrics (d := d)
  have h := Appendix.lemmaA2_euclidean_bounded_open_measurable (S := LSCMetric (Space d)) (fun D => (inferInstance : EMetricSpace D.toExtMetric.Space))
    S17.lowerSemicontinuous_lscMetric_eval hU hb
  convert h using 2 with p
  have e : (p.1.toExtMetric.pt '' U : Set p.1.toExtMetric.Space) = U := image_id U
  unfold AllChargeCovariance.intDist
  rw [e]; rfl

theorem ae_ae_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {M : Ω → LSCMetric (Space d)} (hM : Measurable M) {U : Set (Space d)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ᵐ ω ∂P, AllChargeCovariance.intDist (M ω).toExtMetric U x y < ∞) {A B : Set (Space d)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hAB : Disjoint A B) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂((volume : Measure (Space d)).restrict A).prod ((volume : Measure (Space d)).restrict B), AllChargeCovariance.intDist (M ω).toExtMetric U p.1 p.2 < ∞ := by
  have hm : MeasurableSet {q : Ω × (Space d × Space d) | AllChargeCovariance.intDist (M q.1).toExtMetric U q.2.1 q.2.2 < ∞} :=
    ((measurable_intDist hU hb).comp ((hM.comp measurable_fst).prodMk measurable_snd)) measurableSet_Iio
  refine (Measure.ae_ae_comm hm).2 ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_iff' (hA.prod hB)).2 (Eventually.of_forall fun p hp => ?_)
  exact h p.1 (hAU hp.1) p.2 (hBU hp.2) fun e => hAB.le_bot ⟨hp.1, e ▸ hp.2⟩

theorem intDist_anti (M : ExtMetric (Space d)) {S T : Set (Space d)} (h : S ⊆ T) (x y : Space d) : AllChargeCovariance.intDist M T x y ≤ AllChargeCovariance.intDist M S x y :=
  LQGMetric.MetricGeometry.internalEDist_anti (image_mono h) _ _

theorem exists_ball_nhd {U : Set (Space d)} (hU : IsOpen U) {z : Space d} {r : ℝ} (hr : 0 < r) (h : Metric.closedBall z r ⊆ U) :
    ∃ W : Set (Space d), IsOpen W ∧ IsConnected W ∧ Bornology.IsBounded W ∧ Metric.closedBall z r ⊆ W ∧ W ⊆ U := by
  obtain ⟨δ, hδ, hs⟩ := (isCompact_closedBall z r).exists_thickening_subset_open hU h
  rw [thickening_closedBall hδ hr.le] at hs
  exact ⟨_, Metric.isOpen_ball, (convex_ball _ _).isConnected ⟨z, Metric.mem_ball_self (by linarith)⟩, Metric.isBounded_ball, Metric.closedBall_subset_ball (by linarith), hs⟩

/-- Two closed balls in a connected open set lie in a bounded connected open subset. -/
theorem exists_bounded_connected {U : Opens (Space d)} {z₁ z₂ : Space d} {r₁ r₂ : ℝ} (h : BallPair U z₁ z₂ r₁ r₂) :
    ∃ V : Set (Space d), IsOpen V ∧ IsConnected V ∧ Bornology.IsBounded V ∧ V ⊆ U ∧ Metric.closedBall z₁ r₁ ⊆ V ∧ Metric.closedBall z₂ r₂ ⊆ V := by
  have m₁ : z₁ ∈ Metric.closedBall z₁ r₁ := Metric.mem_closedBall_self h.pos₁.le
  have m₂ : z₂ ∈ Metric.closedBall z₂ r₂ := Metric.mem_closedBall_self h.pos₂.le
  obtain ⟨W₁, o₁, c₁, b₁, s₁, t₁⟩ := exists_ball_nhd U.isOpen h.pos₁ h.subset₁
  obtain ⟨W₂, o₂, c₂, b₂, s₂, t₂⟩ := exists_ball_nhd U.isOpen h.pos₂ h.subset₂
  obtain ⟨γ, hγ⟩ := (U.isOpen.isConnected_iff_isPathConnected.1 h.connected).joinedIn z₁ (h.subset₁ m₁) z₂ (h.subset₂ m₂)
  -- a bounded connected open neighbourhood of the path
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨δ, hδ, hs⟩ := hK.exists_thickening_subset_open U.isOpen (range_subset_iff.2 hγ)
  have hT : IsConnected (Metric.thickening δ (range γ)) := by
    have hpre : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    refine ⟨⟨z₁, Metric.self_subset_thickening hδ _ ⟨0, γ.source⟩⟩, ?_⟩
    rw [Metric.thickening_eq_biUnion_ball]
    refine isPreconnected_of_forall z₁ fun y hy => ?_
    obtain ⟨u, hu, hy⟩ := mem_iUnion₂.1 hy
    refine ⟨range γ ∪ Metric.ball u δ, union_subset (fun v hv => mem_iUnion₂.2 ⟨v, hv, Metric.mem_ball_self hδ⟩) (fun v hv => mem_iUnion₂.2 ⟨u, hu, hv⟩), Or.inl ⟨0, γ.source⟩, Or.inr hy, ?_⟩
    exact hpre.union u hu (Metric.mem_ball_self hδ) (convex_ball u δ).isPreconnected
  have n₁ : z₁ ∈ Metric.thickening δ (range γ) := Metric.self_subset_thickening hδ _ ⟨0, γ.source⟩
  have n₂ : z₂ ∈ Metric.thickening δ (range γ) := Metric.self_subset_thickening hδ _ ⟨1, γ.target⟩
  refine ⟨Metric.thickening δ (range γ) ∪ W₁ ∪ W₂, (Metric.isOpen_thickening.union o₁).union o₂, ?_, (hK.isBounded.thickening.union b₁).union b₂, union_subset (union_subset hs t₁) t₂,
    fun x hx => Or.inl (Or.inr (s₁ hx)), fun x hx => Or.inr (s₂ hx)⟩
  exact (hT.union ⟨z₁, n₁, s₁ m₁⟩ c₁).union ⟨z₂, Or.inl n₂, s₂ m₂⟩ c₂

end ChargeContinuity.CanPl
