import StrongConfluence.StatementGeodesic
import AllChargeCovariance.PlaneConjStrong
import SupercriticalConformalCovariance.Domain.Sample
import SupercriticalLQGUniqueness.B2.PfeWeyl.AnnularJoining
import SupercriticalLQGUniqueness.B2.Strong.WeakOfStrong
import SupercriticalLQGUniqueness.Uniqueness.Geodesics.ClosedBalls.AroundFinite
/-!
# (M1) for `d = 2`: the finite points of a strong LQG metric form exactly one component

Every annulus with centre in a dense sequence and radii `1/(n+1) < 2/(n+1)` contains a loop of finite length, and any two disjoint closed balls have finite distance. A finite path which leaves the outer disc crosses the loop, so it can be
joined to the path between two small balls.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology SupercriticalLQGUniqueness
open LQGMetric (DistC IsGFFPlusCont)
open scoped ENNReal
namespace StrongConfluence.Lm2
def ann (c : ℂ) (n : ℕ) : EuclideanAnnulus := ⟨(c, 1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1)), by positivity, by
  show 1 / ((n : ℝ) + 1) < 2 / ((n : ℝ) + 1); gcongr; norm_num⟩

/-- finite point outside, point inside, exit point: joined through the loop -/
theorem join {E : LSCMetric} (hc : Continuous (SupercriticalConformalCovariance.Domain.forget E)) (hL : E.IsLengthSpace) (A : EuclideanAnnulus)
    (hA : aroundDist E A < ⊤) {x x' u v : ℂ} (hx : x ∈ Metric.closedBall A.center A.innerRadius) (hx' : x' ∉ Metric.ball A.center A.outerRadius)
    (hu : u ∈ Metric.closedBall A.center A.innerRadius) (hv : v ∉ Metric.ball A.center A.outerRadius) (h1 : E (x', x) < ∞) (h2 : E (u, v) < ∞) : E (x', v) < ∞ := by
  obtain ⟨P, a, b, hP, hPa, hPb, hPl⟩ := hL x' x h1 1 one_pos
  obtain ⟨Q, c, d, hQ, hQc, hQd, hQl⟩ := hL u v h2 1 one_pos
  obtain ⟨π, s, t, hπ, -, hsep, hπl⟩ := Uniqueness.Geodesics.ClosedBalls.aroundDist_exists_finite_trace E A hA
  have := B2.PfeWeyl.annular_join_bound E hc A hP hQ hπ hsep (hPa ▸ hx') (hPb ▸ hx) (hQc ▸ hu) (hQd ▸ hv)
  rw [hPa, hQd] at this
  exact this.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hPl.trans_lt (ENNReal.add_lt_top.2 ⟨h1, ENNReal.ofReal_lt_top⟩), hπl⟩,
    hQl.trans_lt (ENNReal.add_lt_top.2 ⟨h2, ENNReal.ofReal_lt_top⟩)⟩)

theorem comm' (E : LSCMetric) (x y : ℂ) : E (x, y) = E (y, x) := (PositiveQMetric.LSCMetric.ofPlanar E).toExtMetric.comm x y
theorem tri (E : LSCMetric) (x y z : ℂ) : E (x, z) ≤ E (x, y) + E (y, z) := (PositiveQMetric.LSCMetric.ofPlanar E).toExtMetric.triangle x y z

/-- one realization -/
theorem finite_of_loops {E : LSCMetric} (hc : Continuous (SupercriticalConformalCovariance.Domain.forget E)) (hL : E.IsLengthSpace)
    (hA : ∀ i n : ℕ, aroundDist E (ann (TopologicalSpace.denseSeq ℂ i) n) < ⊤)
    (hB : ∀ i j n : ℕ, Disjoint (Metric.closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1))) (Metric.closedBall (TopologicalSpace.denseSeq ℂ j) (1 / ((n : ℝ) + 1))) →
      ∃ u ∈ Metric.closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)), ∃ v ∈ Metric.closedBall (TopologicalSpace.denseSeq ℂ j) (1 / ((n : ℝ) + 1)), E (u, v) < ∞)
    {x y : ℂ} (hx : ∃ x', x' ≠ x ∧ E (x, x') < ∞) (hy : ∃ y', y' ≠ y ∧ E (y, y') < ∞) : E (x, y) < ∞ := by
  rcases eq_or_ne x y with rfl | hxy
  · obtain ⟨x', -, h⟩ := hx
    exact (tri E x x' x).trans_lt (ENNReal.add_lt_top.2 ⟨h, comm' E x x' ▸ h⟩)
  obtain ⟨x', hx', hxf⟩ := hx
  obtain ⟨y', hy', hyf⟩ := hy
  have hm : 0 < min (min (dist x x') (dist y y')) (dist x y) / 6 := by
    have := dist_pos.2 hx'.symm; have := dist_pos.2 hy'.symm; have := dist_pos.2 hxy; positivity
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
  set r : ℝ := 1 / ((n : ℝ) + 1) with hr
  have hr0 : 0 < r := by positivity
  have h2r : 2 / ((n : ℝ) + 1) = 2 * r := by rw [hr]; ring
  have a1 : 6 * r < dist x x' := by have := (min_le_left (min (dist x x') (dist y y')) (dist x y)).trans (min_le_left _ _); linarith
  have a2 : 6 * r < dist y y' := by have := (min_le_left (min (dist x x') (dist y y')) (dist x y)).trans (min_le_right _ _); linarith
  have a3 : 6 * r < dist x y := by have := min_le_right (min (dist x x') (dist y y')) (dist x y); linarith
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt x hr0
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt y hr0
  set p := TopologicalSpace.denseSeq ℂ i
  set q := TopologicalSpace.denseSeq ℂ j
  have hdis : Disjoint (Metric.closedBall p r) (Metric.closedBall q r) := by
    refine Metric.closedBall_disjoint_closedBall ?_
    have := dist_triangle4 x p q y; rw [dist_comm q y] at this; linarith
  obtain ⟨u, hu, v, hv, huv⟩ := hB i j n hdis
  have hup : dist u p ≤ r := hu
  have hvq : dist v q ≤ r := hv
  have b1 : E (x', v) < ∞ := by
    refine join hc hL (ann p n) (hA i n) (x := x) (u := u) hi.le ?_ hu ?_ (comm' E x x' ▸ hxf) huv
    · change ¬ dist x' p < 2 / ((n : ℝ) + 1)
      rw [h2r, not_lt]; have := dist_triangle x p x'; rw [dist_comm p x'] at this; linarith
    · change ¬ dist v p < 2 / ((n : ℝ) + 1)
      rw [h2r, not_lt]
      have := dist_triangle4 x p v y; have h' := dist_triangle v q y; rw [dist_comm q y] at h'; rw [dist_comm p v] at this; linarith
  have b2 : E (y', u) < ∞ := by
    refine join hc hL (ann q n) (hA j n) (x := y) (u := v) hj.le ?_ hv ?_ (comm' E y y' ▸ hyf) (comm' E u v ▸ huv)
    · change ¬ dist y' q < 2 / ((n : ℝ) + 1)
      rw [h2r, not_lt]; have := dist_triangle y q y'; rw [dist_comm q y'] at this; linarith
    · change ¬ dist u q < 2 / ((n : ℝ) + 1)
      rw [h2r, not_lt]
      have := dist_triangle4 y q u x; have h' := dist_triangle u p x; rw [dist_comm p x] at h'; rw [dist_comm q u, dist_comm y x] at this; linarith
  have c1 : E (x, v) < ∞ := (tri E x x' v).trans_lt (ENNReal.add_lt_top.2 ⟨hxf, b1⟩)
  have c2 : E (u, y) < ∞ := (tri E u y' y).trans_lt (ENNReal.add_lt_top.2 ⟨comm' E y' u ▸ b2, comm' E y y' ▸ hyf⟩)
  have c3 : E (v, y) < ∞ := (tri E v u y).trans_lt (ENNReal.add_lt_top.2 ⟨comm' E u v ▸ huv, c2⟩)
  exact (tri E x v y).trans_lt (ENNReal.add_lt_top.2 ⟨c1, c3⟩)

/-- (M1) for `d = 2`: almost surely the finite points form exactly one component. -/
theorem ae_oneFiniteComponent_plane {ξ : Set.Ioi (0 : ℝ)} {Q : ℝ} {D : DistC → LSCMetric} (hD : IsStrongLQGMetric ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC) (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, OneFiniteComponent (PositiveQMetric.LSCMetric.ofPlanar (D (h ω))).toExtMetric := by
  have hB : ∀ᵐ ω ∂P, ∀ i j n : ℕ, Disjoint (Metric.closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1))) (Metric.closedBall (TopologicalSpace.denseSeq ℂ j) (1 / ((n : ℝ) + 1))) →
      ∃ u ∈ Metric.closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)), ∃ v ∈ Metric.closedBall (TopologicalSpace.denseSeq ℂ j) (1 / ((n : ℝ) + 1)), D (h ω) (u, v) < ∞ := by
    simp only [ae_all_iff]
    intro i j n hd
    have hr : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hnt : ∀ z : ℂ, (Metric.closedBall z (1 / ((n : ℝ) + 1))).Nontrivial := fun z =>
      ⟨z, Metric.mem_closedBall_self hr.le, z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le], fun he => by
        have := left_eq_add.1 he; rw [Complex.ofReal_eq_zero] at this; exact hr.ne' this⟩
    filter_upwards [hD.2.2.2.2.2 P h hh ⊤ (by simpa using isConnected_univ) _ _ (isCompact_closedBall _ _) (isCompact_closedBall _ _)
      ((convex_closedBall _ _).isConnected ⟨_, Metric.mem_closedBall_self hr.le⟩) ((convex_closedBall _ _).isConnected ⟨_, Metric.mem_closedBall_self hr.le⟩)
      (hnt _) (hnt _) (subset_univ _) (subset_univ _) hd] with ω hω
    unfold LSCMetric.internalSetDist at hω
    simp only [iInf_lt_iff] at hω
    obtain ⟨u, hu, v, hv, huv⟩ := hω
    refine ⟨u, hu, v, hv, lt_of_le_of_lt ?_ huv⟩
    rw [LSCMetric.internal_eq_internalEDist]
    exact LQGMetric.MetricGeometry.edist_le_internalEDist _ ((D (h ω)).pt u) ((D (h ω)).pt v)
  filter_upwards [SupercriticalConformalCovariance.Domain.ae_sample_of_isGFFPlusCont hD P h hh, hB,
    ae_all_iff.2 fun i => ae_all_iff.2 fun n => B2.Strong.ae_aroundDist_lt_top hD P h hh (ann (TopologicalSpace.denseSeq ℂ i) n),
    AllChargeCovariance.Plane.ae_exists_pos_finite hD P h hh] with ω h1 h2 h3 h4
  refine ⟨?_, fun x hx y hy => finite_of_loops h1.1 h1.2.1 h3 h2 hx hy⟩
  obtain ⟨x, y, h5, h6⟩ := h4
  exact ⟨x, y, fun he => h5 (he ▸ (D (h ω)).isExtMetric.1 _), h6.lt_top⟩
end StrongConfluence.Lm2
