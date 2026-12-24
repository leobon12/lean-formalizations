import ChargeContinuity.StatementCheckTopology
import NonposCharge.Defs.ABPath
import PositiveQMetric.Metric.Internal

/-!
# The crossing `T(D)` is positive and finite

* `shellCrossing_pos`: `T(D) > 0` for every separating lsc extended metric.
* `shellCrossing_lt_top`: `T(D) < ∞` if `D` is a length metric whose finite curves are Euclidean continuous, and one point of the ball `B(0,ρ)` has finite distance to one point of the ball `B(4ρe₁,ρ)`. The two points come from the two balls: at charge `≤ 0` fixed
  points can be at infinite distance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open scoped Distributions ENNReal

namespace ChargeContinuity.CanNo

variable {d : ℕ}

/-! ### The two sets -/

theorem cube_subset_ball {r : ℝ} (hr : 0 ≤ r) : cube d r ⊆ Metric.closedBall 0 (√d * r) := fun x hx => by
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  have h1 : ∑ i, ‖x i‖ ^ 2 ≤ d * r ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans (le_of_eq ?_)
    simp
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √(d * r ^ 2) := Real.sqrt_le_sqrt h1
    _ = √d * r := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

theorem isCompact_cube {r : ℝ} (hr : 0 ≤ r) : IsCompact (cube d r) :=
  (isCompact_closedBall 0 _).of_isClosed_subset (ST.isClosed_cube r) (cube_subset_ball hr)

theorem isCompact_frontier_cube {r : ℝ} (hr : 0 ≤ r) : IsCompact (frontier (cube d r)) :=
  (isCompact_cube hr).of_isClosed_subset isClosed_frontier (ST.isClosed_cube r).frontier_subset

theorem disjoint_shell [NeZero d] : Disjoint (cube d (rho d)) (frontier (cube d (2 * rho d))) := by
  have hr := ST.rho_pos (d := d)
  refine Set.disjoint_left.2 fun x hx hy => ?_
  obtain ⟨-, i, hi⟩ := (ST.mem_frontier_cube (by positivity) x).1 hy
  linarith [hx i]

/-! ### Positive, finite -/

/-- **`T(D) > 0`** for every separating lower semicontinuous extended metric. -/
theorem shellCrossing_pos [NeZero d] (D : LSCMetric (Space d)) : 0 < shellCrossing D := by
  have hr := ST.rho_pos (d := d)
  have hB := isCompact_frontier_cube (d := d) (r := 2 * rho d) (by positivity)
  change 0 < NonposCharge.setDist D (cube d (rho d)) (frontier (cube d (2 * rho d)))
  rcases (frontier (cube d (2 * rho d))).eq_empty_or_nonempty with h0 | h0
  · simp [NonposCharge.setDist, h0]
  obtain ⟨x, hx, y, hy, h⟩ := NonposCharge.exists_setDist_eq D.lowerSemicontinuous (isCompact_cube hr.le) hB ⟨0, fun i => by simp [hr.le]⟩ h0
  rw [h]
  exact pos_iff_ne_zero.2 fun h1 => disjoint_shell.ne_of_mem hx hy (D.2.1.2.1 x y h1)

/-- The centre `4ρe₁` of the outer ball. -/
def far (d : ℕ) [NeZero d] : Space d := EuclideanSpace.single 0 (4 * rho d)

theorem ball_subset_cube : Metric.closedBall (0 : Space d) (rho d) ⊆ cube d (rho d) := fun x hx i =>
  (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.1 hx)

theorem ball_far [NeZero d] {y : Space d} (hy : y ∈ Metric.closedBall (far d) (rho d)) : 3 * rho d ≤ |y 0| := by
  have h1 : |y 0 - 4 * rho d| ≤ rho d := by
    have h2 := (PiLp.norm_apply_le (y - far d) 0).trans (mem_closedBall_iff_norm.1 hy)
    simpa [far] using h2
  linarith [(abs_le.1 h1).1, le_abs_self (y 0)]

theorem disjoint_balls [NeZero d] : Disjoint (Metric.closedBall (0 : Space d) (rho d)) (Metric.closedBall (far d) (rho d)) :=
  Set.disjoint_left.2 fun x hx hy => by linarith [ball_subset_cube hx 0, ball_far hy, ST.rho_pos (d := d)]

/-- A connected set which meets a closed set and its complement meets the boundary. -/
theorem meets_frontier {X : Type*} [TopologicalSpace X] {S C : Set X} (hC : IsClosed C) (hS : IsPreconnected S) (h1 : (S ∩ C).Nonempty) (h2 : (S ∩ Cᶜ).Nonempty) : (S ∩ frontier C).Nonempty := by
  by_contra h
  have h3 : ∀ x ∈ S, x ∈ C → x ∈ interior C := fun x hx hxC => by
    by_contra h4
    exact h ⟨x, hx, by rw [hC.frontier_eq]; exact ⟨hxC, h4⟩⟩
  obtain ⟨x, hx, hxC⟩ := h1
  obtain ⟨y, -, h5, h6⟩ := hS (interior C) Cᶜ isOpen_interior hC.isOpen_compl (fun z hz => (em (z ∈ C)).imp (h3 z hz) id) ⟨x, hx, h3 x hx hxC⟩ h2
  exact h6 (interior_subset h5)

/-- **`T(D) < ∞`** if one point of `B(0,ρ)` has finite distance to one point of `B(4ρe₁,ρ)`: a curve of finite length between them is Euclidean continuous and meets `∂C_{2ρ}`. -/
theorem shellCrossing_lt_top [NeZero d] (D : LSCMetric (Space d)) (hL : D.toExtMetric.IsLength)
    (hc : ∀ (γ : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve γ a b → D.toExtMetric.len γ a b ≠ ∞ → ContinuousOn γ (Icc a b))
    (h : ∃ x ∈ Metric.closedBall (0 : Space d) (rho d), ∃ y ∈ Metric.closedBall (far d) (rho d), D (x, y) < ∞) : shellCrossing D < ∞ := by
  have hr := ST.rho_pos (d := d)
  obtain ⟨x, hx, y, hy, h⟩ := h
  have h1 : D.toExtMetric.internal univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩) < ∞ := by rw [D.toExtMetric.internal_univ hL]; exact h
  rw [D.toExtMetric.internal_eq_iInf_len] at h1
  simp only [iInf_lt_iff] at h1
  obtain ⟨γ, a, b, hγ, -, ha, hb, hlen⟩ := h1
  have hcont := hc γ a b hγ hlen.ne
  obtain ⟨z, ⟨s, hs, rfl⟩, hz⟩ : (γ '' Icc a b ∩ frontier (cube d (2 * rho d))).Nonempty := by
    refine meets_frontier (ST.isClosed_cube _) (isPreconnected_Icc.image γ hcont) ⟨x, ⟨a, left_mem_Icc.2 hγ.1, ha⟩, fun i => ?_⟩ ⟨y, ⟨b, right_mem_Icc.2 hγ.1, hb⟩, fun h2 => ?_⟩
    · linarith [ball_subset_cube hx i]
    · linarith [h2 0, ball_far hy]
  calc shellCrossing D ≤ D (x, γ s) := (iInf₂_le x (ball_subset_cube hx)).trans (iInf₂_le _ hz)
    _ = D.toExtMetric (γ a, γ s) := by rw [ha]; rfl
    _ ≤ D.toExtMetric.len γ a s := D.toExtMetric.le_len γ hs.1
    _ ≤ D.toExtMetric.len γ a b := by rw [← D.toExtMetric.len_add γ hs.1 hs.2]; exact le_self_add
    _ < ∞ := hlen

end ChargeContinuity.CanNo
