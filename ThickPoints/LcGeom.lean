import NonposCharge.Proofs.S04AcoBase

/-!
# L3a: the event of one edge, seen in the unit domain (deterministic)
-/

set_option autoImplicit false
open Set
open PositiveQMetric NonposCharge HigherDimLFPP
open scoped ENNReal

namespace ThickPoints.Lc

variable {d : ℕ}

/-- For `r > 0`, `b ≥ 0` and `V₀` convex: `D_φ(z + r u, z + r v; z + r V₀) > r b` if and only if `D_{φ(z + r ·)}(u, v; V₀) > b`. -/
theorem lt_edge_iff (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) (z : Space d) {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) {V₀ : Set (Space d)}
    (hc : Convex ℝ V₀) {u v : Space d} (hu : u ∈ V₀) (hv : v ∈ V₀) :
    ENNReal.ofReal (r * b) < weightedDistanceIn ξ φ ((fun w => z + r • w) '' V₀) (z + r • u) (z + r • v) ↔
      b < lfppDistOn ξ (fun x => φ (z + r • x)) V₀ u v := by
  have h : weightedDistanceIn ξ φ ((fun w => z + r • w) '' V₀) (z + r • u) (z + r • v) =
      ENNReal.ofReal r * weightedDistanceIn ξ (fun x => φ (z + r • x)) V₀ u v :=
    Proofs.weightedDistanceIn_sim ξ hφ (LinearIsometryEquiv.refl ℝ (Space d)) z hr V₀ u v
  have hc' : Continuous fun x => φ (z + r • x) := hφ.comp (continuous_const.add (continuous_id.const_smul r))
  rw [h, weightedDistanceIn_eq_ofReal ξ hc' (PcwJoined.of_convex hc hu hv), ← ENNReal.ofReal_mul hr.le,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hr.le hb)]
  exact ⟨fun h => lt_of_mul_lt_mul_left h hr.le, fun h => mul_lt_mul_of_pos_left h hr⟩

end ThickPoints.Lc
