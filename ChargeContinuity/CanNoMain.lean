import ChargeContinuity.CanNoHigher
import ChargeContinuity.CanNoPlaneMain

/-!
# The canonical metrics normalized by (N) exist (paper, Section 9.2)

`exists_canonical_normalized` is the theorem of the same name in `Proofs.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open scoped Distributions ENNReal

namespace ChargeContinuity.CanNo

/-! ### All parameters -/

/-- **The canonical metrics normalized by (N) exist**, for every `d ≥ 2` and all `ψ > 0`. -/
theorem exists_canonical_normalized {d : ℕ} (hd : 2 ≤ d) :
    ∃ (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ) ∧ IsNormalized (D ψ) := by
  have key : ∀ ψ : ℝ, ∃ (q : ℝ) (D : Distr d → LSCMetric (Space d)), 0 < ψ → IsCanonicalMetric ψ d q D ∧ IsNormalized D := fun ψ => by
    by_cases hψ : 0 < ψ
    · rcases hd.eq_or_lt with rfl | hd
      · obtain ⟨q, D, h⟩ := exists_normalized_plane hψ; exact ⟨q, D, fun _ => h⟩
      · obtain ⟨q, D, h⟩ := exists_normalized_higher hd hψ; exact ⟨q, D, fun _ => h⟩
    · exact ⟨0, fun _ => ST.euclid d, fun h => absurd h hψ⟩
  choose q D h using key
  exact ⟨q, D, h⟩

end ChargeContinuity.CanNo
