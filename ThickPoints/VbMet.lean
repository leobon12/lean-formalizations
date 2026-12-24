import ThickPoints.StatementDefs
import AlmostSureLFPP.ExpMain
import AllChargeCovariance.StatementCheckMetric
import StrongConfluence.StatementCheckCanonical
import StrongConfluence.PlaneCanonical
import StrongConfluence.PlaneTransport
import StrongConfluence.PlaneCoord
import StrongConfluence.NrmDefs
import SupercriticalLQGUniqueness.Frozen.ExistsUnique_isLFPPExponent
import SupercriticalLQGUniqueness.Frozen.Exists_strongLQGMetric_lfppLimit

/-!
# Step S6, part 1: the exponential metric at every `ξ > 0`, for every `d ≥ 2`

`AlmostSureLFPP.Exp.IsLibCharge d ξ q`: `q` is the charge at `ξ` (for `d = 2` the planar exponent).

* `exists_charge`: there is one, for every `d ≥ 2`, `ξ > 0`.
* `exists_metric`: at this charge there is a metric assignment with (M1), (M2), (M3) (`StrongConfluence.IsExponentialMetric`), for some pin.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence StrongConfluence.Plane
open AlmostSureLFPP.Exp (IsLibCharge)

namespace ThickPoints.Vb

variable {d : ℕ}

theorem exists_charge (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) : ∃ q : ℝ, IsLibCharge d ξ q := by
  rcases hd.eq_or_lt with rfl | hd
  · obtain ⟨Q, hQ, -⟩ := SupercriticalLQGUniqueness.existsUnique_isLFPPExponent ⟨ξ, hξ⟩
    exact ⟨Q, hξ, .inr ⟨rfl, hQ⟩⟩
  · exact ⟨_, hξ, .inl ⟨hd, standardNoiseKernel d, rfl⟩⟩

theorem two_le {ξ q : ℝ} (hq : IsLibCharge d ξ q) : 2 ≤ d := by
  obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := hq <;> omega

theorem exists_metric {ξ q : ℝ} (hq : IsLibCharge d ξ q) : ∃ (ρ : PinDensity (Space d)) (D : Distribution d → LSCMetric (Space d)), IsExponentialMetric ξ q ρ D := by
  obtain ⟨hξ, ⟨hd, K, rfl⟩ | ⟨rfl, hQ⟩⟩ := hq
  · obtain ⟨D, hD⟩ := ST.exists_isStrongMetric hd K hξ
    exact ⟨Nrm.rho0 d, D, Can.isExponentialMetric hd K hξ hD _⟩
  · obtain ⟨D, hD, -⟩ := SupercriticalLQGUniqueness.exists_strongLQGMetric_lfppLimit ⟨ξ, hξ⟩ q hQ
    exact ⟨_, _, isExponentialMetric_carry measurePreserving_toSpace (canonical_isExponentialMetric_plane ⟨ξ, hξ⟩ hQ hD (pushPin measurePreserving_toSpace_symm (Nrm.rho0 2)))⟩

end ThickPoints.Vb
