import AllChargeCovariance.SkeFinal
import AllChargeCovariance.LowFinal
import AllChargeCovariance.DenFinal
import AllChargeCovariance.FewFinal
import AllChargeCovariance.CerFinal
import AllChargeCovariance.PulFinal
import AllChargeCovariance.PlaneFinal

/-!
# Theorem 1.1: conformal covariance of exponential metrics at every set-to-set charge

`Proofs.coordinate_change` (dimension at least 3) and `Proofs.coordinate_change_plane` (dimension 2) are Theorem 1.1 of the paper: (4), (5), (6) and
the existence and uniqueness of the domain metrics are the clauses of `CoordinateChange` (`StatementDefs.lean`). There is no hypothesis about the construction of the metric.
-/

set_option autoImplicit false
open PositiveQMetric HigherDimLQGMetric

namespace AllChargeCovariance.Proofs

/-- **Theorem 1.1 for `d ≥ 3`**, every `ψ > 0` and every sign of the set-to-set charge. -/
theorem coordinate_change {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongMetric ψ (setCharge K ψ) D) : CoordinateChange D (setCharge K ψ) := by
  have : NeZero d := ⟨by omega⟩
  have h64 : 64 * (d : ℝ) ≤ 4096 * d := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  exact Ske.coordinate_change_of hd K hψ hD (Pul.pullTheory hd K hψ hD) (Cer.targetE hd K hψ hD) (Low.lowerWindows hd hψ hD le_rfl)
    (Few.fewFar hd K hψ hD h64 (Den.gridRare hd K hψ hD le_rfl))

/-- **Theorem 1.1 for `d = 2`**, every `ψ > 0`. -/
theorem coordinate_change_plane (ψ : Set.Ioi (0 : ℝ)) {Q : ℝ} (hQ : SupercriticalLQGUniqueness.IsLFPPExponent ψ Q)
    {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ψ Q D) :
    CoordinateChange (E := ℂ) (fun g => LSCMetric.ofPlanar (D g)) Q :=
  Plane.coordinate_change_plane_proved ψ hQ hD

end AllChargeCovariance.Proofs
