import AllChargeCovariance.CerTailR
import AllChargeCovariance.CerCertD

/-!
# The inverse tail and the certificates of the library metric, for every sign of the charge
-/

set_option autoImplicit false
noncomputable section
open PositiveQMetric HigherDimLQGMetric
open NonposCharge NonposCharge.Proofs

namespace AllChargeCovariance.Cer

/-- The unit certificate, every sign of the charge. -/
theorem unitCertificate {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongMetric ξ (setCharge K ξ) X) : UnitCertificate K ξ X := by
  rcases le_or_gt (charge K ξ) 0 with hq | hq
  · exact unitCertificate_of_nonpos hd hξ hq hX.strong
  · exact unitCertificate_of_mesh hd hξ hX.strong (meshTail hd hξ hX.strong (edgeFinite hd hξ hq hX) (edgeLocal hd hξ hX.strong)) (meshCert hξ)

/-- **The inverse tail**, for every sign of the charge. -/
theorem targetE0 : TargetE0 := fun hd K _ hξ _ hX => inverseTail hd K hξ hX.strong

/-- **The certificates in a window**, for every sign of the charge. -/
theorem targetE : TargetE := fun hd K _ hξ _ hX => certifiedWindows_of_unit hd hξ hX.strong (unitCertificate hd K hξ hX)

end AllChargeCovariance.Cer
