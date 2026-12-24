import AllChargeCovariance.PulDefs
import AllChargeCovariance.ChaFinal

/-!
# The zoom of the pulled-back metric for the charts `ψ_p` (`PullTheory.zoom` and `Cha.chart_zoom` together)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open PositiveQMetric NonposCharge HigherDimLQGMetric
open scoped ENNReal

namespace AllChargeCovariance.Pul

attribute [local instance] cylinder

variable {d : ℕ}

/-- The metric of the chart `ψ_p` for the field `η`, seen at the point `z` and the scale `r`, is the metric of the chart `ψ_{p'}`, `p' = (p - z)/r`, for the field `η(z + r·) + q log r`; the window is
the preimage. -/
theorem PullTheory.zoom_chart {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (T : PullTheory ψ q D) (hd : 2 ≤ d) {p z : Space d} (hp : p ≠ 0) (hz : z ≠ p) (r : PosReal)
    (hp' : (r : ℝ)⁻¹ • (p - z) ≠ 0) {W : Set (Space d)} (hW : IsCompact W) (hWp : p ∉ W) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (η : Ω → Distribution d) (hη : IsAdmissible (E := Space d) η P) (M : Ω → ExtMetric (Space d)) (hM : IsPullMet D q (Cha.chart hp) W P η M) :
    IsPullMet D q (Cha.chart hp') ((fun x => z + (r : ℝ) • x) ⁻¹' W) P (fun ω => addConst (affineComp (r : ℝ) z (η ω)) (q * Real.log r)) fun ω => affMet 1 r z (M ω) := by
  have hr : (0 : ℝ) < r := r.2
  refine T.zoom (Cha.chart hp) (Cha.chart hp') z (Cha.psi p z) r ⟨r * Cha.lamP p z, mul_pos hr (Cha.lamP_pos hp hz)⟩ _ (Cha.isPreconnected_away hd p)
    (Cha.chart_zoom hp hz hr hp') hW (fun x hx e => hWp (e ▸ hx)) (fun x hx e => hWp ?_) P η hη M hM
  have h1 : x = (r : ℝ)⁻¹ • (p - z) := e
  have h2 : z + (r : ℝ) • x = p := by rw [h1, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  exact h2 ▸ hx

end AllChargeCovariance.Pul
