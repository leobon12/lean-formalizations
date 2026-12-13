import LFPPSmallDisorder.Assembly.Theorem11
import LFPPSmallDisorder.Plug.RouteU
import LFPPSmallDisorder.Plug.Hessian

/-!
# Provider of `LFPPSmallDisorder.theorem11`

Implementation module of the frozen anchor `LFPPSmallDisorder.Frozen.Theorem11` (`LFPPSmallDisorder/Frozen/Theorem11.lean`).
Export: `LFPPSmallDisorder.Provider.theorem11`, with exactly the anchor's statement, proved as the assembly
`theorem11_main_of` (`Assembly/Theorem11.lean`, packet ROOT) applied to the unconditional Route U evaluation
`P_U11_meanMaxAction_heat_le` (`Plug/RouteU.lean`) and the transfer to the asymptotic constant `P_P5d_liminf_kappa_ge`
(`Plug/Hessian.lean`). It never imports the anchor module; while the anchor is DRAFT_SORRY no module other than the anchor
imports this module (quarantine).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LFPPSmallDisorder.Provider

open HigherDimLFPP (Rd lfppDistance)
open HigherDimLQGMetric (TestRd DistRd normLGFLaw testAffinePull)

/-- **SD Theorem 1.1** (provider of the frozen anchor `LFPPSmallDisorder.theorem11`, statement copied verbatim). -/
theorem theorem11 :
    ∃ k : ℕ → ℝ,
      (∀ d : ℕ, 2 ≤ d → ∀ φ : TestRd d,
        (∀ x : Rd d, 0 ≤ φ x) → (∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) → ∫ x : Rd d, φ x = 1 →
        ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∃ lam : ℝ → ℝ,
          (∀ ξ ∈ Ioo (0 : ℝ) ξ₀,
            Tendsto
              (fun ε : ℝ => Real.log (sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ normLGFLaw d
                {h : DistRd d | lfppDistance d ξ
                  (fun x : Rd d => (ε ^ d)⁻¹ * h (testAffinePull (-ε) x φ)) ≤ m}}) / Real.log ε)
              (𝓝[>] 0) (𝓝 (lam ξ))) ∧
          Tendsto (fun ξ : ℝ => lam ξ / ξ ^ (4 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (k d))) ∧
      (∀ d : ℕ, 2 ≤ d →
        (0.19967021 : ℝ) * ((d : ℝ) - 1) ^ (2 / 3 : ℝ) < k d ∧
          k d ≤ 3 * Real.pi ^ (2 / 3 : ℝ) / 2 ^ (7 / 3 : ℝ) * ((d : ℝ) - 1) ^ (2 / 3 : ℝ)) ∧
      Tendsto (fun d : ℕ => k d / ((d : ℝ) - 1) ^ (2 / 3 : ℝ)) atTop
        (𝓝 (3 * Real.pi ^ (2 / 3 : ℝ) / 2 ^ (7 / 3 : ℝ))) :=
  theorem11_main_of P_U11_meanMaxAction_heat_le P_P5d_liminf_kappa_ge

end LFPPSmallDisorder.Provider
