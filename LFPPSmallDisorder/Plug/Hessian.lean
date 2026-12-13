import LFPPSmallDisorder.Hess.Ascent
import LFPPSmallDisorder.Hess.AscentAssembly
import LFPPSmallDisorder.Hess.Main
import LFPPSmallDisorder.Asym.Embedding
import LFPPSmallDisorder.Asym.Transfer

/-!
# Plug-ins of the Hessian route (orchestrator; rulings LS18–LS20)

The early-start forms of H7, H8, P5e and P5d with their landed inputs plugged in, giving the probe headlines verbatim and
unconditionally:
* `P_H7_ascent_poly` = H7b's `P_H7_ascent_poly_of` with H7a's `P_H7a_pathwise_ascent` (`H7aStmtCopy` and
  `H7aPathwiseAscentStmt` have identical bodies);
* `P_H8_thmHESS` = `P_H8_thmHESS_of P_H7_ascent_poly`;
* `P_P5e_prop51` = `P_P5e_prop51_of P_H8_thmHESS`;
* `P_P5d_liminf_kappa_ge` = `P_P5d_liminf_kappa_ge_of P_P5e_prop51`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Interval

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd A kappa)
open LQGDimension (gaussianExpectedMax)

/-- **H7 (probe headline): the Hessian ascent at fixed degree K.** -/
theorem P_H7_ascent_poly (M : ℕ) (hM : 3 ≤ M) {a h μ0 q : ℝ} (ha : 0 < a) (hh : 0 < h) (hμ : 0 ≤ μ0) (hq : 0 < q)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K : ℕ) (hc2 : 0 < c 2) (hK : 2 ≤ K) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Fin M → Rd m), (∀ u ∈ S, u ∈ sphereProd m M q) ∧
      -μ0 * q / 2 + (2 * h)⁻¹ * (∫ p in (0 : ℝ)..q,
          edgeFn M (a / h) (∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2))) - θ
        ≤ gaussianExpectedMax S (polyCov m M c K) (perDrift m M h a μ0) / (m * (M * h)) :=
  P_H7_ascent_poly_of P_H7a_pathwise_ascent M hM ha hh hμ hq c hc K hc2 hK hθ

/-- **H8 (probe headline): Theorem HESS and SD (5.10).** -/
theorem P_H8_thmHESS (M : ℕ) (hM : 3 ≤ M) {a h ε μ0 q : ℝ} (ha : 0 < a) (hh : 0 < h) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hμ : 0 ≤ μ0) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Fin M → Rd m),
      -μ0 * q / 2 + (∫ z in (0 : ℝ)..q, edgeFn M (a / h) (4 * h * Bpp ε (2 * z)) / (2 * h)) - θ
        ≤ gaussianExpectedMax S (perCov m M h (Beps ε)) (perDrift m M h a μ0) / (m * (M * h)) :=
  P_H8_thmHESS_of P_H7_ascent_poly M hM ha hh hε hμ hq hθ

/-- **P5e (probe headline): the embedding (5.17) and SD Proposition 5.1.** -/
theorem P_P5e_prop51 : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ θ : ℝ, 0 < θ →
    ∀ᶠ m : ℕ in atTop,
      Cinf * n * Real.log 2 - C * Real.log (n + 2) - θ ≤ (A n (m + 1)).toReal / (m : ℝ) ^ (2 / 3 : ℝ) :=
  P_P5e_prop51_of P_H8_thmHESS

/-- **P5d (probe headline): the transfer to the asymptotic constant, SD §5.6 and (1.9).** -/
theorem P_P5d_liminf_kappa_ge (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ d : ℕ in atTop, Cinf - θ ≤ kappa d / ((d : ℝ) - 1) ^ (2 / 3 : ℝ) :=
  P_P5d_liminf_kappa_ge_of P_P5e_prop51 θ hθ

end LFPPSmallDisorder
