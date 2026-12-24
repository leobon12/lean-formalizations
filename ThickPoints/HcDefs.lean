import NonposCharge.Proofs.S02Band
import ThickPoints.HbDefs

/-!
# Step H2: the gradient vectors of a band in the white-noise space (statement)

`StH2`, `gradKernel` and `gradVec` are those of `SkelRT7.lean`; `dK` is defined in `HbDefs.lean`.

`k_x = bandVec K a b x` is the class of `(u,y) ↦ 1_{a<u<b} u^{-(d+1)/2} K((x-y)/u)` in `L²(ℝ × ℝ^d)`, and `κ_x(t) = gradVec K a b x t` is
its derivative in the direction `t`, the class of `(u,y) ↦ 1_{a<u<b} u^{-1} u^{-(d+1)/2} (∂_t K)((x-y)/u)`.

Extreme cases. `S₁ ≥ 0` and `S₂ ≥ 0` follow from the hypotheses since `d ≥ 1`, so no square root takes a default value; the default value
of `gradVec` does not occur (`coeFn_gradVec` in `HcInner.lean`). The hypothesis on `S₁` holds for some `S₁` for every
admissible `K` (`exists_firstDeriv` in `HcRadial.lean`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric
open ThickPoints.Hb (dK)
open scoped RealInnerProductSpace

namespace ThickPoints.Hc

variable {d : ℕ}

/-- `(u,y) ↦ 1_{a<u<b} u^{-(d+1)/2} u^{-1} (∂_t K)((x-y)/u)`. -/
def gradKernel (K : Space d → ℝ) (a b : ℝ) (x t : Space d) : ℝ × Space d → ℝ :=
  fun p => (Ioo a b).indicator (fun u => u⁻¹ * HigherDimLFPP.scaleKernel (dK K t) u (x - p.2)) p.1
open Classical in
/-- Its class in the white-noise space (`0` if it is not square integrable, which does not occur). -/
def gradVec (K : Space d → ℝ) (a b : ℝ) (x t : Space d) : WhiteNoiseIndex d :=
  if h : MemLp (gradKernel K a b x t) 2 volume then h.toLp _ else 0

/-- H2. The gradient vectors of a band. -/
def StH2 : Prop := ∀ (d : ℕ), 1 ≤ d → ∀ K : Space d → ℝ, HigherDimLFPP.IsLFPPKernel K → ∀ (S₁ S₂ : ℝ), (∀ e, ‖e‖ = 1 → ∫ x, dK K e x ^ 2 = S₁) →
  (∀ v e, ‖v‖ = 1 → ‖e‖ = 1 → ∫ x, dK (dK K e) v x ^ 2 ≤ S₂) → ∀ a b : ℝ, 0 < a → a < b →
  let k := HigherDimLFPP.bandVec K a b; let κ := gradVec K a b
  let τ := √(S₁ * (a⁻¹ ^ 2 - b⁻¹ ^ 2) / 2); let M := √(S₂ * (a⁻¹ ^ 4 - b⁻¹ ^ 4) / 4)
  (∀ x t t' (c : ℝ), κ x (c • t + t') = c • κ x t + κ x t') ∧ (∀ x t t', ⟪κ x t, κ x t'⟫ = τ ^ 2 * ⟪t, t'⟫) ∧
  (∀ x x' t, ‖κ x t - κ x' t‖ ≤ M * ‖t‖ * ‖x - x'‖) ∧ (∀ x y t, |⟪κ x t, k (x + y)⟫ - τ ^ 2 * ⟪t, y⟫| ≤ τ * M * ‖t‖ * ‖y‖ ^ 2 / 2) ∧
  (∀ x x' y t t', ⟪k (x + y), k (x' + y)⟫ = ⟪k x, k x'⟫ ∧ ⟪κ (x + y) t, k (x' + y)⟫ = ⟪κ x t, k x'⟫ ∧ ⟪κ (x + y) t, κ (x' + y) t'⟫ = ⟪κ x t, κ x' t'⟫) ∧
  ∀ a' b' : ℝ, 0 < a' → a' < b' → b' ≤ a → ∀ x x' t t', ⟪k x, HigherDimLFPP.bandVec K a' b' x'⟫ = 0 ∧ ⟪k x, gradVec K a' b' x' t'⟫ = 0 ∧
    ⟪κ x t, HigherDimLFPP.bandVec K a' b' x'⟫ = 0 ∧ ⟪κ x t, gradVec K a' b' x' t'⟫ = 0

end ThickPoints.Hc
