import MinkowskiContent.Positivity.Compare
import MinkowskiContent.Cube.Final

/-!
# Strict positivity (packet MA-7): the final statements

* `cRho_pos` (Compare.lean): `0 < c_ρ` for every `IsRadDensity ρ vl vu`, under `IsParam`, `2 ≤ d`, `0 < ξ`, the strong
  axioms, `2 ≤ m`, B-OCC and B-TOLL (the latter only through MA-6's (13.5));
* `hPos_at m hm`, `hPos`: the input `hPos` of `Final.theorem11_of_three_at m hm` / `Final.theorem11_of_three` (packet
  ASM-1), verbatim: `0 < cRho ξ γ (d/γ − γ/2) D (rhoSeq 0) m` at the paper's parameters;
* `cStar_pos`: `c_* > 0` (MA-6's `cube_content`: `c_* ≥ e^{−Δ} c_{ρ₀}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace MinkowskiContent.Positivity

open HigherDimLQGMetric
open MinkowskiContent.Cube (BOccStatement BTollStatement cRho rhoSeq profR cStar)

/-- **`hPos`** of `Final.theorem11_of_three_at m hm` (any base `m ≥ 2`): `c_{ρ₀} > 0`, `ρ₀ = rhoSeq 0`. -/
theorem hPos_at (m : ℕ) (hm : 2 ≤ m) :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      BOccStatement d γ ((d : ℝ) / γ - γ / 2) ((d : ℝ) / γ + γ / 2) (profR d) →
      BTollStatement d ξ γ D m →
      0 < cRho ξ γ ((d : ℝ) / γ - γ / 2) D (rhoSeq 0) m := by
  intro d _ γ ξ hd hγ hγd hξ D hD hOcc hToll
  exact cRho_pos hd hξ hD (Chaos.isParam_of hγ hγd) hm hOcc hToll (Cube.isRadDensity_rhoSeq 0)

/-- **`hPos`** of `Final.theorem11_of_three` (base `m = 2`), exactly its type. -/
theorem hPos :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      BOccStatement d γ ((d : ℝ) / γ - γ / 2) ((d : ℝ) / γ + γ / 2) (profR d) →
      BTollStatement d ξ γ D 2 →
      0 < cRho ξ γ ((d : ℝ) / γ - γ / 2) D (rhoSeq 0) 2 :=
  hPos_at 2 le_rfl

/-- **`c_* > 0`** (MA-6's `cube_content`: `c_* ≥ e^{−Δ} c_{ρ₀}`). -/
theorem cStar_pos {d : ℕ} [NeZero d] {ξ Q γ δ : ℝ} {D : DistRd d → ContMetric d} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ Q D) (hp : Chaos.IsParam d γ δ Q) {m : ℕ} (hm : 2 ≤ m)
    (hOcc : BOccStatement d γ δ Q (profR d)) (hToll : BTollStatement d ξ γ D m) : 0 < cStar ξ γ δ D m := by
  obtain ⟨-, hlow, -⟩ := Cube.cube_content hd hξ hD ConformalDimension.Field.isWhiteNoise_stdWN hp hm hOcc hToll
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _)
    (cRho_pos hd hξ hD hp hm hOcc hToll (Cube.isRadDensity_rhoSeq 0))) hlow

end MinkowskiContent.Positivity
