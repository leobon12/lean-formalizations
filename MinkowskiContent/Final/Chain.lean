import MinkowskiContent.Cube.Final
import MinkowskiContent.Transfer.Inputs

/-!
# The final chain (packet ASM-1): `theorem11` from three named inputs

`theorem11_of_three` proves the statement of the frozen `MinkowskiContent.theorem11`, verbatim, from three inputs, each
stated for the paper's parameters `Q = d/γ + γ/2`, `δ = d/γ − γ/2` (`Chaos.isParam_of`), the profile radius
`profR d = 2√d + 1` and the base `m = 2`:

* `hOcc`  — interface B-OCC (`Cube.BOccStatement`, Theorem 12.1; packet MC-6);
* `hToll` — interface B-TOLL (`Cube.BTollStatement`, Proposition 9.2′ + (9.8); packet MB-4);
* `hPos`  — strict positivity `0 < c_{ρ₀}` for `ρ₀ = Cube.rhoSeq 0` (A13.8; packet MA-7). It may use B-OCC and B-TOLL.

Chain: MA-6 (`Cube.cube_content`: `c_* ≥ e^{−Δ} c_{ρ₀} > 0`; `Cube.dyadic_content`: A13.10) at ConformalDimension's
standard white noise `stdWN d` on `(ℕ → ℝ, stdP)` gives MA-8's input `h1310`; MA-8's `Transfer.theorem11_of_inputs`
concludes. `theorem11_of_three_at` is the same for any base `m ≥ 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Final

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (HasContent IsDyadicUnion)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Chaos (chaosMeasure)
open MinkowskiContent.Cube (BOccStatement BTollStatement cRho rhoSeq profR cStar)

/-- **A13.10 with `c_* > 0`** (MA-8's `h1310`) on any white-noise space, from B-OCC, B-TOLL and `c_{ρ₀} > 0`, with the
deterministic constant `c_* = cStar ξ γ δ D m` (MA-6). -/
theorem h1310_of_three {d : ℕ} [NeZero d] {γ ξ : ℝ} (hd : 2 ≤ d) (hγ : 0 < γ) (hγd : γ ^ 2 < 2 * (d : ℝ))
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    {m : ℕ} (hm : 2 ≤ m)
    (hOcc : BOccStatement d γ ((d : ℝ) / γ - γ / 2) ((d : ℝ) / γ + γ / 2) (profR d))
    (hToll : BTollStatement d ξ γ D m)
    (hPos : 0 < cRho ξ γ ((d : ℝ) / γ - γ / 2) D (rhoSeq 0) m)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {W : WN d → Ω₀ → ℝ} (hW : IsWhiteNoise P₀ W) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ᵐ ω ∂P₀, ∀ A : Set (Rd d), IsDyadicUnion A →
      HasContent (D (fieldX P₀ W ω)) (γ / ξ) cstar (chaosMeasure P₀ W γ ω) A := by
  have hp := Chaos.isParam_of (d := d) hγ hγd
  obtain ⟨-, hlow, -⟩ := Cube.cube_content hd hξ hD hW hp hm hOcc hToll
  exact ⟨cStar ξ γ ((d : ℝ) / γ - γ / 2) D m,
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hPos) hlow,
    Cube.dyadic_content hd hξ hD hW hp hm hOcc hToll⟩

/-- **`theorem11` from the three inputs, any base `m ≥ 2`.** -/
theorem theorem11_of_three_at (m : ℕ) (hm : 2 ≤ m)
    (hOcc : ∀ (d : ℕ) [NeZero d] (γ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) →
      BOccStatement d γ ((d : ℝ) / γ - γ / 2) ((d : ℝ) / γ + γ / 2) (profR d))
    (hToll : ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      BTollStatement d ξ γ D m)
    (hPos : ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      BOccStatement d γ ((d : ℝ) / γ - γ / 2) ((d : ℝ) / γ + γ / 2) (profR d) →
      BTollStatement d ξ γ D m →
      0 < cRho ξ γ ((d : ℝ) / γ - γ / 2) D (rhoSeq 0) m) :
    ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsWholeSpaceLGF h P →
      ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
        LBMHigherDim.gmcAddFun γ (h ω) f (frontier A) = 0 →
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (coverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) ∧
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (openCoverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) := by
  intro d γ ξ hd hγ hγd hξ D hD
  have : NeZero d := ⟨by omega⟩
  have hγ2 : γ ^ 2 < 2 * (d : ℝ) := (Real.lt_sqrt hγ.le).1 hγd
  have hO := hOcc d γ hd hγ hγ2
  have hT := hToll d γ ξ hd hγ hγ2 hξ D hD
  exact Transfer.theorem11_of_inputs hd hγ hγd hξ hD ConformalDimension.Field.isWhiteNoise_stdWN
    (h1310_of_three hd hγ hγ2 hξ hD hm hO hT (hPos d γ ξ hd hγ hγ2 hξ D hD hO hT)
      ConformalDimension.Field.isWhiteNoise_stdWN)

/-- **`theorem11` from the three inputs** (base `m = 2`): its type is that of the frozen `MinkowskiContent.theorem11`. -/
theorem theorem11_of_three
    (hOcc : ∀ (d : ℕ) [NeZero d] (γ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) →
      BOccStatement d γ ((d : ℝ) / γ - γ / 2) ((d : ℝ) / γ + γ / 2) (profR d))
    (hToll : ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      BTollStatement d ξ γ D 2)
    (hPos : ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      BOccStatement d γ ((d : ℝ) / γ - γ / 2) ((d : ℝ) / γ + γ / 2) (profR d) →
      BTollStatement d ξ γ D 2 →
      0 < cRho ξ γ ((d : ℝ) / γ - γ / 2) D (rhoSeq 0) 2) :
    ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsWholeSpaceLGF h P →
      ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
        LBMHigherDim.gmcAddFun γ (h ω) f (frontier A) = 0 →
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (coverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) ∧
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (openCoverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) :=
  theorem11_of_three_at 2 le_rfl hOcc hToll hPos

end MinkowskiContent.Final
