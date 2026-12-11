import MinkowskiContent.Transfer.WhiteNoise
import MinkowskiContent.Frozen.OpenCoverNum

/-!
# Law transfer (packet MA-8): `theorem11` from its last open input (A13.10 with `c_* > 0`)

Blueprint A §A14.5–A14.6. `theorem11_of_inputs` proves the conclusion of the frozen `MinkowskiContent.theorem11` for
fixed `(d, γ, ξ, D)` from

* a white noise `W` on some probability space `(Ω₀, P₀)`, `Ω₀ : Type` (e.g. ConformalDimension's `stdWN d`);
* **the input `h1310`** (blueprint A13.10 with `c_* > 0`; packets MA-6 + MA-7, not yet landed): a deterministic
  `c_* > 0` with, almost surely, `ε^{γ/ξ} N_ε(A; D_X) → c_* M_X(A)` for every finite union `A` of closed dyadic cubes
  (`X = fieldX P₀ W`, `M_X = chaosMeasure P₀ W γ`).

Everything else is proved: MC-7's identification `canonGMC γ h̄ = c_K e^{γF} M_X` (A14.3), MA-5's `det14`, the Borel good
set, the law transfer and the reduction of a general whole-space LGF to its normalization. The constant is
`c = c_* / c_K > 0`, chosen before the probability space (`c_K = cK d γ` depends only on `d, γ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Transfer

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (HasContent IsDyadicUnion cube)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Chaos (chaosMeasure)

/-- **`theorem11` from input A13.10** (blueprint A14.5–A14.6): for fixed `(d, γ, ξ, D)`, the conclusion of the frozen
`MinkowskiContent.theorem11` follows from A13.10 with `c_* > 0` on one white-noise space. -/
theorem theorem11_of_inputs {d : ℕ} [NeZero d] {γ ξ : ℝ} (hd : 2 ≤ d) (hγ : 0 < γ)
    (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {W : WN d → Ω₀ → ℝ} (hW : IsWhiteNoise P₀ W)
    (h1310 : ∃ cstar : ℝ, 0 < cstar ∧ ∀ᵐ ω ∂P₀, ∀ A : Set (Rd d), IsDyadicUnion A →
      HasContent (D (fieldX P₀ W ω)) (γ / ξ) cstar (chaosMeasure P₀ W γ ω) A) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsWholeSpaceLGF h P →
      ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
        LBMHigherDim.gmcAddFun γ (h ω) f (frontier A) = 0 →
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (coverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) ∧
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (openCoverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) := by
  obtain ⟨cstar, hcstar, h1310⟩ := h1310
  have hγd' : γ ^ 2 < 2 * d := (Real.lt_sqrt hγ.le).1 hγd
  have hcK := MinkowskiContent.Identify.cK_pos hd hγ hγd'
  have := hW.isProbabilityMeasure
  refine ⟨cstar / MinkowskiContent.Identify.cK d γ, div_pos hcstar hcK, ?_⟩
  intro Ω _ P _ h hh
  have hG := ae_normalize_mem_of_ae hd (measurableSet_goodFieldSet hD.measurable (div_pos hγ hξ).le _)
    (ConformalDimension.Field.isWholeSpaceLGF_lgfReal hW)
    (ae_hbar_mem_goodFieldSet hd hγ hγd' hξ hD hW h1310) hh
  filter_upwards [ae_content_of_ae_normalize_mem hd hγ hξ hD hh hG] with ω hω f A hA _ hfr
  exact hω f A hA hfr

/-- **`theorem11` from input A13.9** (rational cubes; the bridge `ae_dyadicContent_of_ratCube` supplies A13.10): the
same conclusion as `theorem11_of_inputs` when the cube assembly hands over the content of every cube with rational corner
and rational side `s ∈ (0, 1)`, with `c_* > 0`. -/
theorem theorem11_of_ratCube {d : ℕ} [NeZero d] {γ ξ : ℝ} (hd : 2 ≤ d) (hγ : 0 < γ)
    (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {W : WN d → Ω₀ → ℝ} (hW : IsWhiteNoise P₀ W)
    (h139 : ∃ cstar : ℝ, 0 < cstar ∧ ∀ᵐ ω ∂P₀, ∀ (a : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
      HasContent (D (fieldX P₀ W ω)) (γ / ξ) cstar (chaosMeasure P₀ W γ ω) (cube (fun i => (a i : ℝ)) (s : ℝ))) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsWholeSpaceLGF h P →
      ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
        LBMHigherDim.gmcAddFun γ (h ω) f (frontier A) = 0 →
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (coverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) ∧
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (openCoverNum (D (addFun (h ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * LBMHigherDim.gmcAddFun γ (h ω) f A)) := by
  obtain ⟨cstar, hcstar, h139⟩ := h139
  have hγd' : γ ^ 2 < 2 * d := (Real.lt_sqrt hγ.le).1 hγd
  exact theorem11_of_inputs hd hγ hγd hξ hD hW
    ⟨cstar, hcstar, ae_dyadicContent_of_ratCube hγ hγd' hξ hD hW h139⟩

end MinkowskiContent.Transfer
