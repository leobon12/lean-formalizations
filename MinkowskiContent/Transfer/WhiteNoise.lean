import MinkowskiContent.Transfer.Law
import MinkowskiContent.Identify.Main
import MinkowskiContent.Field.MetricScaling

/-!
# Law transfer (packet MA-8): the good set on the white-noise space

Blueprint A §A14.5 step (1). On a white-noise space, with the fine field `X = fieldX P W`, the coupling
`h̄ = X + F` (`F = couplingF P W`, MA-1) and the chaos `M_X = chaosMeasure P W γ` (MC-3):

* input A13.10 (packets MA-6 + MA-7, taken here as the hypothesis `h1310`): a.s., for every finite union `A` of closed
  dyadic cubes, `ε^{γ/ξ} N_ε(A; D_X) → c_* M_X(A)`;
* A14.3 (packet MC-7, `MinkowskiContent.Identify.canonGMC_hbar_eq`): a.s. `canonGMC γ h̄ = c_K e^{γ F} M_X`,
  `c_K = cK d γ > 0` deterministic (`cK_pos`);
* the Weyl axiom `D_{h̄} = e^{ξ F} · D_X` (MA-1 `ae_weylScale_hbar`), `D_X` a length metric (`ae_isLength_fieldX`), and
  the dyadic hyperplanes are `M_X`-null (MC-3 `ae_chaosMeasure_null`: Lebesgue-null sets are `M_X`-null a.s.).

Then MA-5's `hasContent_weylScale` (A14.1 for dyadic unions) gives a.s. `h̄ ∈ goodFieldSet D γ ξ (c_* / c_K)`
(`ae_hbar_mem_goodFieldSet`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Transfer

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (HasContent IsDyadicUnion dyPlane cube hasContent_weylScale
  hasContent_dyadicUnion_of_ratCube)
open MinkowskiContent.Field (fieldX couplingF ae_weylScale_hbar ae_isLength_fieldX)
open MinkowskiContent.Chaos (chaosMeasure ae_chaosMeasure_null isParam_of)
open ConformalDimension.Chaos (hbar)

variable {d : ℕ}

/-- `canonGMC γ h̄ = c_K · (e^{ξ (γ/ξ) F} M_X)` from MC-7's identification (`ξ ≠ 0`). -/
theorem canonGMC_hbar_eq_smul [NeZero d] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {W : WN d → Ω₀ → ℝ} {γ ξ cK : ℝ} (hξ : ξ ≠ 0) (hcK : 0 ≤ cK) {ω : Ω₀}
    (h : LBMHigherDim.canonGMC γ (hbar P₀ W ω) = (chaosMeasure P₀ W γ ω).withDensity fun x =>
      ENNReal.ofReal (cK * Real.exp (γ * couplingF P₀ W ω x))) :
    LBMHigherDim.canonGMC γ (hbar P₀ W ω) = ENNReal.ofReal cK •
      (chaosMeasure P₀ W γ ω).withDensity fun x =>
        ENNReal.ofReal (Real.exp (ξ * (γ / ξ) * couplingF P₀ W ω x)) := by
  rw [h, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  show ENNReal.ofReal (cK * Real.exp (γ * couplingF P₀ W ω x)) =
    ENNReal.ofReal cK * ENNReal.ofReal (Real.exp (ξ * (γ / ξ) * couplingF P₀ W ω x))
  rw [mul_div_cancel₀ γ hξ, ENNReal.ofReal_mul hcK]

/-- The dyadic hyperplanes are `M_X`-null, almost surely simultaneously (MC-3's `ae_chaosMeasure_null`: every fixed
Lebesgue-null Borel set is `M_X`-null a.s.; countably many hyperplanes). -/
theorem ae_chaosMeasure_dyPlane {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {W : WN d → Ω₀ → ℝ}
    (hW : IsWhiteNoise P₀ W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 < 2 * d) :
    ∀ᵐ ω ∂P₀, ∀ (i : Fin d) (j : ℕ) (m : ℤ), chaosMeasure P₀ W γ ω (dyPlane i j m) = 0 := by
  simp only [ae_all_iff]
  intro i j m
  exact ae_chaosMeasure_null hW (isParam_of hγ hγd) (measurableSet_dyPlane i j m) (volume_dyPlane i j m)

/-- **A13.9 ⇒ A13.10 on the white-noise space** (MA-5's deterministic `hasContent_dyadicUnion_of_ratCube`): if almost
surely every cube with rational corner and rational side `s ∈ (0, 1)` has content `c_* M_X` for `D_X`, then almost surely
every finite union of closed dyadic cubes does. (A bridge in case the cube assembly hands over A13.9's form.) -/
theorem ae_dyadicContent_of_ratCube [NeZero d] {γ ξ Q : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 < 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {W : WN d → Ω₀ → ℝ} (hW : IsWhiteNoise P₀ W)
    {cstar : ℝ}
    (h139 : ∀ᵐ ω ∂P₀, ∀ (a : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
      HasContent (D (fieldX P₀ W ω)) (γ / ξ) cstar (chaosMeasure P₀ W γ ω) (cube (fun i => (a i : ℝ)) (s : ℝ))) :
    ∀ᵐ ω ∂P₀, ∀ A : Set (Rd d), IsDyadicUnion A →
      HasContent (D (fieldX P₀ W ω)) (γ / ξ) cstar (chaosMeasure P₀ W γ ω) A := by
  filter_upwards [h139, ae_isLength_fieldX hD hW, ae_chaosMeasure_dyPlane hW hγ hγd] with ω h1 hL hp A hA
  exact hasContent_dyadicUnion_of_ratCube hL (div_pos hγ hξ) hp h1 hA

/-- **Blueprint A14.5 (1).** On a white-noise space, input A13.10 (constant `c_*`) and MC-7's identification give: almost
surely the normalized field `h̄` lies in the good set with constant `c_* / c_K`. -/
theorem ae_hbar_mem_goodFieldSet [NeZero d] (hd : 2 ≤ d) {γ ξ Q : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 < 2 * d)
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {W : WN d → Ω₀ → ℝ} (hW : IsWhiteNoise P₀ W)
    {cstar : ℝ}
    (h1310 : ∀ᵐ ω ∂P₀, ∀ A : Set (Rd d), IsDyadicUnion A →
      HasContent (D (fieldX P₀ W ω)) (γ / ξ) cstar (chaosMeasure P₀ W γ ω) A) :
    ∀ᵐ ω ∂P₀, hbar P₀ W ω ∈ goodFieldSet D γ ξ (cstar / MinkowskiContent.Identify.cK d γ) := by
  have hcK := MinkowskiContent.Identify.cK_pos hd hγ hγd
  filter_upwards [h1310, MinkowskiContent.Identify.canonGMC_hbar_eq hd hW hγ hγd, ae_weylScale_hbar hD hW,
    ae_isLength_fieldX hD hW, ae_chaosMeasure_dyPlane hW hγ hγd] with ω h1 h2 h3 h4 h5
  have hμ := canonGMC_hbar_eq_smul (ξ := ξ) hξ.ne' hcK.le h2
  refine ⟨fun A hA => ?_, fun i j m => ?_⟩
  · have hc := hasContent_weylScale (div_pos hγ hξ) h4 h5 h1 (couplingF P₀ W ω) h3 hA
    unfold HasContent at hc ⊢
    rw [hμ, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul' hcK.le,
      div_mul_cancel₀ _ hcK.ne']
    exact hc
  · rw [h2]
    exact withDensity_absolutelyContinuous _ _ (h5 i j m)

end MinkowskiContent.Transfer
