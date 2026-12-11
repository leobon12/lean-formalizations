import LBMHigherDim.Field.GMCScaling
import LBMHigherDim.Field.Variance

/-!
# The named input `ScalingInput d α` (planning/ARCHITECTURE.md §4; block FIELD + GMC2)

`ScalingInput d α` bundles, for the GMC parameter `α`:
(1) `isomComp_apply` (rotations of distributions, Lemma 3.3 with `ϕ = U`);
(2) Lemma 3.3 for `ϕ(y) = z + cUy` and a normalized LGF `h`: `h^ϕ = h ∘ ϕ − h_c(z)` is a normalized LGF with the law of `h`, and
    a.s. `(h ∘ ϕ)_r(x) = h_{cr}(ϕ(x))` for all `r > 0` and `x`;
(3) Proposition 3.10(a) for the canonical map: a.s., for every Borel `A`,
    `Ψ_α(h)(ϕ(A)) = Ψ_α(h ∘ ϕ + Q_α log c)(A) = c^{d+α²/2} e^{α h_c(z)} Ψ_α(h ∘ ϕ − h_c(z))(A)`;
(4) Lemma 3.9: `Var(h_{e^{−t}}(x) − h_{e^{−s}}(x)) = φ_d(|t − s|)` for every whole-space LGF and every centre.

**`scalingInput`**: `ScalingInput d α` holds for `d ≥ 2` and `α ≠ 0`, given GMC2's named input `CanonIsGMCOfInput d α`
(the only hypothesis; it is used in (3) only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

/-- The named input `ScalingInput d α` (ARCHITECTURE §4): Lemma 3.3 with rotations, Proposition 3.10 for `canonGMC`, Lemma 3.9. -/
def ScalingInput (d : ℕ) (α : ℝ) : Prop :=
  (∀ (U : Rd d ≃ₗᵢ[ℝ] Rd d) (g : DistRd d) (φ : TestRd d), isomComp U g φ = g (testIsomPull U φ)) ∧
  (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
    IsNormalizedLGF h P → ∀ c : ℝ, 0 < c → ∀ (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d),
      IsNormalizedLGF (fun ω => addConst (simComp c U z (h ω)) (-sphereAvg (h ω) c z)) P ∧
      P.map (fun ω => addConst (simComp c U z (h ω)) (-sphereAvg (h ω) c z)) = P.map h ∧
      (∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ x : Rd d,
        sphereAvg (simComp c U z (h ω)) r x = sphereAvg (h ω) (c * r) (z + c • U x)) ∧
      (∀ᵐ ω ∂P, ∀ A : Set (Rd d), MeasurableSet A →
        canonGMC α (h ω) ((fun y => z + c • U y) '' A) =
          canonGMC α (addConst (simComp c U z (h ω)) (gmcQ d α * Real.log c)) A ∧
        canonGMC α (h ω) ((fun y => z + c • U y) '' A) =
          ENNReal.ofReal (c ^ ((d : ℝ) + α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) c z)) *
            canonGMC α (addConst (simComp c U z (h ω)) (-sphereAvg (h ω) c z)) A)) ∧
  (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}, IsWholeSpaceLGF h P →
    ∀ (x : Rd d) (t s : ℝ),
      Var[fun ω => sphereAvg (h ω) (Real.exp (-t)) x - sphereAvg (h ω) (Real.exp (-s)) x; P] = GMCTilings.PhiF d |t - s|)

/-- **`ScalingInput d α`** from GMC2's `CanonIsGMCOfInput d α` (`d ≥ 2`, `α ≠ 0`). -/
theorem scalingInput {d : ℕ} {α : ℝ} (hd : 2 ≤ d) (hα : α ≠ 0) (hin : CanonIsGMCOfInput.{u} d α) :
    ScalingInput.{u} d α := by
  refine ⟨isomComp_apply', ?_, ?_⟩
  · intro Ω _ P _ h hh c hc U z
    exact ⟨hh.1.isNormalizedLGF_simNorm hd hc U z, hh.map_simNorm hd hc U z, hh.1.ae_sphereAvg_simComp hd hc U z,
      ae_canonGMC_image_sim_addConst hα hin hd hh hc U z⟩
  · intro Ω _ P h hh x t s
    exact hh.variance_sphereAvg_exp_sub_abs hd x t s

end LBMHigherDim
