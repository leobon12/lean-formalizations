-- FROZEN_ANCHOR_PREFIX_BEGIN
import HigherDimLFPP.Frozen.LfppDistance
import HigherDimLQGMetric.Frozen.NormLGFLaw
import HigherDimLQGMetric.Frozen.TestAffinePull
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LFPPSmallDisorder.Frozen.Provider.Theorem11

/-!
# Frozen theorem: `theorem11`

SD: source/lfpp-small-disorder-constant.pdf (sha256 910c4a7f…), Theorem 1.1, (1.8)–(1.9) (p. 2, txt l. 93–100), with
`k_d` the iterated limit (1.7) (p. 2, txt l. 79–91) built from (1.1)–(1.5) (pp. 1–2, txt l. 27–66).

State `DRAFT_SORRY` (manifest `LFPPSmallDisorder/Frozen/frozen-anchors.json`; statement audits AUD-STLS-1, AUD-STLS-2;
rulings LS1–LS5; provider `LFPPSmallDisorder.Frozen.Provider.Theorem11`). The body between the proof markers is exactly
`by sorry`. Carriers, all frozen and sealed in
the host libraries:
* the field (1.1) with SD's representative (average over `∂B₁(0)` zero): its law `HigherDimLQGMetric.normLGFLaw d`
  (`IsNormalizedLGF id`: `IsWholeSpaceLGF` with covariance `logCovRd` on mean-zero test functions, and
  `sphereAvg h 1 0 = 0` a.s.; unique by the sealed `normLGFLaw_spec`);
* the mollifier (1.2): `φ ∈ C_c^∞(ℝ^d) = HigherDimLQGMetric.TestRd d`, nonnegative, radial, `∫ φ = 1`, and
  `h*_ε(x) = (h ∗ φ_ε)(x) = ⟨h, φ_ε(x - ·)⟩ = ε^{-d} ⟨h, φ((x - ·)/ε)⟩ = (ε ^ d)⁻¹ * h (testAffinePull (-ε) x φ)`
  (`testAffinePull r z ψ = ψ(r⁻¹ • (· - z))`, here `r = -ε`);
* the distance (1.3) with `x = 0`, `y = e₁`, `U = (-2, 2)^d`: `HigherDimLFPP.lfppDistance d ξ f`, the infimum of
  `∫₀¹ e^{ξ f(P t)} |P'(t)| dt` over piecewise `C¹` paths `P : [0,1] → (-2, 2)^d` from `0` to `e₁`;
* the lower median (1.4): `sInf {m | 1/2 ≤ ℙ[D ≤ m]}` under `normLGFLaw d` (the formula of the sealed `aEps`);
* the limits (1.5) and (1.7): `ε ↓ 0` first with `ξ` fixed (for all `ξ ∈ (0, ξ₀)`), then `ξ ↓ 0`, both along `𝓝[>] 0`.
`k : ℕ → ℝ` is one shared witness for the characterization (1.7), the bounds (1.8) and the limit (1.9); it is the same
for every admissible mollifier (SD writes `k_d`, a function of `d` only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd lfppDistance)
open HigherDimLQGMetric (TestRd DistRd normLGFLaw testAffinePull)

/-- **SD Theorem 1.1.** There is `k : ℕ → ℝ` such that, for every `d ≥ 2` and every nonnegative radial
`φ ∈ C_c^∞(ℝ^d)` with `∫ φ = 1`, `k d` is the coefficient (1.7): for all small `ξ > 0` the limit
`λ_d(ξ) = lim_{ε↓0} log 𝔞_{ε,d}(ξ) / log ε` (1.5) of the lower median `𝔞_{ε,d}(ξ)` (1.4) of
`D^{ξ,ε}_h(0, e₁; (-2, 2)^d)` (1.3) exists, for `h` the whole-space log-correlated field (1.1) with zero average over
`∂B₁(0)` and `h*_ε = h ∗ φ_ε` (1.2), and `λ_d(ξ) / ξ^{4/3} → k d` as `ξ ↓ 0`. Moreover (1.8)
`0.19967021 (d - 1)^{2/3} < k d ≤ C∞ (d - 1)^{2/3}` for every `d ≥ 2`, and (1.9) `k d / (d - 1)^{2/3} → C∞` as
`d → ∞`, where `C∞ = 3 π^{2/3} / 2^{7/3}`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact LFPPSmallDisorder.Provider.theorem11
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LFPPSmallDisorder
-- FROZEN_ANCHOR_SUFFIX_END
