-- FROZEN_ANCHOR_PREFIX_BEGIN
import MinkowskiContent.Frozen.CoverNum
import MinkowskiContent.Frozen.OpenCoverNum
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.AddFun
import MinkowskiContent.Field.Coupling
import CriticalCase.Frozen.Provider.MK.Theorem11Crit

/-!
# Frozen theorem: `theorem11_crit`

Anchor of the statement surface of the critical-case formalization (manifest `CriticalCase/Frozen/frozen-anchors.json`;
rulings `planning/RULINGS.md` CR1, CR5, CR6, CR9; statement audits AUD-STMK-1, AUD-STMK-2). Provider:
`CriticalCase.Frozen.Provider.MK.Theorem11Crit`.
Source: `source/minkowski-content-2026-11-24.pdf` ([MK], cited by line of the text extraction `.txt`):
[MK] Theorem 1.1 (l. 28–44) at the endpoint γ = √(2d) (l. 21–25: there Q = d/γ + γ/2 = √(2d) = γ, δ = Q − γ = 0,
Δ = γ/ξ), with the metric assumptions of §2 (l. 119–142) and the measure convention in the paper's own white-noise form
(l. 50–63; ruling CR1, survey form W): on any white-noise space, with `X` the stationary fine field (3.2), `X_t` its coarse
part through logarithmic scale `t` (3.3), (3.5), and `h̄ = X + F` the coupled normalized whole-space field (§3, l. 184–189; §14, l. 2245–2249),

* almost surely the measures `(βt − X_t(x)) e^{βX_t(x) − dt} dx` (β = √(2d) = γ) converge vaguely as `t → ∞` (real `t`)
  to a locally finite measure `M = M^crit_X` (l. 57–60; Theorem 10.2, δ = 0 branch, l. 1422–1491) — vague limits are unique,
  so this pins `M` down; the measure is not a separate definition (no fallback value off the convergence event), and
* on the same event, simultaneously for every continuous perturbation `f` and every bounded Borel set `A` with
  `µ_{h̄+f}(∂A) = 0`, where `µ_{h̄+f} = e^{β(F+f)} M^crit_X` (l. 62–63): `ε^Δ N_ε(A; D_{h̄+f}) → c µ_{h̄+f}(A)` as `ε ↓ 0`
  through all positive radii, for closed balls and for open balls (l. 36–41; the paper states the open-ball limit on
  compact sets — here every bounded Borel continuity set, which follows from the closed-ball limit, ruling CR9), with one deterministic `c ∈ (0, ∞)` depending
  on `(d, ξ, D)` only (l. 28–29).

The statement is the sealed subcritical `MinkowskiContent.theorem11` with `γ < √(2d)` replaced by `γ = √(2d)`, the field
`h` replaced by the white-noise realization `h̄ + f` (`ConformalDimension.Chaos.hbar`, `MinkowskiContent.Field.couplingF`;
a random additive constant is a perturbation `f`), and `gmcAddFun` replaced by `e^{γ(F+f)} M`. Every ξ > 0 is allowed.
Non-vacuity of the metric premise at Q = √(2d) is out of scope (CR1).

State `DRAFT_SORRY`: the body is exactly `by sorry`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalCase.MK

open MinkowskiContent HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)

/-- **Theorem 1.1** (critical case γ = √(2d), every `d ≥ 2`, white-noise form): almost surely the critical derivative
approximations `(γt − X_t) e^{γX_t − dt} dx` converge vaguely to a locally finite measure `M^crit_X`, and the Minkowski
content of `D_{h̄+f}` is `c · e^{γ(F+f)} M^crit_X` for all continuous `f` and all bounded Borel continuity sets. -/
theorem theorem11_crit :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ᵐ ω ∂P, ∃ M : Measure (Rd d), IsLocallyFiniteMeasure M ∧
        (∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun t : ℝ => ∫ x, φ x * ((γ * t - ConformalDimension.Chaos.bandField P W t x ω) *
              Real.exp (γ * ConformalDimension.Chaos.bandField P W t x ω - d * t)))
            atTop (𝓝 (∫ x, φ x ∂M))) ∧
        ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
          M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) (frontier A) = 0 →
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (coverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) ∧
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (openCoverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCase.Provider.MK.theorem11_crit
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCase.MK
-- FROZEN_ANCHOR_SUFFIX_END
