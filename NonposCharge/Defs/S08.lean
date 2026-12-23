import NonposCharge.Defs.S07
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.ConditionalProbability

/-!
# Definitions for Section 8: near-minimizers, the averaged functional, the Ornstein-Uhlenbeck semigroup

| text | Lean |
|---|---|
| `𝔊_δ`, (8.1) (`eq:nearmin`) | `S.nearMin ξ η a M f δ` |
| `θ_G(E)` | `S.theta ξ η a M f G E ∈ [0,∞]` |
| `g`, `ḡ`, (8.7) (`eq:gbar`) | `S.gCap ξ η a M f`, `S.gBar ξ η a M f` |
| `ϖ`, the uniform distribution on `C_{r/16}` | `ProbabilityTheory.cond volume (cbox 0 (r/16))` |
| `γ_N` | `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))` |
| `P_u f` | `ouSemi u f` |
| `V` in Lemma 8.4 | `gaussV M` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `𝔊_δ`, (8.1): the graphs `G ∈ 𝔊` with `𝒥(G) ≤ (1+δ)F` and `𝒥(G) ≤ 2 e^{s/2} 𝒞_n`, `s = s_n`. -/
def nearMin (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (f : ℕ → Space d → ℝ) (δ : ℝ) : Set (Set (Space d)) :=
  {G | G ∈ segGraphs d ∧ S.markJ ξ η a M f G ≤ ENNReal.ofReal (1 + δ) * S.markF ξ η a M f ∧
    S.markJ ξ η a M f G ≤ ENNReal.ofReal (2 * Real.exp (S.sN ξ η M.n / 2) * S.envC ξ η M.n)}

/-- `θ_G(E) = 𝒥(G)^{-1} ∫_{G ∩ E} Φ e^{ξH_n} dℋ¹`, Section 8.1. `𝒥(G)` is positive (`envC_pos`), so there is no division by zero. -/
def theta (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (f : ℕ → Space d → ℝ) (G E : Set (Space d)) : ℝ≥0∞ :=
  graphLen ξ a (f M.n) (G ∩ E) / S.markJ ξ η a M f G

/-- `g = min{log(F/𝒞_n), log 2 + s/2}`, (8.7). `F ∈ [2𝒞_n, ∞)` by Lemma 7.5(a), so `toReal` has no effect. -/
def gCap (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (f : ℕ → Space d → ℝ) : ℝ :=
  min (Real.log ((S.markF ξ η a M f).toReal / S.envC ξ η M.n)) (Real.log 2 + S.sN ξ η M.n / 2)

/-- `ḡ(W) = ∫ g(τ_uW) ϖ(du)`, (8.7), with the uniform distribution `ϖ` on `C_{r/16}`, `r = 2^{-m}`. The function `u ↦ g(τ_uW)` is bounded and measurable. -/
def gBar (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (f : ℕ → Space d → ℝ) : ℝ :=
  ∫ u, S.gCap ξ η a M (shiftLevels u f)
    ∂(ProbabilityTheory.cond volume (cbox (0 : Space d) ((2 : ℝ) ^ (-(M.m : ℝ)) / 16)))

end Setup

/-- The space `ℝ^N` with its Euclidean norm. -/
abbrev GSpace (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- `P_u f(x) = ∫ f(e^{-u}x + √(1-e^{-2u}) y) γ_N(dy)`, the Ornstein-Uhlenbeck semigroup, `u ≥ 0`, Section 8.2. It is used for bounded measurable `f`. -/
def ouSemi {N : ℕ} (u : ℝ) (f : GSpace N → ℝ) (x : GSpace N) : ℝ :=
  ∫ y, f (Real.exp (-u) • x + √(1 - Real.exp (-2 * u)) • y) ∂(stdGaussian (GSpace N))

/-- `V = 2 ∫_0^∞ e^{-2u} Σ_{i ≤ N} ‖P_u M_i‖₂² du`, **Lemma 8.4** (`lem:gauss`), as a number in `[0,∞]`. -/
def gaussV {N : ℕ} (M : GSpace N → GSpace N) : ℝ≥0∞ :=
  2 * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * u)) *
    ∑ i, eLpNorm (ouSemi u fun x => M x i) 2 (stdGaussian (GSpace N)) ^ 2

end NonposCharge
