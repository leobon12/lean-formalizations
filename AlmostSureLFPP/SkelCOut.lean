import AlmostSureLFPP.SkelD1

/-!
# The output of Part C: step C5'

It covers the two rows without a known limit: `d ≥ 3`, `q ≤ 0`, and `d = 2`. It is used by `start` in `SkelD3.lean`. The steps C3 to C14 are in `SkelC2.lean` and the files after it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun)

namespace AlmostSureLFPP.Skel

/-- **C5' (convergence in probability for the compact convolution)**, `d = 2`, or `d ≥ 3` and `q ≤ 0`: `a_ε^{-1} D_h^ε → D_h` in probability in the lsc topology, for `D` normalized as on page 1. It is enough to have it for one `D` (any two agree a.s., `Nzr.normalizedBy_unique`). -/
def StC5p (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ), 0 < ψ → IsCh d ψ q → (d = 2 ∨ q ≤ 0) → ∀ (ϱ : Mollifier d) (a : ℝ), 0 < a → a < 1 / (100 * √d) → ∀ D : Distribution d → LSCMetric (Space d), IsLQGMetric ψ q D → IsNormalized a D →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ConvP P ψ (aEps ψ ϱ a) (fun ε ω => mollifiedField ϱ ε (h ω)) fun ω => D (h ω)

end AlmostSureLFPP.Skel
