import LBMHigherDim.Spectral.Estimates.Region
import LBMHigherDim.GMC.Moments.PointBound
import LBMHigherDim.GMC.Moments.ScaleBound
import LBMHigherDim.Params.Basic
import LBMHigherDim.LBM.Kato
import LBMHigherDim.Prototype.TierB

/-!
# Block SPEC, part 2: Lemma B.3 for the field `h̄ = h − β log|·|` (blueprint L3, Appendix B; F1, F3)

`ae_hasOriginKernelBound_canon`: on the canonical field `(DistRd d, normLGFLaw d)`, a.s. `µ̄ = specGMC d γ β g` has the origin
kernel bound with exponent `κ̄ = 2 + α²/2 − αβ`, for every subcritical `γ`, every `d ≥ 2` and every `β < Q`. Inputs: F1 is
block MOM2's `ae_gmcLog_ball_le_rpow` (Lemma A.1(a) at `0`, valid for `β < Q_α = d/α + α/2`, which `β < Q` implies), F3 is
`ae_canonGMC_ball_le_scale` (Lemma A.4). Both carry MOM2's hypothesis `CanonL1PhaseInput` when `α² ≥ d` (only `d = 2`).
`ae_hasOriginKernelBound` transfers it to every normalized LGF (`ae_of_normLGFLaw`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {γ : ℝ}

/-- `κ̄ = 2 + α²/2 − αβ = α(Q − β) > 0` for `β < Q`. -/
theorem SpecEst.kappaBar_pos (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    0 < 2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β := by
  have h1 := hγ.alpha_mul_coupling'
  have h2 := hγ.alpha_pos
  nlinarith

/-- **Lemma B.3 on the canonical field** (blueprint L3, Appendix B): a.s. `HasOriginKernelBound µ̄ κ̄`. -/
theorem ae_hasOriginKernelBound_canon (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d), HasOriginKernelBound (specGMC d γ β g)
      (2 + GMCTilings.alpha d γ ^ 2 / 2 - GMCTilings.alpha d γ * β) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hh := isNormalizedLGF_normLGFLaw hd
  have hα := hγ.alpha_pos
  have hα' := hγ.alpha_lt_sqrt
  have hβQ : β < gmcQ d (GMCTilings.alpha d γ) := hβ.trans_le hγ.coupling_le_gmcQ
  filter_upwards [ae_gmcLog_ball_le_rpow hd hL1 hα hα' hh hβQ 0, ae_canonGMC_ball_le_scale hd hL1 hα hα' hh]
    with g h1 h3
  exact hasOriginKernelBound_of_ballBounds hd hα (SpecEst.kappaBar_pos hγ hβ) hγ.kappaAlpha_pos
    (fun ε hε => by obtain ⟨C, hC⟩ := h1 ε hε; exact ⟨C, fun r hr => hC r hr⟩)
    (fun ε hε => by obtain ⟨C, hC⟩ := h3 ε hε; exact ⟨C, fun s hs r hr y hy => hC s hs r hr y hy⟩)

end LBMHigherDim
