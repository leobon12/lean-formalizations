import LBMHigherDim.GMC.Mart.BallBound
import LBMHigherDim.LBM.Inputs
import LBMHigherDim.Params.Basic

/-!
# `MartApproxInput` (packet LBM-GMC3): Proposition L1.10 and Lemma A.2 for every Gaussian martingale approximation

LBM-ASM's named input `MartApproxInput d α` (`LBMHigherDim/LBM/Inputs.lean`, used only by target `lbm_a3_mart`), proved
for every `d ≥ 2` and every `0 < α < √(2d)` (`martApproxInput`), in particular for the LBM parameter `α = α(d, γ)` of every
subcritical `γ` (`martApproxInput_of_subcritical`, the field `martApprox` of LBM-ASM's input bundle):
* a.s. vague convergence `µ_{h,α,(n)} → Ψ_α(h)` (`IsGaussMartApprox.ae_isVagueLimitSeq_martGMC`);
* the ball bound uniformly in `n` (`IsGaussMartApprox.ae_ballBound_martGMC`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-- **`MartApproxInput d α` for every `d ≥ 2` and every subcritical GMC parameter `0 < α < √(2d)`** (blueprint L1,
Proposition L1.10 and Lemma A.2 uniformly in `n`, for every Gaussian martingale approximation, Definition L1.10a). -/
theorem martApproxInput (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) :
    MartApproxInput.{u} d α := by
  intro Ω _ P _ h ℱ hn hh happ
  have hα2 : α ^ 2 < 2 * (d : ℝ) := by
    calc α ^ 2 < Real.sqrt (2 * (d : ℝ)) ^ 2 := by gcongr
      _ = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  filter_upwards [happ.ae_isVagueLimitSeq_martGMC hd hh hα hα2, happ.ae_ballBound_martGMC hd hh hα hα'] with ω h1 h2
  exact ⟨h1, h2⟩

/-- `MartApproxInput` at the LBM parameter `α(d, γ)` of every subcritical `γ` (the field `martApprox` of the input
bundle of `LBMHigherDim/LBM/Main.lean`). -/
theorem martApproxInput_of_subcritical {γ : ℝ} (hγ : Subcritical d γ) :
    MartApproxInput.{u} d (GMCTilings.alpha d γ) :=
  martApproxInput hγ.two_le hγ.alpha_pos (hγ.alpha_lt_two.trans_le (two_le_sqrt_two_mul hγ.two_le))

end LBMHigherDim
