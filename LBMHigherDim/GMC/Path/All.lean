import LBMHigherDim.GMC.Path.Input
import LBMHigherDim.GMC.L1Phase.IsGMCOf
import LBMHigherDim.GMC.L1Phase.FirstMoment
import LBMHigherDim.GMC.Moments.FieldFacts
import LBMHigherDim.LBM.Kato

/-!
# `PathGMCInput d α` for every subcritical `γ` (blueprint L1, Props L1.13, L1.14; ruling L47)

The one-line discharge of LBM-PGMC's three inputs for `α = alpha d γ`, `γ` subcritical, every `d ≥ 2`:
* (N1) `CanonIsGMCOfInput d α` — GMC1's `canonIsGMCOfInput_of_sq_lt_two_mul` (`α² < 2d`);
* `CanonFirstMoment d α` — GMC1's `lintegral_canonGMC_apply_of_sq_lt_two_mul` on `(normLGFLaw d, id)`;
* `CanonKatoInput d α` — LBM-ASM's `ae_isKatoPB_lbmGMC` (Lemma 5.8) on `(normLGFLaw d, id)`, with MOM's `momFieldFacts`
  and GMC1's `canonL1PhaseInput`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace LBMHigherDim

open HigherDimLQGMetric

variable {d : ℕ}

/-- `α² < 2d` for `α = alpha d γ`, `γ` subcritical. -/
private theorem alpha_sq_lt_two_mul_of_subcritical {γ : ℝ} (hγ : Subcritical d γ) :
    GMCTilings.alpha d γ ^ 2 < 2 * (d : ℝ) := by
  have h0 : (0 : ℝ) ≤ 2 * d := by positivity
  have h1 := pow_lt_pow_left₀ hγ.alpha_lt_sqrt hγ.alpha_pos.le (two_ne_zero)
  rwa [Real.sq_sqrt h0] at h1

/-- **`PathGMCInput d α` for every subcritical `γ`, `α = alpha d γ`, every `d ≥ 2`** (blueprint L1, Props L1.13 (4),
L1.14 (b) and the path form used by Lemma L6.13 (d); ruling L47). -/
theorem pathGMCInput_all {γ : ℝ} (hγ : Subcritical d γ) : PathGMCInput d (GMCTilings.alpha d γ) := by
  have hd := hγ.two_le
  have hα2 := alpha_sq_lt_two_mul_of_subcritical hγ
  have := (normLGFLaw_spec d hd).1
  refine pathGMCInput hd (canonIsGMCOfInput_of_sq_lt_two_mul hd hγ.alpha_pos hα2)
    (fun A hA => lintegral_canonGMC_apply_of_sq_lt_two_mul hd hα2 (isNormalizedLGF_normLGFLaw hd) hA) ?_
  exact ae_isKatoPB_lbmGMC hγ (momFieldFacts hd)
    (fun _ => canonL1PhaseInput hd hγ.alpha_pos hα2) (isNormalizedLGF_normLGFLaw hd)

end LBMHigherDim
