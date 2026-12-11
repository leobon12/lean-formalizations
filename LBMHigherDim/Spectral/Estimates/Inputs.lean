import LBMHigherDim.Spectral.Estimates.Field
import LBMHigherDim.Spectral.Diverge
import LBMHigherDim.LBM.Increase
import LBMHigherDim.LBM.Inputs

/-!
# Block SPEC, part 2: discharged inputs and the named inputs that remain (packet LBM-SPEC2)

Discharged here (from landed blocks):
* `originBallBoundInput`: SPEC1's `OriginBallBoundInput d α` (Lemma A.4) is block MOM2's `ae_canonGMC_ball_le_scale`;
* `gmcStrictMonoInput`: SPEC1's `GMCStrictMonoInput d γ` (Theorem 5.12 (B3) for `µ_{h,α}`) is LBM-ASM's
  `ae_strictMono_pcafClock` (with `momFieldFacts`).

Named inputs (exact statements; the reasons are in `planning/reports/LBM-SPEC2.md`):
* `SpecKernelStatement d`: blueprint L3, Lemma 5.16 and Corollary L3.9(b) for a measure satisfying Hypothesis L2A.1
  (packet LBM-SPEC1's `Kernel`, not on disk when this packet ran);
* `HeatKernelInput d` (LBM-ASM's name; Proposition 2.5 / Theorem L2A.11(b), packet LBM-L2A);
* GMC1's `CanonL1PhaseInput` (only for `α² ≥ d`, i.e. `d = 2`), MOM3's `NEGStatement` (only for `d = 2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- SPEC1's `OriginBallBoundInput` (Lemma A.4 on the canonical field) holds: it is MOM2's `ae_canonGMC_ball_le_scale`. -/
theorem originBallBoundInput (hd : 2 ≤ d) {α : ℝ} (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α) (hα : 0 < α)
    (hα' : α < Real.sqrt (2 * d)) : OriginBallBoundInput d α := by
  have := isProbabilityMeasure_normLGFLaw hd
  exact ae_canonGMC_ball_le_scale hd hL1 hα hα' (isNormalizedLGF_normLGFLaw hd)

/-- SPEC1's `GMCStrictMonoInput` (Theorem 5.12 (B3) for `µ_{h,α}`) holds: it is LBM-ASM's `ae_strictMono_pcafClock`. -/
theorem gmcStrictMonoInput {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) :
    GMCStrictMonoInput d γ :=
  ae_strictMono_pcafClock hγ (momFieldFacts hγ.two_le) hL1

/-- **Lemma 5.16 and Corollary L3.9(b)** (blueprint L3) for a measure `ν` satisfying Hypothesis L2A.1: `k_ψ` is Borel and
is a density of `∫ ψ(t) P̄_t(x,·) dt` with respect to `ν`, and for every Borel heat kernel `p̄` of the LBM of `ν`, for each
`x`, `∫ t^χ e^{−t} p̄_t(x,y) dt = m_{ν,χ}(x,y)` for `ν`-a.e. `y` and all `χ ≥ 0`. (Packet LBM-SPEC1; not on disk.) -/
def SpecKernelStatement (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), IsTCMeasure ν →
    (∀ (x : Euc d) (ψ : ℝ → ℝ≥0∞) (f : Euc d → ℝ≥0∞), Measurable ψ → Measurable f →
        Measurable (Function.uncurry (psiKernel ν ψ)) ∧
        ∫⁻ t in Ioi (0 : ℝ), ψ t * lbmSemigroup ν t.toNNReal f x = ∫⁻ y, f y * psiKernel ν ψ x y ∂ν) ∧
    ∀ p : ℝ × Euc d × Euc d → ℝ≥0, Measurable p →
      (∀ t : ℝ≥0, 0 < t → ∀ x, (lbmLawFrom ν x).map (fun q => q.path t) =
        ν.withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞)) →
      ∀ x, ∀ᵐ y ∂ν, ∀ χ : ℝ, 0 ≤ χ →
        ∫⁻ t in Ioi (0 : ℝ), psiChi χ t * (p (t, x, y) : ℝ≥0∞) = specMoment ν χ x y

end LBMHigherDim
