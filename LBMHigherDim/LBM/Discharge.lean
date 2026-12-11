import LBMHigherDim.LBM.Kato
import LBMHigherDim.GMC.Moments.BallBoundGS
import LBMHigherDim.GMC.L1Phase.Closed
import LBMHigherDim.GMC.L1Phase.IsGMCOf

/-!
# Discharging the GMC inputs of the assembly (round r2)

* `gsClosureInput_of_sq_lt_two_mul`: LBM-MOM2's `GSClosureInput d α` on the whole subcritical range `α² < 2d`, by MOM2's proof of
  `gsClosureInput_of_sq_lt` with LBM-GMC1's `IsCovField.wickGMC_L1` (closed Gram–Schmidt martingale in the `L¹` phase) in place
  of GMC2's `wickGMC_L2`.
* `Subcritical.alpha_sq_lt_two_mul`: `α² < 2d`, so GMC1's `canonL1PhaseInput` applies.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem _root_.LBMHigherDim.Subcritical.alpha_sq_lt_two_mul {γ : ℝ} (hγ : Subcritical d γ) :
    GMCTilings.alpha d γ ^ 2 < 2 * (d : ℝ) := by
  have h0 : (0 : ℝ) ≤ 2 * d := by positivity
  have h1 := pow_lt_pow_left₀ hγ.alpha_lt_sqrt hγ.alpha_pos.le (two_ne_zero)
  rwa [Real.sq_sqrt h0] at h1

/-- **`GSClosureInput d α` for every `α² < 2d`** (MOM2's argument, GMC1's `wickGMC_L1`). -/
theorem gsClosureInput_of_sq_lt_two_mul (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < 2 * d) : GSClosureInput d α := by
  intro Ω _ P _ h hh f hf hfc hf0 n
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  set F : Rd d → ℝ := fun x => f x * gmcWeight d α x with hFdef
  have hF : Continuous F := hf.mul (continuous_gmcWeight hd α)
  have hFc : HasCompactSupport F := hfc.mul_right
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (hf0 x) (gmcWeight_pos d α x).le
  obtain ⟨-, hcond, -⟩ := GMCTilings.IsCovField.wickGMC_L1 hd hc hα hF hFc hF0
  have e1 : ∀ ω, ∫ x, f x ∂(gsGMC α n (h ω)) = (wickMass α n (h ω) F).toReal := fun ω => by
    rw [integral_gsGMC_eq, integral_gsWick_eq_toReal_wickMass α n (h ω) hF.measurable hF0]
  have e2 : (fun ω => ∫ x, f x ∂(canonGMC α (h ω))) =ᵐ[P] fun ω => ∫ x, F x ∂(wickGMC α (h ω)) := by
    filter_upwards [hh.2] with ω hω
    rw [canonGMC_of_sphereAvg_eq_zero α hω, integral_withDensity_eq_integral_toReal_smul
      (measurable_gmcWeight d α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hFdef]
    rw [ENNReal.toReal_ofReal (gmcWeight_pos d α x).le, smul_eq_mul, mul_comm]
  simp_rw [e1]
  exact (hcond n).trans (condExp_congr_ae e2.symm)

end LBMHigherDim
