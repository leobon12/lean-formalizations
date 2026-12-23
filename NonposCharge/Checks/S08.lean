import NonposCharge.Defs.S08

/-!
# Checks for the definitions of Section 8

* `ouSemi_const`, `ouSemi_zero`: `P_u 1 = 1`, `P_0 f = f`.
* `gaussV_const`: `V = |c|²` for a constant field `M = c`, as the formula in the text gives.
* `nearMin_mono`: `𝔊_δ` increases with `δ`.
* `gCap_le`: `g ≤ log 2 + s/2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge

theorem ouSemi_const {N : ℕ} (u c : ℝ) : ouSemi u (fun _ : GSpace N => c) = fun _ => c := by
  funext x; simp [ouSemi]

theorem ouSemi_zero {N : ℕ} (f : GSpace N → ℝ) : ouSemi 0 f = f := by
  funext x; simp [ouSemi]

/-- For a constant vector field `V = 2 ∫_0^∞ e^{-2u} |c|² du = |c|²`. -/
theorem gaussV_const {N : ℕ} (c : GSpace N) : gaussV (fun _ => c) = ENNReal.ofReal (‖c‖ ^ 2) := by
  have h1 : ∀ i, eLpNorm (fun _ : GSpace N => c i) 2 (stdGaussian (GSpace N)) ^ 2 = ENNReal.ofReal (c i ^ 2) := fun i => by
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have h2 : ∑ i, ENNReal.ofReal (c i ^ 2) = ENNReal.ofReal (‖c‖ ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have h3 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * u)) = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by norm_num) 0)
      (Eventually.of_forall fun u => (Real.exp_pos _).le), integral_exp_mul_Ioi (by norm_num)]
    norm_num
  simp only [gaussV, ouSemi_const, h1, h2]
  rw [lintegral_mul_const _ (by fun_prop), h3, ← mul_assoc]
  have : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [this, one_mul]

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem nearMin_mono (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (f : ℕ → Space d → ℝ) {δ δ' : ℝ} (h : δ ≤ δ') :
    S.nearMin ξ η a M f δ ⊆ S.nearMin ξ η a M f δ' := fun _ hG =>
  ⟨hG.1, hG.2.1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl), hG.2.2⟩

theorem gCap_le (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (f : ℕ → Space d → ℝ) :
    S.gCap ξ η a M f ≤ Real.log 2 + S.sN ξ η M.n / 2 := min_le_right _ _

end NonposCharge
