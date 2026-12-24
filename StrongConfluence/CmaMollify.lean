import StrongConfluence.CmaIdentify
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Mollifiers on the Fourier side

`cv ρ f = ρ ⋆ f`, `FT (ρ ⋆ f) = FT ρ · FT f` (`FT_cv`); bump functions `ρ_n` of integral `1` with shrinking supports and `FT ρ_n → 1` (`exists_mollifiers`); `m_n u → u` in `L²` for bounded multipliers `m_n → 1` (`tendsto_mul_eLpNorm`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology FourierTransform Metric
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open scoped ENNReal ContDiff Pointwise

namespace StrongConfluence.Cma

variable {d : ℕ}

/-- `(ρ ⋆ f)(x) = ∫ ρ(y) f(x-y) dy`. -/
def cv (ρ f : Rd d → ℝ) : Rd d → ℝ := MeasureTheory.convolution ρ f (ContinuousLinearMap.mul ℝ ℝ) volume

theorem cv_apply (ρ f : Rd d → ℝ) (x : Rd d) : cv ρ f x = ∫ y, ρ (x - y) * f y := by
  rw [cv, MeasureTheory.convolution_eq_swap]; rfl

theorem FT_cv {ρ f : Rd d → ℝ} (hρ : Integrable ρ) (hf : Integrable f) (ζ : Rd d) : FT (cv ρ f) ζ = FT ρ ζ * FT f ζ := by
  have h := Real.fourier_mul_convolution_eq (hρ.ofReal (𝕜 := ℂ)) (hf.ofReal (𝕜 := ℂ)) ζ
  refine Eq.trans ?_ h
  unfold FT
  refine congrArg (fun g : Rd d → ℂ => 𝓕 g ζ) (funext fun x => ?_)
  simp only [cv, MeasureTheory.convolution, ContinuousLinearMap.mul_apply']
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]; rfl

/-! ## The mollifiers -/

/-- A bump function with support in the ball of radius `δ`, of integral `1`. -/
theorem exists_mollifiers (d : ℕ) : ∃ ρ : ℕ → Rd d → ℝ, (∀ n, ContDiff ℝ ∞ (ρ n)) ∧ (∀ n, HasCompactSupport (ρ n)) ∧ (∀ n x, 0 ≤ ρ n x) ∧ (∀ n, ∫ x, ρ n x = 1) ∧
    (∀ (n : ℕ) (x : Rd d), 1 / ((n : ℝ) + 1) ≤ ‖x‖ → ρ n x = 0) ∧ ∀ ζ, Tendsto (fun n => FT (ρ n) ζ) atTop (𝓝 1) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  let b : ℕ → ContDiffBump (0 : Rd d) := fun n => ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), half_pos (hpos n), half_lt_self (hpos n)⟩
  refine ⟨fun n => (b n).normed volume, fun n => (b n).contDiff_normed, fun n => (b n).hasCompactSupport_normed, fun n x => (b n).nonneg_normed x, fun n => (b n).integral_normed,
    fun n x hx => ?_, fun ζ => ?_⟩
  · refine Function.notMem_support.1 fun h => ?_
    rw [(b n).support_normed_eq, mem_ball_zero_iff] at h
    exact absurd h (not_lt.2 hx)
  · have hg : Continuous fun x : Rd d => ((Real.fourierChar (inner ℝ x ζ) : Circle) : ℂ) := by fun_prop
    have h := _root_.ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure (Rd d))) (φ := b) (l := atTop) tendsto_one_div_add_atTop_nhds_zero_nat hg 0
    simp only [inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one] at h
    refine h.congr fun n => ?_
    simp only [MeasureTheory.convolution, FT, Real.fourier_eq, ContinuousLinearMap.lsmul_apply, zero_sub, inner_neg_left, Circle.smul_def, smul_eq_mul, Complex.real_smul, mul_comm]

/-- `m_n u → u` in `L²(μ)` if `|m_n| ≤ 1` and `m_n → 1` pointwise. -/
theorem tendsto_mul_eLpNorm {μ : Measure (Rd d)} {m : ℕ → Rd d → ℂ} (hm : ∀ n, Continuous (m n)) (h1 : ∀ n ζ, ‖m n ζ‖ ≤ 1) (hl : ∀ ζ, Tendsto (fun n => m n ζ) atTop (𝓝 1))
    {u : Rd d → ℂ} (hu : MemLp u 2 μ) : Tendsto (fun n => eLpNorm (m n * u - u) 2 μ) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence' (μ := μ) (F := fun n ζ => ‖(m n * u - u) ζ‖ₑ ^ (2 : ℝ)) (f := fun _ => 0) (fun ζ => 4 * ‖u ζ‖ₑ ^ (2 : ℝ))
    (fun n => (((hm n).aestronglyMeasurable.mul hu.1).sub hu.1).enorm.pow_const _) (fun n => ae_of_all _ fun ζ => ?_) ?_ (ae_of_all _ fun ζ => ?_)
  · rw [lintegral_zero] at h
    have h2 := h.ennrpow_const (1 / (2 : ℝ))
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    refine h2.congr fun n => ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  · have h3 : ‖(m n * u - u) ζ‖ₑ ≤ 2 * ‖u ζ‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖(m n * u - u) ζ‖ ≤ ‖m n ζ * u ζ‖ + ‖u ζ‖ := norm_sub_le _ _
        _ ≤ 1 * ‖u ζ‖ + ‖u ζ‖ := by rw [norm_mul]; gcongr; exact h1 n ζ
        _ = 2 * ‖u ζ‖ := by ring
    calc ‖(m n * u - u) ζ‖ₑ ^ (2 : ℝ) ≤ (2 * ‖u ζ‖ₑ) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h3 (by norm_num)
      _ = 4 * ‖u ζ‖ₑ ^ (2 : ℝ) := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; norm_num
  · rw [lintegral_const_mul'' _ (hu.1.enorm.pow_const _)]
    refine ENNReal.mul_ne_top (by norm_num) ?_
    have := (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hu.2).ne
    simpa only [ENNReal.toReal_ofNat] using this
  · have h4 : Tendsto (fun n => (m n * u - u) ζ) atTop (𝓝 0) := by simpa using ((hl ζ).mul_const (u ζ)).sub_const (u ζ)
    have h5 := h4.enorm.ennrpow_const (2 : ℝ)
    rwa [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at h5

end StrongConfluence.Cma
