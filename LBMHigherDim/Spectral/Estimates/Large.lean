import LBMHigherDim.Spectral.Estimates.Small

/-!
# Block SPEC, part 2: Lemma L3.11, the deterministic reduction (blueprint L3, `d = 2`, large times)

`lintegral_large_time_le_J`: for `ν ∈ 𝒦_pb`, `d ≥ 2`, `χ > 0`,
`∫_1^∞ E_{0,0,t}[ψ_χ(F_t)] p_t(0,0) dt ≤ K ∫_1^∞ E_0[min(1, F_{t/2}^{−1})] dt/t`
(with `u = t/2` the right side is the blueprint's `J = ∫_{1/2}^∞ E_0[min(1,F_u^{−1})] du/u`), by Step 1 of Lemma 5.20
(`lintegral_bridge_psi_le`), `ψ_χ(v) ≤ C min(1, 1/v)` and `p_t(0,0) ≤ 1/t` for `t ≥ 1`. Hence the only probabilistic input of
Lemma L3.11 is `J < ∞` a.s. (blueprint: "It therefore suffices to show that P-a.s. J < ∞"), which is where NEG enters.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

namespace SpecEst

/-- `ψ_χ(F) ≤ C min(1, F^{−1})` in `[0,∞]`, `C = max(χ^χ, (χ+1)^{χ+1})`, `χ > 0`. -/
theorem psiChi_le_min_inv {χ : ℝ} (hχ : 0 < χ) (F : ℝ≥0∞) :
    psiChi χ F.toReal ≤ ENNReal.ofReal (max (χ ^ χ) ((χ + 1) ^ (χ + 1))) * min 1 F⁻¹ := by
  set C := max (χ ^ χ) ((χ + 1) ^ (χ + 1)) with hC
  by_cases hFt : F = ⊤
  · rw [hFt, ENNReal.toReal_top]; unfold psiChi; rw [Real.zero_rpow hχ.ne', zero_mul, ENNReal.ofReal_zero]
    exact bot_le
  set v := F.toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have h1 : psiChi χ v ≤ ENNReal.ofReal C :=
    (psiChi_le_const hχ hv0).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  rcases le_or_gt v 1 with hv1 | hv1
  · have : min 1 F⁻¹ = 1 := by
      refine min_eq_left ?_
      rw [ENNReal.one_le_inv]
      calc F = ENNReal.ofReal v := (ENNReal.ofReal_toReal hFt).symm
        _ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hv1
    rw [this, mul_one]; exact h1
  · have hvpos : 0 < v := by linarith
    have hF : F = ENNReal.ofReal v := (ENNReal.ofReal_toReal hFt).symm
    have hinv : F⁻¹ = ENNReal.ofReal v⁻¹ := by rw [hF, ENNReal.ofReal_inv_of_pos hvpos]
    have hmin : min 1 F⁻¹ = ENNReal.ofReal v⁻¹ := by
      rw [hinv]; refine min_eq_right ?_
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hv1.le)
    rw [hmin, ← ENNReal.ofReal_mul (by positivity)]
    unfold psiChi
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := psiChi_le_const (show 0 < χ + 1 by linarith) hv0
    unfold psiChi at h2
    have h3 : v ^ (χ + 1) * Real.exp (-v) ≤ (χ + 1) ^ (χ + 1) := by
      have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2; exact this
    have e : v ^ χ * Real.exp (-v) = v ^ (χ + 1) * Real.exp (-v) * v⁻¹ := by
      rw [Real.rpow_add hvpos, Real.rpow_one]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (h3.trans (le_max_right _ _)) (by positivity)

end SpecEst

open SpecEst

variable {ν : Measure (Euc d)}

/-- **Lemma L3.11, deterministic reduction** (blueprint L3): for `ν ∈ 𝒦_pb`, `d ≥ 2`, `χ > 0`, the large-time part of
`m_{ν,χ}(0)` is at most a constant times `∫_1^∞ E_0[min(1, F_{t/2}^{−1})] dt/t`. -/
theorem lintegral_large_time_le_J (hd : 2 ≤ d) (hν : IsKatoPB ν) {χ : ℝ} (hχ : 0 < χ) :
    ∫⁻ t in Ioi (1 : ℝ), (∫⁻ ω, psiChi χ (pcafClock ν ω t.toNNReal).toReal ∂(bridge (0 : Euc d) 0 t.toNNReal)) *
        ENNReal.ofReal (heat t (0 : Euc d) 0) ≤
      ENNReal.ofReal (2 ^ χ) * 2 * ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) *
        ENNReal.ofReal (max (χ ^ χ) ((χ + 1) ^ (χ + 1))) *
        ∫⁻ t in Ioi (1 : ℝ), (∫⁻ ω, min 1 (pcafClock ν ω (t.toNNReal / 2))⁻¹ ∂(bm (0 : Euc d))) *
          ENNReal.ofReal t⁻¹ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set K₀ := ENNReal.ofReal (2 ^ χ) * 2 * ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) with hK₀
  set C := ENNReal.ofReal (max (χ ^ χ) ((χ + 1) ^ (χ + 1))) with hC
  rw [← lintegral_const_mul' _ _ (by simp [hK₀, hC, ENNReal.mul_eq_top])]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have ht1 : (1 : ℝ) < t := ht
  have ht0 : 0 < t := by linarith
  have hτ : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht0
  have hheat : ENNReal.ofReal (heat t (0 : Euc d) 0) ≤ ENNReal.ofReal t⁻¹ := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [heat_self]
    have hb : 1 ≤ 2 * Real.pi * t := by nlinarith [Real.pi_gt_three]
    calc (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ (2 * Real.pi * t) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb (by linarith)
      _ = (2 * Real.pi * t)⁻¹ := Real.rpow_neg_one _
      _ ≤ t⁻¹ := inv_anti₀ ht0 (by nlinarith [Real.pi_gt_three])
  have hin : ∫⁻ ω, psiChi χ (pcafClock ν ω (t.toNNReal / 2)).toReal ∂(bm (0 : Euc d)) ≤
      C * ∫⁻ ω, min 1 (pcafClock ν ω (t.toNNReal / 2))⁻¹ ∂(bm (0 : Euc d)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ω => psiChi_le_min_inv hχ _
  calc (∫⁻ ω, psiChi χ (pcafClock ν ω t.toNNReal).toReal ∂(bridge (0 : Euc d) 0 t.toNNReal)) *
        ENNReal.ofReal (heat t (0 : Euc d) 0)
      ≤ (K₀ * (C * ∫⁻ ω, min 1 (pcafClock ν ω (t.toNNReal / 2))⁻¹ ∂(bm (0 : Euc d)))) * ENNReal.ofReal t⁻¹ :=
        mul_le_mul' ((lintegral_bridge_psi_le hν hχ 0 hτ).trans (mul_le_mul' le_rfl hin)) hheat
    _ = K₀ * C * ((∫⁻ ω, min 1 (pcafClock ν ω (t.toNNReal / 2))⁻¹ ∂(bm (0 : Euc d))) * ENNReal.ofReal t⁻¹) := by
        ring

end LBMHigherDim
