import LBMHigherDim.PCAF.Rate

/-!
# Covariance of the clock (blueprint L2, Theorem L2.10(g))

* `pcafClock_isoPath`: `F^ν_t(z + Oω) = F^{ν(z+O·)}_t(ω)` for every path (`O` a linear isometry; `ν(z+O·)` is
  `isoMeasure z O ν = ν.map (O⁻¹(· − z))`);
* `pcafClock_smul`: `F^{λν} = λ F^ν` for every path;
* `ae_pcafClock_scale` (scaling): for every `x`, `P_x`-a.s., `F^ν_{c²t}(ω) = F^{ν^{[c]}}_t(c⁻¹(ω(c²·) − z))` for all `t`, with
  GMCTilings' `scaleMeasure z c ν = c^{2−d} ν(z + c ·)` and `scalePath z c`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-- The path `z + Oω`. -/
noncomputable def isoPath (z : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d) (ω : BrownianPath d) : BrownianPath d :=
  ⟨fun t => z + O (ω t), by fun_prop⟩

@[simp] theorem isoPath_apply (z : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d) (ω : BrownianPath d) (t : ℝ≥0) :
    isoPath z O ω t = z + O (ω t) := rfl

/-- `ν(z + O ·)`. -/
noncomputable def isoMeasure (z : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d) (ν : Measure (Euc d)) : Measure (Euc d) :=
  ν.map fun y => O.symm (y - z)

theorem mollTest_iso {ε : ℝ} (hε : 0 < ε) (z : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d) (y w : Euc d) :
    mollTest ε (z + O y) w = mollTest ε y (O.symm (w - z)) := by
  rw [mollTest_apply_eq hε, mollTest_apply_eq hε]
  congr 1
  refine rhoM_eq_of_norm_eq ?_
  rw [norm_smul, norm_smul]
  congr 1
  have : O.symm (w - z) - y = O.symm (w - (z + O y)) := by
    rw [map_sub, map_sub, map_add, LinearIsometryEquiv.symm_apply_apply]; abel
  rw [this, LinearIsometryEquiv.norm_map]

theorem mollDens_isoMeasure {ε : ℝ} (hε : 0 < ε) (z : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d) (ν : Measure (Euc d))
    (y : Euc d) : mollDens ν ε (z + O y) = mollDens (isoMeasure z O ν) ε y := by
  unfold mollDens isoMeasure
  have hm : Measurable fun w : Euc d => O.symm (w - z) := by fun_prop
  rw [integral_map hm.aemeasurable (mollTest ε y).continuous.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun w => mollTest_iso hε z O y w)

theorem clockApprox_isoPath {ε : ℝ} (hε : 0 < ε) (z : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d) (ν : Measure (Euc d))
    (ω : BrownianPath d) (t : ℝ≥0) :
    clockApprox ν ε (isoPath z O ω) t = clockApprox (isoMeasure z O ν) ε ω t := by
  unfold clockApprox
  refine intervalIntegral.integral_congr fun u _ => ?_
  exact mollDens_isoMeasure hε z O ν (ω u.toNNReal)

/-- **Theorem L2.10(g), translation and rotation**: `F^ν_t(z + Oω) = F^{ν(z+O·)}_t(ω)` for every path and time. -/
theorem pcafClock_isoPath (z : Euc d) (O : Euc d ≃ₗᵢ[ℝ] Euc d) (ν : Measure (Euc d)) (ω : BrownianPath d) (t : ℝ≥0) :
    pcafClock ν (isoPath z O ω) t = pcafClock (isoMeasure z O ν) ω t := by
  unfold pcafClock
  congr 1; funext k; congr 1
  exact clockApprox_isoPath (dyadic_pos k) z O ν ω t

/-- **Theorem L2.10(g), linearity**: `F^{λν} = λ F^ν` for every path and time (`λ < ∞`). -/
theorem pcafClock_smul {c : ℝ≥0∞} (hc : c ≠ ⊤) (ν : Measure (Euc d)) (ω : BrownianPath d) (t : ℝ≥0) :
    pcafClock (c • ν) ω t = c * pcafClock ν ω t := by
  unfold pcafClock
  rw [← ENNReal.limsup_const_mul_of_ne_top hc]
  congr 1; funext k
  have : clockApprox (c • ν) ((1 / 2) ^ k) ω t = c.toReal * clockApprox ν ((1 / 2) ^ k) ω t := by
    unfold clockApprox
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact mollDens_smul c ν _ _
  rw [this, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]

/-- **Theorem L2.10(g), scaling**: for every `x`, `P_x`-a.s., `F^ν_{c²t}(ω) = F^{ν^{[c]}}_t(c⁻¹(ω(c²·) − z))` for all `t`. -/
theorem ae_pcafClock_scale (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d) (hG : GreenBallFacts d)
    {ν : Measure (Euc d)} (hν : IsKatoPB ν) {c : ℝ≥0} (hc : 0 < c) (z x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t : ℝ≥0, pcafClock ν ω (c ^ 2 * t) = pcafClock (scaleMeasure z c ν) (scalePath z c ω) t := by
  filter_upwards [ae_tendsto_clockApprox_geometric hd hMk hOcc hG hν (r := c) (by exact_mod_cast hc) x] with ω hω t
  unfold pcafClock
  have e : ∀ k : ℕ, ENNReal.ofReal (clockApprox (scaleMeasure z c ν) ((1 / 2) ^ k) (scalePath z c ω) t) =
      ENNReal.ofReal (clockApprox ν (c * (1 / 2) ^ k) ω (c ^ 2 * t)) := fun k => by
    rw [clockApprox_scale ν hc (dyadic_pos k) z ω t]
  simp_rw [e]
  have := (hω (c ^ 2 * t)).limsup_eq
  unfold pcafClock at this
  rw [this]

end LBMHigherDim.PCAF
