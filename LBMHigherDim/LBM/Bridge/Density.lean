import LBMHigherDim.LBM.Inputs
import LBMHigherDim.PCAF.Reversal
import LBMHigherDim.Brownian.BridgeDensity

/-!
# Theorem 5.15, transfer tools: (AC) and (Rev) for sets and functions (blueprint L2, §Brownian bridges)

* `lintegral_bridge_eq`: (AC) for `𝓕⁰_s`-measurable `G ≥ 0`, `s < t`: `E_{x,y,t}[G] = E_x[G p_{t−s}(B_s,y)/p_t(x,y)]`;
* `lintegral_bridge_le`, `bridge_le`, `bridge_null`: the density is at most `bridgeConst s t x y =
  (2π(t−s))^{−d/2}/p_t(x,y)`, so `𝓕⁰_s`-events inherit smallness (or nullity) from `P_x`;
* `bridge_revPath_preimage`, `lintegral_bridge_revPath`: (Rev), `ω̂^t` has law `P_{y,x,t}` under `P_{x,y,t}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.BridgeClock

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **(AC) for functions** (blueprint L2, §Brownian bridges; L3 (Br1)): for `s < t` and `𝓕⁰_s`-measurable `G ≥ 0`,
`E_{x,y,t}[G] = E_x[G p_{t−s}(B_s,y)/p_t(x,y)]`. -/
theorem lintegral_bridge_eq (x y : Euc d) {s t : ℝ≥0} (hst : s < t) {G : BrownianPath d → ℝ≥0∞}
    (hG : Measurable[pathSigma d s] G) :
    ∫⁻ ω, G ω ∂(bridge x y t) = ∫⁻ ω, G ω * ENNReal.ofReal (heat (t - s) (ω s) y / heat t x y) ∂(bm x) := by
  have hm : pathSigma d s ≤ (inferInstance : MeasurableSpace (BrownianPath d)) := pathSigma_le d s
  have hev : Measurable[pathSigma d s] fun ω : BrownianPath d => ω s := measurable_eval_pathSigma le_rfl
  have hh : Measurable fun z : Euc d => ENNReal.ofReal (heat (t - s) z y / heat t x y) := by
    have := (measurable_heat_uncurry ((t : ℝ) - s)).comp (measurable_id.prodMk (measurable_const (a := y)))
    exact ENNReal.measurable_ofReal.comp (this.div_const _)
  set D : BrownianPath d → ℝ≥0∞ := fun ω => ENNReal.ofReal (heat (t - s) (ω s) y / heat t x y) with hD
  have hDm : Measurable[pathSigma d s] D := hh.comp hev
  have htrim : (bridge x y t).trim hm = ((bm x).withDensity D).trim hm := by
    refine @Measure.ext _ (pathSigma d s) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA)]
    exact bridge_eq_withDensity' x y hst hA
  calc ∫⁻ ω, G ω ∂(bridge x y t) = ∫⁻ ω, G ω ∂((bridge x y t).trim hm) := (lintegral_trim hm hG).symm
    _ = ∫⁻ ω, G ω ∂(((bm x).withDensity D).trim hm) := by rw [htrim]
    _ = ∫⁻ ω, G ω ∂((bm x).withDensity D) := lintegral_trim hm hG
    _ = ∫⁻ ω, D ω * G ω ∂(bm x) :=
        lintegral_withDensity_eq_lintegral_mul _ (hDm.mono hm le_rfl) (hG.mono hm le_rfl)
    _ = _ := by simp_rw [mul_comm (D _)]; rfl

/-- The uniform bound `(2π(t−s))^{−d/2}/p_t(x,y)` on the bridge density on `𝓕⁰_s`. -/
noncomputable def bridgeConst (s t : ℝ≥0) (x y : Euc d) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi * ((t : ℝ) - s)) ^ (-(d : ℝ) / 2) / heat t x y)

theorem bridgeConst_ne_top (s t : ℝ≥0) (x y : Euc d) : bridgeConst s t x y ≠ ⊤ := ENNReal.ofReal_ne_top

theorem density_le_bridgeConst (x y z : Euc d) {s t : ℝ≥0} (hst : s < t) :
    ENNReal.ofReal (heat (t - s) z y / heat t x y) ≤ bridgeConst s t x y := by
  have htR : (0 : ℝ) < t := by exact_mod_cast lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hst
  have hts : (0 : ℝ) < (t : ℝ) - s := sub_pos.mpr (by exact_mod_cast hst)
  refine ENNReal.ofReal_le_ofReal ?_
  exact div_le_div_of_nonneg_right (heat_le hts z y) (heat_pos htR x y).le

/-- (AC), upper bound for functions: `E_{x,y,t}[G] ≤ bridgeConst · E_x[G]` for `𝓕⁰_s`-measurable `G ≥ 0`, `s < t`. -/
theorem lintegral_bridge_le (x y : Euc d) {s t : ℝ≥0} (hst : s < t) {G : BrownianPath d → ℝ≥0∞}
    (hG : Measurable[pathSigma d s] G) :
    ∫⁻ ω, G ω ∂(bridge x y t) ≤ bridgeConst s t x y * ∫⁻ ω, G ω ∂(bm x) := by
  rw [lintegral_bridge_eq x y hst hG, ← lintegral_const_mul' _ _ (bridgeConst_ne_top s t x y)]
  refine lintegral_mono fun ω => ?_
  rw [mul_comm (bridgeConst s t x y)]
  exact mul_le_mul' le_rfl (density_le_bridgeConst x y (ω s) hst)

/-- (AC), upper bound for events: `P_{x,y,t}(A) ≤ bridgeConst · P_x(A)` for `A ∈ 𝓕⁰_s`, `s < t`. -/
theorem bridge_le (x y : Euc d) {s t : ℝ≥0} (hst : s < t) {A : Set (BrownianPath d)}
    (hA : MeasurableSet[pathSigma d s] A) : bridge x y t A ≤ bridgeConst s t x y * bm x A := by
  have hi : Measurable[pathSigma d s] (A.indicator (1 : BrownianPath d → ℝ≥0∞)) :=
    Measurable.indicator (m := pathSigma d s) measurable_const hA
  have h := lintegral_bridge_le x y hst hi
  rwa [lintegral_indicator_one (pathSigma_le d s _ hA), lintegral_indicator_one (pathSigma_le d s _ hA)] at h

/-- (AC), null events: a `P_x`-null event in `𝓕⁰_s`, `s < t`, is `P_{x,y,t}`-null. -/
theorem bridge_null (x y : Euc d) {s t : ℝ≥0} (hst : s < t) {A : Set (BrownianPath d)}
    (hA : MeasurableSet[pathSigma d s] A) (h0 : bm x A = 0) : bridge x y t A = 0 :=
  le_antisymm ((bridge_le x y hst hA).trans (by rw [h0, mul_zero])) zero_le

/-- **(Rev)** for events: `P_{x,y,t}(ω̂^t ∈ A) = P_{y,x,t}(A)`. -/
theorem bridge_revPath_preimage (x y : Euc d) {t : ℝ≥0} (ht : 0 < t) {A : Set (BrownianPath d)}
    (hA : MeasurableSet A) : bridge x y t (revPath t ⁻¹' A) = bridge y x t A := by
  rw [← bridge_map_revPath x y ht, Measure.map_apply (measurable_revPath t) hA]

/-- **(Rev)** for functions: `E_{x,y,t}[G(ω̂^t)] = E_{y,x,t}[G]`. -/
theorem lintegral_bridge_revPath (x y : Euc d) {t : ℝ≥0} (ht : 0 < t) {G : BrownianPath d → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ ω, G (revPath t ω) ∂(bridge x y t) = ∫⁻ ω, G ω ∂(bridge y x t) := by
  rw [← bridge_map_revPath x y ht, lintegral_map hG (measurable_revPath t)]

end LBMHigherDim.BridgeClock
