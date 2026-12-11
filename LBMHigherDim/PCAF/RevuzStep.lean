import LBMHigherDim.PCAF.HeatTime
import LBMHigherDim.PCAF.Potential

/-!
# The Revuz identity for continuous test functions (blueprint L2, Lemma L2.12, Step 1; Theorem L2.10(d))

For `0 ≤ a < b` and `g` continuous with compact support:
`E_x ∫ 1_{(a,b]}(t) g(B_t) dF^ν_t = ∫ g(y) ∫_{(a,b]} p_t(x,y) dt ν(dy)`.
This file: the identity for the mollified clocks (`lintegral_clockApprox_eq_heatTime`), a uniform bound on
`E_z A^ε_r` for a finite measure with a global decay bound, and the global potential bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

attribute [local irreducible] mollTest

theorem heat_eq_heatK (t : ℝ) (x y : Euc d) : heat t x y = GMCTilings.heatK t (x - y) := rfl

theorem heatTime_eq_heatInt (t : ℝ≥0) (x y : Euc d) : heatTime 0 t x y = heatInt t (x - y) := rfl

/-- The transition density of `bm`: `E_x G(B_t) = ∫ G(y) p_t(x,y) dy`, `t > 0`. -/
theorem lintegral_bm_eval (x : Euc d) {t : ℝ} (ht : 0 < t) {G : Euc d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (ω t.toNNReal) ∂(bm x) = ∫⁻ y, G y * ENNReal.ofReal (heat t x y) := by
  have hm : Measurable fun ω : BrownianPath d => G (ω t.toNNReal) := hG.comp (continuous_eval_const t.toNNReal).measurable
  rw [lintegral_bm_eq x hm]
  have hs : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have h := lintegral_eval_eq_heat x hs hG
  rw [Real.coe_toNNReal _ ht.le] at h
  exact h

/-- `∫ k d(ν * ρ_ε) = ∫ (∫ k(y) ρ_ε(y − w) dy) ν(dw)`. -/
theorem lintegral_mollMeas {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε)
    {k : Euc d → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ y, k y ∂(mollMeas ν ε) = ∫⁻ w, (∫⁻ y, k y * ENNReal.ofReal (mollTest ε w y)) ∂ν := by
  unfold mollMeas
  have hD : Measurable fun y : Euc d => ENNReal.ofReal (mollDens ν ε y) :=
    (continuous_mollDens ν hε).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hk]
  simp only [Pi.mul_apply, ofReal_mollDens ν hε]
  have hm : Measurable fun p : Euc d × Euc d => ENNReal.ofReal (mollTest ε p.2 p.1) * k p.1 :=
    ((measurable_ofReal_mollTest hε).comp measurable_swap).mul (hk.comp measurable_fst)
  calc ∫⁻ y, (∫⁻ u, ENNReal.ofReal (mollTest ε u y) ∂ν) * k y
      = ∫⁻ y, ∫⁻ u, ENNReal.ofReal (mollTest ε u y) * k y ∂ν := by
        refine lintegral_congr fun y => ?_
        have hmy : Measurable fun u : Euc d => ENNReal.ofReal (mollTest ε u y) :=
          (measurable_ofReal_mollTest hε).comp (measurable_id.prodMk measurable_const)
        rw [lintegral_mul_const _ hmy]
    _ = ∫⁻ u, (∫⁻ y, ENNReal.ofReal (mollTest ε u y) * k y) ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := lintegral_congr fun u => lintegral_congr fun y => mul_comm _ _

/-- **The identity for the mollified clock**: `E_x ∫ 1_{(a,b]}(t) g(B_t) dA^ε_t = ∫ g(y) heatTime a b x y (ν * ρ_ε)(dy)`. -/
theorem lintegral_clockApprox_eq_heatTime {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε)
    (x : Euc d) {a b : ℝ} (ha : 0 ≤ a) {g : Euc d → ℝ} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t)
      ∂clockMeasure (fun u => ENNReal.ofReal (clockApprox ν ε ω u)) ∂(bm x) =
      ∫⁻ y, ENNReal.ofReal (g y) * heatTime a b x y ∂(mollMeas ν ε) := by
  have hD : Measurable fun y : Euc d => ENNReal.ofReal (mollDens ν ε y) :=
    (continuous_mollDens ν hε).measurable.ennreal_ofReal
  have hev : Measurable fun p : ℝ × BrownianPath d => p.2 p.1.toNNReal := by fun_prop
  have hjoint : Measurable fun p : ℝ × BrownianPath d =>
      ENNReal.ofReal (mollDens ν ε (p.2 p.1.toNNReal)) * ENNReal.ofReal ((Ioc a b).indicator 1 p.1 * g (p.2 p.1.toNNReal)) :=
    (hD.comp hev).mul ((((measurable_one.indicator measurableSet_Ioc).comp measurable_fst).mul (hg.comp hev)).ennreal_ofReal)
  have e1 : ∀ ω : BrownianPath d, ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t)
      ∂clockMeasure (fun u => ENNReal.ofReal (clockApprox ν ε ω u)) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (mollDens ν ε (ω t.toNNReal)) * ENNReal.ofReal (g (ω t.toNNReal)) := by
    intro ω
    have hm : Measurable fun t => ENNReal.ofReal ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t) :=
      ((hg.comp (ω.continuous.comp continuous_real_toNNReal).measurable).indicator measurableSet_Ioc).ennreal_ofReal
    rw [lintegral_clockMeasure_clockApprox hε ω hm, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioc a b
    · have ht0 : t ∈ Ioi (0 : ℝ) := ha.trans_lt ht.1
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht0, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht]; simp
      · rw [Set.indicator_of_notMem ht0]
  simp_rw [e1]
  have hjm : Measurable fun p : BrownianPath d × ℝ =>
      ENNReal.ofReal (mollDens ν ε (p.1 p.2.toNNReal)) * ENNReal.ofReal (g (p.1 p.2.toNNReal)) :=
    ((hD.comp (hev.comp measurable_swap)).mul (hg.comp (hev.comp measurable_swap)).ennreal_ofReal)
  rw [lintegral_lintegral_swap (hjm.aemeasurable)]
  have e2 : ∀ t ∈ Ioc a b, ∫⁻ ω, ENNReal.ofReal (mollDens ν ε (ω t.toNNReal)) * ENNReal.ofReal (g (ω t.toNNReal))
      ∂(bm x) = ∫⁻ y, ENNReal.ofReal (mollDens ν ε y) * ENNReal.ofReal (g y) * ENNReal.ofReal (heat t x y) :=
    fun t ht => lintegral_bm_eval x (ha.trans_lt ht.1) (hD.mul hg.ennreal_ofReal)
  rw [setLIntegral_congr_fun measurableSet_Ioc e2]
  have hk : Measurable fun p : ℝ × Euc d =>
      ENNReal.ofReal (mollDens ν ε p.2) * ENNReal.ofReal (g p.2) * ENNReal.ofReal (heat p.1 x p.2) :=
    ((hD.comp measurable_snd).mul (hg.ennreal_ofReal.comp measurable_snd)).mul
      (measurable_heat_uncurry x).ennreal_ofReal
  rw [lintegral_lintegral_swap hk.aemeasurable]
  unfold mollMeas
  have hkm : Measurable fun y => ENNReal.ofReal (g y) * heatTime a b x y := hg.ennreal_ofReal.mul (by
    unfold heatTime
    exact ((measurable_heat_uncurry x).comp measurable_swap).ennreal_ofReal.lintegral_prod_right')
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hkm]
  refine lintegral_congr fun y => ?_
  have hmt : Measurable fun t : ℝ => ENNReal.ofReal (heat t x y) :=
    (measurable_heat_uncurry x).ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_const_mul _ hmt]
  simp only [Pi.mul_apply, heatTime]
  ring

end LBMHigherDim.PCAF
