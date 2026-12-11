import LBMHigherDim.Spectral.Bridge
import LBMHigherDim.TimeChange.Markov2.Window

/-!
# Proposition L3.6(e): the occupation formula of the time-changed path (blueprint L3, Proposition L3.6(e))

For `ν` satisfying Hypothesis L2A.1 (`IsTCMeasure`): `P_x`-a.s. the LBM path is continuous with `X_0 = x` and
`∫_0^∞ ψ(t) f(X_t) dt = ∫ ψ(F_s) f(B_s) dF_s` pathwise on `Λ*` (`tcGoodSet`), hence
`E_x ∫_0^∞ ψ(t) f(X_t) dt = E_x ∫ ψ(F_s) f(B_s) dF_s` (`lintegral_occupation_lbmPath`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **The occupation formula, pathwise on `Λ*`**: `∫_0^∞ ψ(t) f(X_t) dt = ∫ ψ(F_s) f(B_s) dF_s`. -/
theorem lintegral_lbmPath_eq_clockMeasure {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in Ioi (0 : ℝ), ψ t * f ((GMCTilings.lbmPath ν ω).path t.toNNReal) =
      ∫⁻ s, ψ (pcafClock ν ω s.toNNReal).toReal * f (ω s.toNNReal) ∂clockMeasure (pcafClock ν ω) := by
  set e := (isFullClock_clock_of_mem h).inv with he
  have hμ : clockMeasure (pcafClock ν ω) = clockMeasure (fun s => (e s : ℝ≥0∞)) :=
    congrArg clockMeasure (funext (pcafClock_eq_inv h))
  set H : ℝ≥0 → ℝ≥0∞ := fun a => ψ a * f (ω (e.symm a)) with hH
  have hHm : Measurable H :=
    (hψ.comp measurable_coe_nnreal_real).mul (hf.comp (ω.continuous.comp e.symm.continuous).measurable)
  have hcv := lintegral_clockMeasure_orderIso e hHm
  rw [hμ]
  have e1 : ∀ s : ℝ, ψ (pcafClock ν ω s.toNNReal).toReal * f (ω s.toNNReal) = H (e s.toNNReal) := by
    intro s
    simp only [hH, pcafClock_eq_inv h, ENNReal.coe_toReal, OrderIso.symm_apply_apply, he]
  simp_rw [e1, hcv]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [hH]
  rw [lbmPath_path_eq_of_mem h, invClock_eq_of_mem h, ENNReal.toNNReal_coe, Real.coe_toNNReal _ (le_of_lt ht)]

/-- **Proposition L3.6(e)** (blueprint L3): for `ν` satisfying Hypothesis L2A.1, for every `x` and Borel `ψ, f ≥ 0`,
`E_x ∫_0^∞ ψ(t) f(X_t) dt = E_x ∫ ψ(F_s) f(B_s) dF_s`; moreover `P_x`-a.s. `X` is continuous with `X_0 = x`
(`(lbmPath ν ω).path` is a continuous path by construction). -/
theorem lintegral_occupation_lbmPath (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) (x : Euc d)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ψ t * f ((GMCTilings.lbmPath ν ω).path t.toNNReal)) ∂(bm x) =
      ∫⁻ ω, ∫⁻ s, ψ (pcafClock ν ω s.toNNReal).toReal * f (ω s.toNNReal) ∂clockMeasure (pcafClock ν ω) ∂(bm x) := by
  have := hν.1.1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_tcGoodSet hd hν.1 hν.2 x] with ω hω
  exact lintegral_lbmPath_eq_clockMeasure hω hψ hf

/-- `P_x`-a.s. `X_0 = x` (Proposition L3.6(e)). -/
theorem ae_lbmPath_zero (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), (GMCTilings.lbmPath ν ω).path 0 = x := by
  have := hν.1.1
  filter_upwards [ae_mem_tcGoodSet hd hν.1 hν.2 x, ae_bm_eval_zero x] with ω hω h0
  rw [lbmPath_path_eq_of_mem hω, invClock_eq_of_mem hω, ENNReal.toNNReal_coe]
  have h1 : (isFullClock_clock_of_mem hω).inv.symm 0 = 0 := by
    simpa using (isFullClock_clock_of_mem hω).inv.symm.map_bot
  rw [h1, h0]

end LBMHigherDim
