import LBMHigherDim.Field.Similarity
import LBMHigherDim.Prototype.Cone
import GMCTilings.GMC.Insert

/-!
# The zoomed field `h^{t,b}` of Theorem D (blueprint L5 (2.19), ruling L13; L0 Definition L0.4)

* `logDist_apply`: `⟨log|· − x₀|, φ⟩ = ∫ φ(x) log|x − x₀| dx` (`d ≥ 1`);
* `tendsto_sphereAvgSeq_logDist`, `sphereAvg_logDist_one_zero`: `(log|·|)_1(0) = 0` (the defining sequence converges to `0`);
* `IsWholeSpaceLGF.ae_sphereAvg_normAt`: `(h^z)_r(x) = h_r(z + x) − h_1(z)` a.s., for all `r > 0`, `x` at once;
* **`sphereAvg_zoomField'`** (prototype `sphereAvg_zoomField`, with `2 ≤ d` added; the prototype is false for `d = 0`, see the
  report): a.s. `h^{t,b}_1(0) = h_{e^{−t}}(z) − h_1(z) − (Q − β)t + b`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### The distribution `log|· − x₀|` -/

theorem logDist_apply (hd : 1 ≤ d) (x₀ : Rd d) (φ : TestRd d) : logDist d x₀ φ = ∫ x, φ x * Real.log ‖x - x₀‖ := by
  have hl : LocallyIntegrable (fun x : Rd d => Real.log ‖x - x₀‖) volume :=
    GMCTilings.locallyIntegrable_comp_sub (HigherDimLQGMetric.markov_locallyIntegrable_log_norm hd) x₀
  rw [logDist, Distribution.ofFun_apply]
  · rfl
  · rw [TopologicalSpace.Opens.coe_top, locallyIntegrableOn_univ]
    exact hl

/-- `y ↦ log max(|y|, 1/2)`, continuous; it equals `log|y|` for `|y| ≥ 1/2`. -/
def logCut (d : ℕ) : C(Rd d, ℝ) :=
  ⟨fun y => Real.log (max ‖y‖ (1 / 2)), by
    refine Continuous.log (continuous_norm.max continuous_const) fun y => ?_
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne'⟩

theorem logDist_bumpTest (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {u : Rd d} (hu : ‖u‖ = 1) :
    logDist d 0 (bumpTest n u) = ofCont (logCut d) (bumpTest n u) := by
  rw [logDist_apply hd, ofCont_apply]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [sub_zero]
  by_cases hy : ((2 : ℝ) ^ n)⁻¹ ≤ ‖y - u‖
  · rw [bumpTest_eq_zero hy, zero_mul, zero_mul]
  · push Not at hy
    have h2 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)
    have hy' : 1 / 2 ≤ ‖y‖ := by
      have := norm_sub_norm_le u (u - y)
      rw [sub_sub_cancel, hu] at this
      rw [norm_sub_rev] at hy
      linarith
    congr 1
    simp only [logCut, ContinuousMap.coe_mk, max_eq_left hy']

theorem sphereAvgSeq_logDist (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    sphereAvgSeq (logDist d 0) 1 0 n = sphereAvgSeq (ofCont (logCut d)) 1 0 n := by
  unfold sphereAvgSeq
  refine integral_congr_ae ((ae_unitSphereProb_norm_eq_one d).mono fun u hu => ?_)
  simp only [one_smul, zero_add]
  exact logDist_bumpTest hd hn hu

/-- `(log|·|)_1(0) = 0`: the defining sequence tends to `0`. -/
theorem tendsto_sphereAvgSeq_logDist (hd : 1 ≤ d) :
    Tendsto (sphereAvgSeq (logDist d 0) 1 0) atTop (𝓝 0) := by
  have h := tendsto_sphereAvgSeq_ofCont (logCut d) 1 (0 : Rd d)
  have e : ∫ u, logCut d (0 + (1 : ℝ) • u) ∂(unitSphereProb d) = 0 := by
    refine (integral_congr_ae ((ae_unitSphereProb_norm_eq_one d).mono fun u hu => ?_)).trans
      (integral_zero (Rd d) ℝ)
    simp only [logCut, ContinuousMap.coe_mk, one_smul, zero_add, hu, Pi.zero_apply]
    norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (sphereAvgSeq_logDist hd hn).symm

theorem sphereAvg_logDist_one_zero (hd : 1 ≤ d) : sphereAvg (logDist d 0) 1 0 = 0 :=
  sphereAvg_eq_of_tendsto (tendsto_sphereAvgSeq_logDist hd)

theorem sphereAvgSeq_addConst (hd : 1 ≤ d) (g : DistRd d) (c r : ℝ) (x : Rd d) (n : ℕ) :
    sphereAvgSeq (addConst g c) r x n = sphereAvgSeq g r x n + c := by
  rw [addConst, sphereAvgSeq_addFun]
  congr 1
  have := isProbabilityMeasure_unitSphereProb hd
  unfold sphereAvgSeq
  simp only [ofCont_apply, ContinuousMap.const_apply, integral_mul_const, integral_bumpTest, one_mul]
  rw [integral_const, probReal_univ, one_smul]

/-! ### The zoomed field -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- `h^{t,b}` before the final constant: `h^z(e^{−t}·) = h(e^{−t}· + z) − h_1(z)`. -/
theorem affineComp_normAt {r : ℝ} (hr : 0 < r) (z : Rd d) (g : DistRd d) :
    affineComp r 0 (normAt z g) = addConst (affineComp r z g) (-sphereAvg g 1 z) := by
  rw [normAt, affineComp_addConst hr, affineComp_affineComp, one_mul, smul_zero, zero_add]

/-- **`sphereAvg_zoomField`** (L5 (2.19); `d ≥ 2` added): a.s. `h^{t,b}_1(0) = h_{e^{−t}}(z) − h_1(z) − (Q − β)t + b`. -/
theorem sphereAvg_zoomField' (hd : 2 ≤ d) (Q β : ℝ) (z : Rd d) (t b : ℝ) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, sphereAvg (zoomField Q β z t b (h ω)) 1 0 =
      sphereAvg (h ω) (Real.exp (-t)) z - sphereAvg (h ω) 1 z - (Q - β) * t + b := by
  have hd1 : 1 ≤ d := by omega
  have hr := Real.exp_pos (-t)
  have hA := hh.affineComp hr z
  filter_upwards [hA.ae_exists_tendsto_sphereAvgSeq hd one_pos 0, hh.ae_sphereAvg_affineComp hd hr z one_pos 0]
    with ω hconv heq
  have hlim := tendsto_sphereAvgSeq_sphereAvg hconv
  rw [heq, mul_one, smul_zero, zero_add] at hlim
  apply sphereAvg_eq_of_tendsto
  have key : ∀ n, sphereAvgSeq (zoomField Q β z t b (h ω)) 1 0 n =
      sphereAvgSeq (affineComp (Real.exp (-t)) z (h ω)) 1 0 n - sphereAvg (h ω) 1 z -
        β * sphereAvgSeq (logDist d 0) 1 0 n + ((β - Q) * t + b) := by
    intro n
    rw [zoomField, sphereAvgSeq_addConst hd1, sphereAvgSeq_sub, sphereAvgSeq_smul, affineComp_normAt hr,
      sphereAvgSeq_addConst hd1]
    ring
  refine Tendsto.congr (fun n => (key n).symm) ?_
  have := ((hlim.sub_const (sphereAvg (h ω) 1 z)).sub ((tendsto_sphereAvgSeq_logDist hd1).const_mul β)).add_const
    ((β - Q) * t + b)
  convert this using 2
  ring

end LBMHigherDim
