import GMCTilings.GMC.InsertLimit
import GMCTilings.GMC.Higher

/-!
# The right sides of (4.b), (4.c): limits of the weights and shifts

`covBil(φ, m_δ^z) → C(φ, z)`, `n_δ → q_β`, and, for `v ≠ w`, `e^{aK} → q_β(v) q_β(w) e^{β² C(v,w)}`, with the domination `C |v-w|^{-β²}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `C(φ, z) = ∫ φ(y) C(y, z) dy`. -/
noncomputable def covLim (φ : TestRd d) (z : Rd d) : ℝ :=
  markovLogPot φ z - sphA φ - (∫ x, φ x) * sphPot d z + (∫ x, φ x) * kappaSphere d

theorem continuous_covLim (hd : 2 ≤ d) (φ : TestRd d) : Continuous (covLim φ) := by
  have hd1 : 1 ≤ d := by omega
  unfold covLim
  exact (((continuous_markovLogPot hd1 φ).sub continuous_const).sub (continuous_const.mul (continuous_sphPot hd))).add continuous_const

theorem tendsto_mollFun_of_continuous {f : Rd d → ℝ} (hf : Continuous f) (z : Rd d) :
    Tendsto (fun δ => mollFun f δ z) (𝓝[>] 0) (𝓝 (f z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, h⟩ := exists_abs_mollFun_sub_le (K := {z}) isOpen_univ isCompact_singleton (subset_univ _) hf.locallyIntegrable
    hf.continuousOn (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  rw [Real.dist_eq]
  exact (h δ hδ.1 hδ.2 z rfl).trans_lt (half_lt_self hε)

theorem tendsto_sphA_mollTest (hd : 2 ≤ d) (z : Rd d) : Tendsto (fun δ => sphA (mollTest δ z)) (𝓝[>] 0) (𝓝 (sphPot d z)) := by
  refine (tendsto_mollFun_of_continuous (continuous_sphPot hd) z).congr fun δ => ?_
  exact (sphA_eq_integral hd _).symm

/-- `covBil(φ, m_δ^z) → C(φ, z)`. -/
theorem tendsto_covBil_mollTest (hd : 2 ≤ d) (φ : TestRd d) (z : Rd d) :
    Tendsto (fun δ => covBil φ (mollTest δ z)) (𝓝[>] 0) (𝓝 (covLim φ z)) := by
  have hd1 : 1 ≤ d := by omega
  have h1 := tendsto_mollFun_of_continuous (continuous_markovLogPot hd1 φ) z
  have h2 := tendsto_sphA_mollTest hd z
  have h3 := ((h1.sub_const (sphA φ)).sub (h2.const_mul (∫ x, φ x))).add_const ((∫ x, φ x) * kappaSphere d)
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  unfold covBil mollFun
  rw [markov_logCovRd_comm hd1, logCovRd_eq_integral_mul_pot, integral_mollTest hδ]
  ring

/-- `q_β(x) = exp{β²(κ_σ - ℓ(x))}`. -/
noncomputable def qK (β : ℝ) (x : Rd d) : ℝ := Real.exp (β ^ 2 * kappaSphere d - β ^ 2 * sphPot d x)

theorem tendsto_nnK (hd : 2 ≤ d) (β : ℝ) (z : Rd d) : Tendsto (fun δ => nnK β δ z) (𝓝[>] 0) (𝓝 (qK β z)) := by
  unfold nnK qK
  exact Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_sphA_mollTest hd z).const_mul _ |>.const_sub _)

/-- A probability density supported near `z` averages a nearly constant function to nearly the constant. -/
theorem abs_integral_mollTest_sub_le {f : Rd d → ℝ} {δ : ℝ} (hδ : 0 < δ) {z : Rd d} (hi : Integrable fun y => mollTest δ z y * f y) {c ε : ℝ}
    (hb : ∀ y, ‖y - z‖ < δ → |f y - c| ≤ ε) : |(∫ y, mollTest δ z y * f y) - c| ≤ ε := by
  have hm := integrable_mollTest (d := d) δ z
  have e : (∫ y, mollTest δ z y * f y) - c = ∫ y, mollTest δ z y * (f y - c) := by
    have e1 : ∀ y, mollTest δ z y * (f y - c) = mollTest δ z y * f y - c * mollTest δ z y := fun y => by ring
    simp_rw [e1]
    rw [integral_sub hi (hm.const_mul c), integral_const_mul, integral_mollTest hδ, mul_one]
  rw [e]
  have hbd : ∀ y, ‖mollTest δ z y * (f y - c)‖ ≤ ε * mollTest δ z y := by
    intro y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mollTest_nonneg hδ z y), mul_comm]
    by_cases hy : ‖y - z‖ < δ
    · exact mul_le_mul_of_nonneg_right (hb y hy) (mollTest_nonneg hδ z y)
    · rw [mollTest_eq_zero hδ (not_lt.1 hy)]
      simp
  have := norm_integral_le_of_norm_le (hm.const_mul ε) (ae_of_all _ hbd)
  rwa [integral_const_mul, integral_mollTest hδ, mul_one, Real.norm_eq_abs] at this

/-- For `v ≠ w`: `logCovRd(m_δ^v, m_δ^w) → -log|v-w|`. -/
theorem tendsto_logCovRd_mollTest (hd : 1 ≤ d) {v w : Rd d} (hvw : v ≠ w) :
    Tendsto (fun δ => logCovRd (mollTest δ v) (mollTest δ w)) (𝓝[>] 0) (𝓝 (-Real.log ‖v - w‖)) := by
  have hne : v - w ≠ 0 := sub_ne_zero.2 hvw
  set r := ‖v - w‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hne
  have hkey : ∀ δ, 0 < δ → 4 * δ ≤ r → |logCovRd (mollTest δ v) (mollTest δ w) - -Real.log r| ≤ 4 * δ / r := by
    intro δ hδ hδr
    rw [logCovRd_eq_integral_mul_pot]
    have hc := continuous_markovLogPot hd (mollTest δ w)
    have hi : Integrable fun x => mollTest δ v x * markovLogPot (mollTest δ w) x :=
      ((mollTest δ v).continuous.mul hc).integrable_of_hasCompactSupport (mollTest δ v).hasCompactSupport.mul_right
    refine abs_integral_mollTest_sub_le hδ hi fun x hx => ?_
    have e : markovLogPot (mollTest δ w) x = ∫ y, mollTest δ w y * -Real.log ‖x - y‖ := by
      unfold markovLogPot
      exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    rw [e]
    have hi2 : Integrable fun y => mollTest δ w y * -Real.log ‖x - y‖ :=
      (integrable_mul_log hd (mollTest δ w) x).congr (ae_of_all _ fun y => mul_comm _ _)
    refine abs_integral_mollTest_sub_le hδ hi2 fun y hy => ?_
    set p : Rd d := (x - v) - (y - w) with hp
    have hpn : ‖p‖ ≤ 2 * δ := by
      have := norm_sub_le (x - v) (y - w)
      rw [← hp] at this
      linarith
    have e2 : x - y = (v - w) + p := by rw [hp]; abel
    have h3 := abs_log_norm_add_sub_le hne (p := p) (by rw [← hr]; linarith)
    rw [← e2, ← hr] at h3
    have e3 : -Real.log ‖x - y‖ - -Real.log r = -(Real.log ‖x - y‖ - Real.log r) := by ring
    rw [e3, abs_neg]
    refine h3.trans ?_
    rw [div_le_div_iff_of_pos_right hr0]
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < min (r / 4) (ε * r / 8) := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
  have h1 : δ < r / 4 := hδ.2.trans_le (min_le_left _ _)
  have h2 : δ < ε * r / 8 := hδ.2.trans_le (min_le_right _ _)
  rw [Real.dist_eq]
  refine (hkey δ hδ.1 (by linarith)).trans_lt ?_
  rw [div_lt_iff₀ hr0]
  have hεr : 0 < ε * r := mul_pos hε hr0
  linarith

/-- The two-point weight. -/
noncomputable def q2K (β : ℝ) (v w : Rd d) : ℝ :=
  Real.exp (3 * β ^ 2 * kappaSphere d - 2 * β ^ 2 * sphPot d v - 2 * β ^ 2 * sphPot d w + β ^ 2 * -Real.log ‖v - w‖)

theorem tendsto_exp_aK (hd : 2 ≤ d) (β : ℝ) {v w : Rd d} (hvw : v ≠ w) :
    Tendsto (fun δ => Real.exp (aK β δ δ v w)) (𝓝[>] 0) (𝓝 (q2K β v w)) := by
  have hd1 : 1 ≤ d := by omega
  unfold aK q2K
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  exact (((tendsto_sphA_mollTest hd v).const_mul _ |>.const_sub _).sub ((tendsto_sphA_mollTest hd w).const_mul _)).add
    ((tendsto_logCovRd_mollTest hd1 hvw).const_mul _)

/-- The domination of the two-point weight. -/
noncomputable def cAK (d : ℕ) (β R : ℝ) : ℝ :=
  Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2))) ^ 2 * Real.exp (β ^ 2 * cCov d R)

theorem cAK_pos (d : ℕ) (β R : ℝ) : 0 < cAK d β R := by
  unfold cAK
  positivity

theorem exp_aK_self_le (hd : 2 ≤ d) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {R : ℝ} {v w : Rd d} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hvw : v ≠ w) : Real.exp (aK β δ δ v w) ≤ cAK d β R * rz (β ^ 2) (v - w) := by
  have hr : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw)
  have e : Real.exp (aK β δ δ v w) = nnK β δ v * nnK β δ w * Real.exp (β ^ 2 * covBil (mollTest δ v) (mollTest δ w)) := by
    rw [covBil_mollTest hδ hδ]
    unfold nnK aK
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h1 := nnK_le hd β hδ hδ1 hv
  have h2 := nnK_le hd β hδ hδ1 hw
  have h3 : Real.exp (β ^ 2 * covBil (mollTest δ v) (mollTest δ w)) ≤ Real.exp (β ^ 2 * cCov d R) * rz (β ^ 2) (v - w) := by
    unfold rz
    rw [Real.rpow_def_of_pos hr, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_left (covBil_mollTest_le hd hδ hδ1 hv hw hvw) (sq_nonneg β)
    nlinarith
  rw [e]
  have hN : 0 ≤ nnK β δ v := (Real.exp_pos _).le
  have hN' : 0 ≤ nnK β δ w := (Real.exp_pos _).le
  unfold cAK
  set N := Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2)))
  calc nnK β δ v * nnK β δ w * Real.exp (β ^ 2 * covBil (mollTest δ v) (mollTest δ w))
      ≤ (N * N) * (Real.exp (β ^ 2 * cCov d R) * rz (β ^ 2) (v - w)) :=
        mul_le_mul (mul_le_mul h1 h2 hN' (hN.trans h1)) h3 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end GMCTilings
