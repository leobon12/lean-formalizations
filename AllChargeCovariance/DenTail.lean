import AllChargeCovariance.DenCmp

/-!
# The unit of a label is tight

`unit_tight`: `H_j(z) - (⟨h(z + 2^{-j}·), ρ₀⟩ - G(z))` is bounded in probability, along every sequence of labels.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Den
open AllChargeCovariance.Coa

attribute [local instance] cylinder

variable {d : ℕ}

/-- The bump at the scale `r` near `z`. -/
def bump (ρ₀ : Test d) (r : ℝ) (z : Space d) : Test d := (r ^ d)⁻¹ • testAffinePull r z ρ₀

theorem bump_apply (ρ₀ : Test d) {r : ℝ} (hr : 0 < r) (z x : Space d) : bump ρ₀ r z x = (r ^ d)⁻¹ * ρ₀ (r⁻¹ • (x - z)) := by
  change (r ^ d)⁻¹ * testAffinePull r z ρ₀ x = _
  rw [testAffinePull_apply hr.ne']

theorem isBumpAt_bump {ρ₀ : Test d} {A : ℝ} (h : IsBumpAt A 1 0 ρ₀) {r : ℝ} (hr : 0 < r) (z : Space d) : IsBumpAt A r z (bump ρ₀ r z) where
  supp y hy := by
    rw [bump_apply ρ₀ hr] at hy
    have h1 := h.supp _ (right_ne_zero_of_mul hy)
    rw [sub_zero, mul_one, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr] at h1
    linarith
  height y := by
    rw [bump_apply ρ₀ hr, abs_mul, abs_of_pos (by positivity : 0 < (r ^ d)⁻¹), mul_comm]
    have := h.height (r⁻¹ • (y - z))
    rw [one_pow, inv_one, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  mass := by
    have e : (fun y => |bump ρ₀ r z y|) = fun y => (r ^ d)⁻¹ * |ρ₀ (r⁻¹ • (y - z))| := by
      funext y; rw [bump_apply ρ₀ hr, abs_mul, abs_of_pos (by positivity : 0 < (r ^ d)⁻¹)]
    rw [e, integral_const_mul]
    have h1 := integral_comp_affMap (fun x => |ρ₀ x|) hr z
    have h2 : (∫ y, |ρ₀ (r⁻¹ • (y - z))|) = r ^ d * ∫ x, |ρ₀ x| := h1
    rw [h2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact h.mass
  integral := by
    have e : (fun y => bump ρ₀ r z y) = fun y => (r ^ d)⁻¹ * testAffinePull r z ρ₀ y := by
      funext y; rw [bump_apply ρ₀ hr, testAffinePull_apply hr.ne']
    rw [e, integral_const_mul, integral_testAffinePull ρ₀ hr z, h.integral, mul_one, inv_mul_cancel₀ (by positivity)]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem unit_tight (S : Setup K P) {ρ₀ : Test d} {A : ℝ} (hρ : IsBumpAt A 1 0 ρ₀) {R : ℝ} {z : ℕ → Space d} (hz : ∀ k, z k ∈ cbox (0 : Space d) R) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hG : Measurable S.G) {ε₀ : ℝ≥0∞} (hε : 0 < ε₀) : ∃ m : ℝ, ∀ᶠ k in atTop, P {ω | ¬ |lev (S.levels ω) (z k) (j k) (bb ρ₀ (S.h ω) (S.G ω) (z k) (j k)) 0 0| ≤ m} ≤ ε₀ := by
  have := S.isProbabilityMeasure
  have hA : 0 ≤ A := (integral_nonneg fun _ => abs_nonneg _).trans hρ.mass
  obtain ⟨C, hC, h⟩ := coarseAverage K A hA
  have ht : Tendsto (fun v : ℝ => ENNReal.ofReal (2 * Real.exp (-v ^ 2 / (2 * C)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => -v ^ 2 / (2 * C)) atTop atBot := by
      have := (tendsto_pow_atTop (α := ℝ) (two_ne_zero)).const_mul_atTop_of_neg (show -(2 * C)⁻¹ < 0 by simpa using hC)
      refine this.congr fun v => ?_
      ring
    have h2 := ENNReal.tendsto_ofReal ((Real.tendsto_exp_atBot.comp h1).const_mul 2)
    simpa using h2
  obtain ⟨v, hv0, hv⟩ := ((eventually_ge_atTop (0 : ℝ)).and (ht.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))).exists
  have hr : Tendsto (fun k => (2 : ℝ) ^ (-(j k : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ => (2 : ℝ) ^ (-(i : ℝ))) atTop (𝓝 0) := by
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).congr fun i => ?_
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    exact h1.comp hj
  have ho := osc_small (P := P) hG hz hr (F := Metric.closedBall (0 : Space d) A) (isCompact_closedBall _ _) one_pos
  refine ⟨v + A, ?_⟩
  filter_upwards [ho.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))] with k hk
  have hr0 := tpos (-(j k : ℝ))
  set r := (2 : ℝ) ^ (-(j k : ℝ)) with hrdef
  obtain ⟨w, hw, hwe⟩ := h S (j k) (z k) _ (isBumpAt_bump hρ hr0 (z k))
  have h1 := (gauss_tail S.whiteNoise hwe hw hv0).trans hv.le
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 hk.le).trans (ENNReal.add_halves _).le))
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hno
  obtain ⟨n1, n2⟩ := hno
  refine hω ?_
  have hρc : ∀ g : C(Space d, ℝ), Integrable fun x => ρ₀ x * g x := fun g => (ρ₀.continuous.mul g.continuous).integrable_of_hasCompactSupport ρ₀.hasCompactSupport.mul_right
  let g : C(Space d, ℝ) := (S.G ω).comp ⟨fun x => z k + r • x, by fun_prop⟩
  have e1 : affineComp r (z k) (S.h ω) ρ₀ = S.Hfine ω (bump ρ₀ r (z k)) + ∫ x, ρ₀ x * g x := by
    rw [affineComp_apply_eq_apply_smul]
    change S.Hfine ω (bump ρ₀ r (z k)) + ofCont (S.G ω) (bump ρ₀ r (z k)) = _
    congr 1
    rw [bump, map_smul, ofCont_apply, integral_testAffinePull_mul ρ₀ hr0, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ρ₀ x * S.G ω (r • x + z k) = ρ₀ x * S.G ω (z k + r • x)
    rw [add_comm]
  have e2 : (∫ x, ρ₀ x * g x) - S.G ω (z k) = ∫ x, ρ₀ x * (g x - S.G ω (z k)) := by
    have h2 : (fun x => ρ₀ x * (g x - S.G ω (z k))) = fun x => ρ₀ x * g x - ρ₀ x * S.G ω (z k) := by funext x; ring
    have h3 : (∫ x, (ρ₀ x * g x - ρ₀ x * S.G ω (z k))) = (∫ x, ρ₀ x * g x) - ∫ x, ρ₀ x * S.G ω (z k) := integral_sub (hρc g) (hρc (ContinuousMap.const _ (S.G ω (z k))))
    rw [h2, h3, integral_mul_const, hρ.integral, one_mul]
  have e3 : |∫ x, ρ₀ x * (g x - S.G ω (z k))| ≤ A := by
    refine (abs_integral_le_integral_abs).trans (le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (ρ₀.continuous.integrable_of_hasCompactSupport ρ₀.hasCompactSupport).abs (ae_of_all _ fun x => ?_)) hρ.mass)
    change |ρ₀ x * (g x - S.G ω (z k))| ≤ |ρ₀ x|
    rw [abs_mul]
    by_cases hx : ρ₀ x = 0
    · rw [hx, abs_zero, zero_mul]
    · refine mul_le_of_le_one_right (abs_nonneg _) (n2 x ?_)
      have := hρ.supp x hx
      rw [mul_one] at this
      rwa [Metric.mem_closedBall, dist_eq_norm]
  have e4 : lev (S.levels ω) (z k) (j k) (bb ρ₀ (S.h ω) (S.G ω) (z k) (j k)) 0 0 =
      -(S.Hfine ω (bump ρ₀ r (z k)) - S.H 0 (j k) (z k) ω) - ((∫ x, ρ₀ x * g x) - S.G ω (z k)) := by
    simp only [lev, bb, Setup.levels, smul_zero, add_zero]
    rw [← hrdef, e1]; ring
  rw [e4, e2]
  refine (abs_sub _ _).trans (add_le_add ?_ e3)
  rw [abs_neg]; exact n1

end AllChargeCovariance.Den
