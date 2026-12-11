import HigherDimLQGMetric.WNSplit.Split
import HigherDimLQGMetric.Markov.LogPot

/-!
# The kernel `k = K ⋆ K` and the scale derivative `∂_t k(e^{-t} x)` (blueprint B §B0, §B4.2(c))

Kernel `K = κ₀ = HigherDimLFPP.bumpKernel d` (ruling C11): smooth, `≥ 0`, radial, `supp K ⊂ B̄(0,1)`, `∫ K² = 1`.
Its autocorrelation `k = kk d = HigherDimLFPP.autoCorr κ₀` is smooth, radial, `0 ≤ k ≤ 1 = k(0)`, `k = 0` outside `B(0,2)`.

* `kdot x t = ∂_t [k(e^{-t} x)] = -Dk(e^{-t}x)(e^{-t}x)` (`hasDerivAt_kk_exp`);
* bounds: `|kdot x t| ≤ C (e^{-t}‖x‖)²`, `kdot x t = 0` if `e^{-t}‖x‖ > 2` (`exists_abs_kdot_le`), hence
  `|kdot x t| ≤ C' e^{-|t - log ‖x‖|}` for `x ≠ 0` (`exists_abs_kdot_le_exp`);
* FTC: `∫ kdot x = 1` for `x ≠ 0` (`integral_kdot`), half lines (`integral_Ioi_kdot`, `integral_Iic_kdot`);
* the integrable profile `(1 + |s|) e^{-|s|}` (`integrable_one_add_abs_mul_exp_neg_abs`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open HigherDimLFPP (Rd)

namespace ConformalDimension.Field

variable {d : ℕ}

/-! ## The kernel `K = κ₀` and `k = K ⋆ K` -/

/-- `K = κ₀` is admissible. -/
theorem isLFPPKernel_kappa0 : HigherDimLFPP.IsLFPPKernel (HigherDimLQGMetric.kappa0 d) :=
  HigherDimLFPP.isLFPPKernel_bumpKernel d

/-- `K = κ₀` vanishes outside the open unit ball. -/
theorem kappa0_eq_zero {y : Rd d} (hy : 1 ≤ ‖y‖) : HigherDimLQGMetric.kappa0 d y = 0 := by
  simp only [HigherDimLQGMetric.kappa0, HigherDimLFPP.bumpKernel, HigherDimLFPP.bump0_eq_zero hy,
    zero_div]

/-- `k = K ⋆ K`: `k(x) = ∫ K(y) K(y + x) dy` (HigherDimLFPP's `autoCorr`). -/
abbrev kk (d : ℕ) : Rd d → ℝ := HigherDimLFPP.autoCorr (HigherDimLQGMetric.kappa0 d)

theorem kk_zero : kk d 0 = 1 := HigherDimLFPP.autoCorr_zero isLFPPKernel_kappa0

theorem kk_nonneg (x : Rd d) : 0 ≤ kk d x := HigherDimLFPP.autoCorr_nonneg isLFPPKernel_kappa0 x

theorem kk_le_one (x : Rd d) : kk d x ≤ 1 := HigherDimLFPP.autoCorr_le_one isLFPPKernel_kappa0 x

theorem kk_eq_zero {x : Rd d} (hx : 2 ≤ ‖x‖) : kk d x = 0 :=
  HigherDimLFPP.autoCorr_eq_zero_of_two_mul_le (fun _ hy => kappa0_eq_zero hy) (by linarith)

theorem kk_eq_of_norm_eq {x x' : Rd d} (h : ‖x‖ = ‖x'‖) : kk d x = kk d x' :=
  HigherDimLFPP.autoCorr_eq_of_norm_eq isLFPPKernel_kappa0 h

theorem contDiff_kk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kk d) :=
  HigherDimLFPP.contDiff_autoCorr isLFPPKernel_kappa0

theorem continuous_kk : Continuous (kk d) := contDiff_kk.continuous

theorem differentiable_kk : Differentiable ℝ (kk d) :=
  contDiff_kk.differentiable (by simp)

theorem tsupport_kk_subset : tsupport (kk d) ⊆ closedBall 0 2 := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (kk_eq_zero (not_le.1 h).le)

theorem hasCompactSupport_kk : HasCompactSupport (kk d) :=
  HigherDimLFPP.hasCompactSupport_autoCorr isLFPPKernel_kappa0

theorem fderiv_kk_zero : fderiv ℝ (kk d) 0 = 0 := by
  refine IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
  rw [kk_zero]
  exact kk_le_one x

theorem fderiv_kk_eq_zero {z : Rd d} (hz : 2 < ‖z‖) : fderiv ℝ (kk d) z = 0 := by
  by_contra h
  have h1 := support_fderiv_subset ℝ (f := kk d) h
  have h2 := tsupport_kk_subset h1
  rw [mem_closedBall, dist_zero_right] at h2
  linarith

/-- `Dk` is Lipschitz, hence `‖Dk(z)‖ ≤ C ‖z‖` (`Dk(0) = 0`). -/
theorem exists_norm_fderiv_kk_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Rd d, ‖fderiv ℝ (kk d) z‖ ≤ C * ‖z‖ := by
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (kk d)) :=
    contDiff_kk.fderiv_right (by simp)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_kk.fderiv ℝ) hcd (by simp)
  refine ⟨C, C.coe_nonneg, fun z => ?_⟩
  have h := hC.dist_le_mul z 0
  rwa [fderiv_kk_zero, dist_zero_right, dist_zero_right] at h

/-! ## The scale derivative `kdot x t = ∂_t k(e^{-t} x)` -/

/-- `∂_t [k(e^{-t} x)] = -Dk(e^{-t} x)(e^{-t} x)`. -/
def kdot (x : Rd d) (t : ℝ) : ℝ :=
  -(fderiv ℝ (kk d) (Real.exp (-t) • x)) (Real.exp (-t) • x)

theorem hasDerivAt_kk_exp (x : Rd d) (t : ℝ) :
    HasDerivAt (fun s => kk d (Real.exp (-s) • x)) (kdot x t) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) t :=
    (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s) • x) ((Real.exp (-t) * -1) • x) t :=
    h1.smul_const x
  have h3 := (differentiable_kk (Real.exp (-t) • x)).hasFDerivAt.comp_hasDerivAt t h2
  have e : (fderiv ℝ (kk d) (Real.exp (-t) • x)) ((Real.exp (-t) * -1) • x) = kdot x t := by
    rw [kdot, mul_neg_one, neg_smul, map_neg]
  rw [← e]
  exact h3

theorem kdot_zero_left (t : ℝ) : kdot (0 : Rd d) t = 0 := by
  simp only [kdot, smul_zero, map_zero, neg_zero]

theorem norm_exp_smul (t : ℝ) (x : Rd d) : ‖Real.exp (-t) • x‖ = Real.exp (-t) * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem continuous_kdot : Continuous fun p : Rd d × ℝ => kdot p.1 p.2 := by
  have hc : Continuous (fderiv ℝ (kk d)) := contDiff_kk.continuous_fderiv (by simp)
  have hz : Continuous fun p : Rd d × ℝ => Real.exp (-p.2) • p.1 :=
    (Real.continuous_exp.comp continuous_snd.neg).smul continuous_fst
  unfold kdot
  exact ((hc.comp hz).clm_apply hz).neg

theorem measurable_kdot : Measurable fun p : Rd d × ℝ => kdot p.1 p.2 :=
  continuous_kdot.measurable

/-- `|kdot x t| ≤ C (e^{-t} ‖x‖)²`, and `kdot x t = 0` when `e^{-t} ‖x‖ > 2`. -/
theorem exists_abs_kdot_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Rd d) (t : ℝ),
    |kdot x t| ≤ C * (Real.exp (-t) * ‖x‖) ^ 2 ∧ (2 < Real.exp (-t) * ‖x‖ → kdot x t = 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_kk_le (d := d)
  refine ⟨C, hC0, fun x t => ⟨?_, fun h => ?_⟩⟩
  · set z : Rd d := Real.exp (-t) • x with hz
    have hzn : ‖z‖ = Real.exp (-t) * ‖x‖ := norm_exp_smul t x
    rw [kdot, ← hz, abs_neg, ← Real.norm_eq_abs, ← hzn]
    calc ‖(fderiv ℝ (kk d) z) z‖ ≤ ‖fderiv ℝ (kk d) z‖ * ‖z‖ := (fderiv ℝ (kk d) z).le_opNorm z
      _ ≤ (C * ‖z‖) * ‖z‖ := by gcongr; exact hC z
      _ = C * ‖z‖ ^ 2 := by ring
  · rw [kdot, fderiv_kk_eq_zero (by rwa [norm_exp_smul]), zero_apply,
      neg_zero]

/-- **Exponential bound**: `|kdot x t| ≤ C e^{-|t - log ‖x‖|}` for `x ≠ 0`. -/
theorem exists_abs_kdot_le_exp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Rd d), x ≠ 0 → ∀ t : ℝ,
    |kdot x t| ≤ C * Real.exp (-|t - Real.log ‖x‖|) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_kdot_le (d := d)
  refine ⟨8 * C, by positivity, fun x hx t => ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : ℝ := t - Real.log ‖x‖ with hu
  have he : Real.exp (-t) * ‖x‖ = Real.exp (-u) := by
    rw [hu, neg_sub, Real.exp_sub, Real.exp_log hxn, Real.exp_neg]
    field_simp
  obtain ⟨h1, h2⟩ := hC x t
  rw [he] at h1 h2
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]
    calc |kdot x t| ≤ C * Real.exp (-u) ^ 2 := h1
      _ ≤ C * Real.exp (-u) := by
          gcongr
          have h0 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          nlinarith [Real.exp_pos (-u)]
      _ ≤ 8 * C * Real.exp (-u) := by nlinarith [Real.exp_pos (-u)]
  · rw [abs_of_neg hu0, neg_neg]
    by_cases h3 : 2 < Real.exp (-u)
    · rw [h2 h3, abs_zero]; positivity
    · push Not at h3
      have h4 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      calc |kdot x t| ≤ C * Real.exp (-u) ^ 2 := h1
        _ ≤ C * 4 := by gcongr; nlinarith [Real.exp_pos (-u)]
        _ ≤ 8 * C * Real.exp u := by
            have : 1 ≤ 2 * Real.exp u := by nlinarith [Real.exp_pos u, Real.exp_pos (-u)]
            nlinarith

/-! ## The profile `(1 + |s|) e^{-|s|}` -/

theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun s : ℝ => Real.exp (-(c * |s|)) := by
  have hI : IntegrableOn (fun s : ℝ => Real.exp (-c * s)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2 (exp_neg_integrableOn_Ioi 0 hc)
  have hh : Integrable ((Ici (0 : ℝ)).indicator fun s => Real.exp (-c * s)) :=
    (integrable_indicator_iff measurableSet_Ici).2 hI
  refine (hh.add hh.comp_neg).mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  have h0 : ∀ u : ℝ, 0 ≤ (Ici (0 : ℝ)).indicator (fun s => Real.exp (-c * s)) u := fun u =>
    indicator_nonneg (fun _ _ => (Real.exp_pos _).le) u
  rcases le_total 0 s with h | h
  · have e : (Ici (0 : ℝ)).indicator (fun s => Real.exp (-c * s)) s = Real.exp (-(c * |s|)) := by
      rw [indicator_of_mem (show s ∈ Ici (0 : ℝ) from h), abs_of_nonneg h, neg_mul]
    linarith [h0 (-s)]
  · have e : (Ici (0 : ℝ)).indicator (fun s => Real.exp (-c * s)) (-s) =
        Real.exp (-(c * |s|)) := by
      rw [indicator_of_mem (show -s ∈ Ici (0 : ℝ) from neg_nonneg.2 h), abs_of_nonpos h]
      ring_nf
    linarith [h0 s]

/-- The profile `(1 + |s|) e^{-|s|}` is integrable on `ℝ`. -/
theorem integrable_one_add_abs_mul_exp_neg_abs :
    Integrable fun s : ℝ => (1 + |s|) * Real.exp (-|s|) := by
  refine ((integrable_exp_neg_mul_abs (c := 1 / 2) (by norm_num)).const_mul 2).mono'
    (by fun_prop) (Eventually.of_forall fun s => ?_)
  have h1 : |s| / 2 + 1 ≤ Real.exp (|s| / 2) := Real.add_one_le_exp _
  have h2 : Real.exp (|s| / 2) * Real.exp (-|s|) = Real.exp (-(1 / 2 * |s|)) := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 + |s|) * Real.exp (-|s|) ≤ (2 * Real.exp (|s| / 2)) * Real.exp (-|s|) := by
        gcongr; linarith [abs_nonneg s]
    _ = 2 * Real.exp (-(1 / 2 * |s|)) := by rw [mul_assoc, h2]

/-! ## Limits and the fundamental theorem of calculus for `kdot` -/

theorem tendsto_exp_smul_atTop (x : Rd d) :
    Tendsto (fun t : ℝ => Real.exp (-t) • x) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa using h.smul_const x

theorem tendsto_kk_exp_atTop (x : Rd d) :
    Tendsto (fun t : ℝ => kk d (Real.exp (-t) • x)) atTop (𝓝 1) := by
  have h := (continuous_kk (d := d)).continuousAt.tendsto.comp (tendsto_exp_smul_atTop x)
  rwa [kk_zero] at h

theorem eventually_kk_exp_atBot {x : Rd d} (hx : x ≠ 0) :
    ∀ᶠ t : ℝ in atBot, kk d (Real.exp (-t) • x) = 0 := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h : Tendsto (fun t : ℝ => Real.exp (-t) * ‖x‖) atBot atTop :=
    (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_mul_const hxn
  filter_upwards [h.eventually_ge_atTop 2] with t ht
  exact kk_eq_zero (by rwa [norm_exp_smul])

theorem tendsto_kk_exp_atBot {x : Rd d} (hx : x ≠ 0) :
    Tendsto (fun t : ℝ => kk d (Real.exp (-t) • x)) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_kk_exp_atBot hx).mono fun _ h => h.symm)

theorem integrable_kdot (x : Rd d) : Integrable (kdot x) := by
  by_cases hx : x = 0
  · subst hx
    rw [show kdot (0 : Rd d) = 0 from funext kdot_zero_left]
    exact integrable_zero _ _ _
  obtain ⟨C, hC0, hC⟩ := exists_abs_kdot_le_exp (d := d)
  have hi : Integrable fun t : ℝ => C * Real.exp (-|t - Real.log ‖x‖|) := by
    simpa only [one_mul] using
      ((integrable_exp_neg_mul_abs (c := 1) one_pos).comp_sub_right (Real.log ‖x‖)).const_mul C
  refine hi.mono' (continuous_kdot.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact hC x hx t

/-- `∫_ℝ ∂_t k(e^{-t} x) dt = 1` for `x ≠ 0`. -/
theorem integral_kdot {x : Rd d} (hx : x ≠ 0) : ∫ t, kdot x t = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto (fun t => hasDerivAt_kk_exp x t) (integrable_kdot x)
    (tendsto_kk_exp_atBot hx) (tendsto_kk_exp_atTop x), sub_zero]

theorem continuous_kk_exp (x : Rd d) : Continuous fun t : ℝ => kk d (Real.exp (-t) • x) :=
  continuous_kk.comp ((Real.continuous_exp.comp continuous_neg).smul continuous_const)

/-- `∫_{(a,∞)} ∂_t k(e^{-t} x) dt = 1 - k(e^{-a} x)`. -/
theorem integral_Ioi_kdot (x : Rd d) (a : ℝ) :
    ∫ t in Ioi a, kdot x t = 1 - kk d (Real.exp (-a) • x) :=
  integral_Ioi_of_hasDerivAt_of_tendsto (continuous_kk_exp x).continuousWithinAt
    (fun t _ => hasDerivAt_kk_exp x t) (integrable_kdot x).integrableOn (tendsto_kk_exp_atTop x)

/-- `∫_{(-∞,a]} ∂_t k(e^{-t} x) dt = k(e^{-a} x)` for `x ≠ 0`. -/
theorem integral_Iic_kdot {x : Rd d} (hx : x ≠ 0) (a : ℝ) :
    ∫ t in Iic a, kdot x t = kk d (Real.exp (-a) • x) := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto (continuous_kk_exp x).continuousWithinAt
    (fun t _ => hasDerivAt_kk_exp x t) (integrable_kdot x).integrableOn (tendsto_kk_exp_atBot hx),
    sub_zero]

end ConformalDimension.Field
