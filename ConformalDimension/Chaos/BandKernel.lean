import ConformalDimension.Chaos.BandField
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Sphere.Cont

/-!
# The covariance kernel `G_t` of the band field and its sphere average `b_y(t)` (blueprint C §C.6.1.1 (a), (d))

`G_t(w) = ∫_{(e^{-t},1)} k(w/r) dr/r` (`bandG`, the Gram kernel of `bandT`, `inner_bandT`):

* `bandG_eq_integral_exp`: `G_t(w) = ∫_0^t k(e^u w) du` (`t ≥ 0`; substitution `r = e^{-u}`), the paper's (6.1);
* `continuous_bandG`: `(t, w) ↦ G_t(w)` is jointly continuous;
* `0 ≤ G_t(w) ≤ t` (`t ≥ 0`), `G_t(w) = 0` for `‖w‖ ≥ 2`, `G_t(w) ≤ max(0, log(2/‖w‖))` (`w ≠ 0`);
* `bX t y = ∫ G_t(u − y) σ(du)` (`σ` the uniform probability on the unit sphere): jointly continuous, `≥ 0`, `0` for
  `‖y‖ ≥ 3`, and `≤ B_* = log 2 + 2^d + 4` for all `t, y` (`bX_le`; `d ≥ 2`, via the logarithmic potential `F₁ ≤ 2^d`);
* `cTY t y x = G_t(x − y) − b_y(t)` (the covariance density of C.6.1.1 (d)), jointly continuous, with
  `cTY t x x = t − b_x(t)` (`t ≥ 0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open HigherDimLFPP (Rd)
open HigherDimLQGMetric (unitSphereProb)

namespace ConformalDimension.Chaos

open ConformalDimension.Field

variable {d : ℕ}

/-! ## `G_t` -/

theorem integrableOn_kk_div {a : ℝ} (ha : 0 < a) (b : ℝ) (w : Rd d) :
    IntegrableOn (fun r : ℝ => kk d (r⁻¹ • w) / r) (Ioo a b) :=
  HigherDimLFPP.integrableOn_autoCorr_div isLFPPKernel_kappa0 ha b w

theorem bandG_eq_intervalIntegral {t : ℝ} (ht : 0 ≤ t) (w : Rd d) :
    bandG t w = ∫ r in (Real.exp (-t))..1, kk d (r⁻¹ • w) / r := by
  rw [bandG, intervalIntegral.integral_of_le (Real.exp_le_one_iff.2 (by linarith)), integral_Ioc_eq_integral_Ioo]

/-- **The `u`-form of the kernel** (paper (6.1)): `G_t(w) = ∫_0^t k(e^u w) du` for `t ≥ 0`. -/
theorem bandG_eq_integral_exp {t : ℝ} (ht : 0 ≤ t) (w : Rd d) :
    bandG t w = ∫ u in (0 : ℝ)..t, kk d (Real.exp u • w) := by
  rw [bandG_eq_intervalIntegral ht]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-x)) x := by
    intro x _
    have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    simpa only [Function.comp_def, mul_neg, mul_one] using h
  have hcont' : ContinuousOn (fun x : ℝ => -Real.exp (-x)) (uIcc (0 : ℝ) t) :=
    (Real.continuous_exp.comp continuous_neg).neg.continuousOn
  have hg : ContinuousOn (fun r : ℝ => kk d (r⁻¹ • w) / r) ((fun u : ℝ => Real.exp (-u)) '' uIcc (0 : ℝ) t) := by
    have hpos : ∀ r ∈ (fun u : ℝ => Real.exp (-u)) '' uIcc (0 : ℝ) t, r ≠ 0 := by
      rintro _ ⟨u, -, rfl⟩; exact (Real.exp_pos _).ne'
    refine ContinuousOn.div ?_ continuousOn_id hpos
    exact continuous_kk.comp_continuousOn ((continuousOn_inv₀.mono fun r hr => hpos r hr).smul continuousOn_const)
  have h := intervalIntegral.integral_comp_mul_deriv' hderiv hcont' hg
  have e : ∀ u : ℝ, ((fun r : ℝ => kk d (r⁻¹ • w) / r) ∘ fun u => Real.exp (-u)) u * -Real.exp (-u) =
      -kk d (Real.exp u • w) := by
    intro u
    simp only [Function.comp_apply, Real.exp_neg, inv_inv]
    field_simp
  simp_rw [e, intervalIntegral.integral_neg, neg_zero, Real.exp_zero] at h
  have h2 := intervalIntegral.integral_symm (μ := volume) (f := fun r : ℝ => kk d (r⁻¹ • w) / r) 1
    (Real.exp (-t))
  linarith

theorem bandG_eq_integral_max (t : ℝ) (w : Rd d) :
    bandG t w = ∫ u in (0 : ℝ)..(max t 0), kk d (Real.exp u • w) := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, intervalIntegral.integral_same, bandG_of_nonpos h]
  · rw [max_eq_left h, bandG_eq_integral_exp h]

/-- `(t, w) ↦ G_t(w)` is jointly continuous. -/
theorem continuous_bandG : Continuous fun p : ℝ × Rd d => bandG p.1 p.2 := by
  simp_rw [bandG_eq_integral_max]
  have hf : Continuous (Function.uncurry fun (p : ℝ × Rd d) (u : ℝ) => kk d (Real.exp u • p.2)) :=
    continuous_kk.comp ((Real.continuous_exp.comp continuous_snd).smul (continuous_snd.comp continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0) hf
    (continuous_fst.max continuous_const)

theorem continuous_bandG_left (t : ℝ) : Continuous fun w : Rd d => bandG t w :=
  continuous_bandG.comp (continuous_const.prodMk continuous_id)

/-- `G_t(w) ≤ G_t(0) = t` for `t ≥ 0`. -/
theorem bandG_le_self {t : ℝ} (ht : 0 ≤ t) (w : Rd d) : bandG t w ≤ t := by
  have h : bandG t w ≤ bandG t (0 : Rd d) := by
    refine setIntegral_mono_on (integrableOn_kk_div (Real.exp_pos _) 1 w)
      (integrableOn_kk_div (Real.exp_pos _) 1 0) measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr.1
    rw [smul_zero, kk_zero]
    exact div_le_div_of_nonneg_right (kk_le_one _) hr0.le
  rwa [bandG_self ht] at h

/-- `G_t(w) = 0` for `‖w‖ ≥ 2` (the band only sees scales `< 1`). -/
theorem bandG_eq_zero_of_two_le (t : ℝ) {w : Rd d} (hw : 2 ≤ ‖w‖) : bandG t w = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr.1
  have h : 2 ≤ ‖r⁻¹ • w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
    have : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 hr.2.le
    nlinarith [norm_nonneg w]
  rw [kk_eq_zero h, zero_div]

/-- **Logarithmic bound**: `G_t(w) ≤ max(0, log(2/‖w‖))` for `w ≠ 0`. -/
theorem bandG_le_log (t : ℝ) {w : Rd d} (hw : 0 < ‖w‖) : bandG t w ≤ max 0 (Real.log (2 / ‖w‖)) := by
  rcases le_or_gt 2 ‖w‖ with h2 | h2
  · rw [bandG_eq_zero_of_two_le t h2]; exact le_max_left _ _
  set c : ℝ := ‖w‖ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by rw [hc]; linarith
  -- the integrand vanishes for `r ≤ c`
  have hzero : ∀ r ∈ Ioo (Real.exp (-t)) 1 \ Ioi c, kk d (r⁻¹ • w) / r = 0 := by
    rintro r ⟨hr, hrc⟩
    have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr.1
    have hrc' : r ≤ c := not_lt.1 hrc
    have h : 2 ≤ ‖r⁻¹ • w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), inv_mul_eq_div, le_div_iff₀ hr0]
      rw [hc] at hrc'; linarith
    rw [kk_eq_zero h, zero_div]
  have hsplit : bandG t w = ∫ r in Ioo (Real.exp (-t)) 1 ∩ Ioi c, kk d (r⁻¹ • w) / r :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo inter_subset_left
      fun r hr => hzero r ⟨hr.1, fun hrc => hr.2 ⟨hr.1, hrc⟩⟩
  have hint1 : IntegrableOn (fun r : ℝ => kk d (r⁻¹ • w) / r) (Ioo (Real.exp (-t)) 1 ∩ Ioi c) :=
    (integrableOn_kk_div (Real.exp_pos _) 1 w).mono_set inter_subset_left
  have hint2 : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo c 1) := HigherDimLFPP.integrableOn_inv_Ioo hc0 1
  have h1 : ∫ r in Ioo (Real.exp (-t)) 1 ∩ Ioi c, kk d (r⁻¹ • w) / r ≤
      ∫ r in Ioo (Real.exp (-t)) 1 ∩ Ioi c, r⁻¹ := by
    refine setIntegral_mono_on hint1 (hint2.mono_set fun r hr => ⟨hr.2, hr.1.2⟩)
      (measurableSet_Ioo.inter measurableSet_Ioi) fun r hr => ?_
    have hr0 : 0 < r := lt_trans hc0 hr.2
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hr0.le) (kk_le_one _)
  have h2' : ∫ r in Ioo (Real.exp (-t)) 1 ∩ Ioi c, r⁻¹ ≤ ∫ r in Ioo c 1, r⁻¹ := by
    refine setIntegral_mono_set hint2 ?_ (Eventually.of_forall fun r hr => ⟨hr.2, hr.1.2⟩)
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_)
    exact inv_nonneg.2 (hc0.trans hr.1).le
  have h3 : ∫ r in Ioo c 1, r⁻¹ = Real.log (2 / ‖w‖) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc1.le,
      integral_inv_of_pos hc0 one_pos, hc]
    congr 1; field_simp
  rw [hsplit]
  exact (h1.trans (h2'.trans h3.le)).trans (le_max_right _ _)

/-! ## The sphere average `b_y(t) = ∫ G_t(u − y) σ(du)` -/

/-- `b_y(t) = ∫ G_t(u − y) σ(du)`, `σ` the uniform probability measure on the unit sphere. -/
def bX (t : ℝ) (y : Rd d) : ℝ := ∫ u, bandG t (u - y) ∂(unitSphereProb d)

theorem continuous_bX : Continuous fun p : ℝ × Rd d => bX p.1 p.2 :=
  HigherDimLQGMetric.continuous_integral_unitSphereProb (g := fun (p : ℝ × Rd d) (u : Rd d) => bandG p.1 (u - p.2))
    (continuous_bandG.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.sub (continuous_snd.comp continuous_fst))))

theorem integrable_bandG_sphere (t : ℝ) (y : Rd d) :
    Integrable (fun u => bandG t (u - y)) (unitSphereProb d) :=
  HigherDimLQGMetric.integrable_unitSphereProb_of_continuous
    ((continuous_bandG_left t).comp (continuous_id.sub continuous_const))

theorem bX_nonneg (t : ℝ) (y : Rd d) : 0 ≤ bX t y :=
  integral_nonneg fun u => bandG_nonneg t (u - y)

/-- `b_y(t) = 0` for `‖y‖ ≥ 3`. -/
theorem bX_eq_zero_of_three_le (t : ℝ) {y : Rd d} (hy : 3 ≤ ‖y‖) : bX t y = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [HigherDimLQGMetric.ae_unitSphereProb_norm_eq_one d] with u hu
  refine bandG_eq_zero_of_two_le t ?_
  have := norm_sub_norm_le y u
  rw [norm_sub_rev]
  linarith

theorem log_two_div_le {s : ℝ} (hs : 0 < s) : max 0 (Real.log (2 / s)) ≤ Real.log 2 + -Real.log s + s := by
  have h1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine max_le (by linarith) ?_
  rw [Real.log_div (by norm_num) hs.ne']
  linarith

/-- **Uniform bound** `0 ≤ b_y(t) ≤ B_* = log 2 + 2^d + 4` for all `t` and `y` (`d ≥ 2`). -/
theorem bX_le (hd : 2 ≤ d) (t : ℝ) (y : Rd d) : bX t y ≤ Real.log 2 + 2 ^ d + 4 := by
  have hB : 0 ≤ Real.log 2 + 2 ^ d + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
  rcases le_or_gt 3 ‖y‖ with hy | hy
  · rw [bX_eq_zero_of_three_le t hy]; exact hB
  have hσ := HigherDimLQGMetric.isProbabilityMeasure_unitSphereProb (d := d) (by omega)
  -- `σ{y} = 0`
  have hsing : unitSphereProb d {y} = 0 := by
    have h : ∀ s : ℝ, 0 < s → (unitSphereProb d).real {y} ≤ 2 ^ d * s := fun s hs =>
      (measureReal_mono (singleton_subset_iff.2 (mem_closedBall_self hs.le))).trans
        (HigherDimLQGMetric.unitSphereProb_smallBall hd y s hs)
    have h0 : (unitSphereProb d).real {y} ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have := h (ε / (2 * 2 ^ d)) (by positivity)
      have e : (2 : ℝ) ^ d * (ε / (2 * 2 ^ d)) = ε / 2 := by field_simp
      linarith
    have h1 : (unitSphereProb d).real {y} = 0 := le_antisymm h0 measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at h1
  have hne : ∀ᵐ u ∂(unitSphereProb d), u ≠ y := by
    rw [ae_iff]; simpa only [ne_eq, not_not, ofPred_eq_eq_singleton] using hsing
  have hlog := HigherDimLQGMetric.integrable_log_norm_sub_unitSphereProb hd y
  have hnorm : Integrable (fun u => ‖y - u‖) (unitSphereProb d) :=
    HigherDimLQGMetric.integrable_unitSphereProb_of_continuous (continuous_const.sub continuous_id).norm
  have hpt : ∀ᵐ u ∂(unitSphereProb d), bandG t (u - y) ≤ Real.log 2 + -Real.log ‖y - u‖ + ‖y - u‖ := by
    filter_upwards [hne] with u hu
    have hs : 0 < ‖u - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hu)
    refine (bandG_le_log t hs).trans ?_
    rw [norm_sub_rev u y] at hs ⊢
    exact log_two_div_le hs
  have hlog' : Integrable (fun u => -Real.log ‖y - u‖) (unitSphereProb d) := hlog.neg
  have hint1 : Integrable (fun u => Real.log 2 + -Real.log ‖y - u‖) (unitSphereProb d) :=
    (integrable_const _).add hlog'
  have hint : Integrable (fun u => Real.log 2 + -Real.log ‖y - u‖ + ‖y - u‖) (unitSphereProb d) :=
    hint1.add hnorm
  refine (integral_mono_ae (integrable_bandG_sphere t y) hint hpt).trans ?_
  have e : ∫ u, (Real.log 2 + -Real.log ‖y - u‖ + ‖y - u‖) ∂(unitSphereProb d) =
      Real.log 2 + ∫ u, -Real.log ‖y - u‖ ∂(unitSphereProb d) + ∫ u, ‖y - u‖ ∂(unitSphereProb d) := by
    rw [integral_add hint1 hnorm, integral_add (integrable_const _) hlog', integral_const, probReal_univ,
      one_smul]
  rw [e]
  have h1 : ∫ u, -Real.log ‖y - u‖ ∂(unitSphereProb d) ≤ 2 ^ d := HigherDimLQGMetric.sphPot_le hd y
  have h2 : ∫ u, ‖y - u‖ ∂(unitSphereProb d) ≤ ‖y‖ + 1 := by
    have h := integral_mono_ae hnorm (integrable_const (‖y‖ + 1)) (by
      filter_upwards [HigherDimLQGMetric.ae_unitSphereProb_norm_eq_one d] with u hu
      have := norm_sub_le y u
      linarith)
    rwa [integral_const, probReal_univ, one_smul] at h
  linarith

/-! ## The covariance density `c_{t,y}(x) = G_t(x − y) − b_y(t)` -/

/-- `c_{t,y}(x) = G_t(x − y) − b_y(t)`: the covariance density of the normalized field with `H_t(y)`
(blueprint C.6.1.1 (d)). -/
def cTY (t : ℝ) (y x : Rd d) : ℝ := bandG t (x - y) - bX t y

theorem continuous_cTY : Continuous fun q : ℝ × Rd d × Rd d => cTY q.1 q.2.1 q.2.2 :=
  (continuous_bandG.comp (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).sub
    (continuous_fst.comp continuous_snd)))).sub
    (continuous_bX.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

/-- `c_{t,x}(x) = t − b_x(t)` for `t ≥ 0`. -/
theorem cTY_self {t : ℝ} (ht : 0 ≤ t) (x : Rd d) : cTY t x x = t - bX t x := by
  rw [cTY, sub_self, bandG_self ht]

end ConformalDimension.Chaos
