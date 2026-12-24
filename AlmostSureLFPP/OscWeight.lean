import AlmostSureLFPP.StatementCheckField
import HigherDimLFPPAS.Gauss.Increment
import HigherDimLQGMetric.ConvField.RadialPair

/-!
# J13, part 1: the increments of `h ∗ κ_ε` for a compactly supported mollifier

`fld κ h (t, x) = (h ∗ κ_{e^{-t}})(x)`. For the pinned field `h` in dimension `d ≥ 2`, `E (fld (t,x) - fld (t',x'))² ≤ C (|t - t'| + e^{max(t,t')} ‖x - x'‖)`, `|t - t'| ≤ 1` (`exists_increment`).
The proof is that of `HigherDimLFPPAS.Gauss.exists_integral_sq_convMollify_sub_le_F2b` (there `K` is the kernel with symbol from a seed, here any mollifier):
`(h ∗ κ_ε)(x) = ∫ w(u) h_{εu}(x) du` with `w(u) = ω_d u^{d-1} κ(u e₁)` (`ae_radial`) and Minkowski's inequality in `L²`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric
open HigherDimLQGMetric (IsNormalizedLGF sphereAvg)
open HigherDimLFPP (e₁)
open HigherDimLFPPAS.Gauss

namespace AlmostSureLFPP.Osc
variable {d : ℕ}

/-- the depth `t` as a cutoff `e^{-t}` -/
def sc (t : ℝ) : Scale := ⟨Real.exp (-t), Real.exp_pos _⟩

/-- `(t, x) ↦ (h ∗ κ_{e^{-t}})(x)` -/
def fld {Ω : Type} (κ : Mollifier d) (h : Ω → Distribution d) (q : ℝ × Space d) (ω : Ω) : ℝ := mollify κ (sc q.1) (h ω) q.2

/-- the surface measure of the unit sphere -/
def area (d : ℕ) : ℝ := ((volume : Measure (Space d)).toSphere univ).toReal

/-- the radial weight `ω_d u^{d-1} κ(u e₁)` -/
def wt (κ : Mollifier d) (u : ℝ) : ℝ := area d * u ^ (d - 1) * κ.1 (u • e₁ d)

theorem continuous_wt (κ : Mollifier d) : Continuous (wt κ) := by
  have h := HigherDimLQGMetric.l2b_continuous_radial_weight κ.1 (0 : Space d)
  simp only [zero_add] at h
  exact h

/-- the weight times a function which is integrable on every `[0,R]` is integrable on `(0,∞)` -/
theorem integrable_wt_mul (hd : 2 ≤ d) (κ : Mollifier d) {g : ℝ → ℝ} (hg : ∀ R : ℝ, 0 ≤ R → IntegrableOn g (Icc 0 R)) :
    Integrable (fun u => |wt κ u| * g u) (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨R, hR0, hR⟩ := HigherDimLQGMetric.l2b_exists_radial_weight_support hd κ.1 (0 : Space d)
  refine IntegrableOn.of_forall_sdiff_eq_zero ((hg R hR0).continuousOn_mul (continuous_wt κ).abs.continuousOn isCompact_Icc) measurableSet_Ioi fun r ⟨hr, hn⟩ => ?_
  have hRr : R < r := by
    by_contra hle
    exact hn ⟨(show (0 : ℝ) < r from hr).le, le_of_not_gt hle⟩
  have h0 : wt κ r = 0 := by
    have h := hR r hRr
    rw [zero_add] at h
    exact h
  rw [h0, abs_zero, zero_mul]

theorem integrable_wt_log (hd : 2 ≤ d) (κ : Mollifier d) (a b : ℝ) : Integrable (fun u => |wt κ u| * (a + b * |Real.log u|)) (volume.restrict (Ioi (0 : ℝ))) :=
  integrable_wt_mul hd κ fun R hR => by
    have h : IntegrableOn Real.log (Icc 0 R) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact intervalIntegral.intervalIntegrable_log'
    exact (integrableOn_const (by simp)).add (h.abs.const_mul b)

theorem integrable_wt_rpow (hd : 2 ≤ d) (κ : Mollifier d) : Integrable (fun u => |wt κ u| * u ^ (-(1 / 2 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) :=
  integrable_wt_mul hd κ fun R hR => by
    rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)

theorem integrable_wt_abs (hd : 2 ≤ d) (κ : Mollifier d) : Integrable (fun u => |wt κ u|) (volume.restrict (Ioi (0 : ℝ))) := by
  simpa only [zero_mul, add_zero, mul_one] using integrable_wt_log hd κ 1 0

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}

/-- `(h ∗ κ_ε)(z) = ∫ w(u) h_{εu}(z) du` -/
theorem ae_radial (hd : 2 ≤ d) (κ : Mollifier d) (hh : IsNormalizedLGF h P) (ε : Scale) (z : Space d) :
    ∀ᵐ ω ∂P, mollify κ ε (h ω) z = ∫ u in Ioi (0 : ℝ), wt κ u * sphScaleF2b h ε.1 z ω u := by
  have hε := ε.2
  have hax : ∀ r : ℝ, mollifierTest κ ε z (z + r • e₁ d) = (ε.1 ^ d)⁻¹ * κ.1 ((ε.1⁻¹ * r) • e₁ d) := fun r => by
    rw [mollifierTest_apply]
    congr 1
    refine κ.2.2.1 _ _ ?_
    rw [show z - (z + r • e₁ d) = -(r • e₁ d) by abel, smul_neg, norm_neg, smul_smul]
  have hφ : ∀ x : Space d, mollifierTest κ ε z x = mollifierTest κ ε z (z + ‖x - z‖ • e₁ d) := fun x => by
    rw [hax, mollifierTest_apply]
    congr 1
    refine κ.2.2.1 _ _ ?_
    rw [norm_smul, norm_smul, norm_mul, HigherDimLFPP.norm_e₁ (by omega : 0 < d), mul_one, norm_norm, norm_sub_rev]
  filter_upwards [HigherDimLQGMetric.l2b_ae_radial_pairing hd hh.1 (mollifierTest κ ε z) z hφ] with ω hω
  change h ω (mollifierTest κ ε z) = _
  rw [hω]
  have hs := integral_comp_mul_left_Ioi (fun r : ℝ => r ^ (d - 1) * mollifierTest κ ε z (z + r • e₁ d) * sphereAvg (h ω) r z) 0 hε
  rw [mul_zero, smul_eq_mul] at hs
  have h2 : ∀ u : ℝ, wt κ u * sphScaleF2b h ε.1 z ω u = area d * (ε.1 * ((ε.1 * u) ^ (d - 1) * mollifierTest κ ε z (z + (ε.1 * u) • e₁ d) * sphereAvg (h ω) (ε.1 * u) z)) := fun u => by
    have hp : ε.1 ^ d = ε.1 * ε.1 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [hax, inv_mul_cancel_left₀ hε.ne', hp, mul_pow, wt, sphScaleF2b]
    have := (pow_pos hε (d - 1)).ne'
    have := hε.ne'
    field_simp
  simp_rw [h2]
  rw [integral_const_mul, integral_const_mul, hs, mul_inv_cancel_left₀ hε.ne']
  rfl

/-- `∫ |w(u)| ‖h_{εu}(z)‖_{L²} du < ∞` -/
theorem integrable_wt_l2 (hd : 2 ≤ d) (κ : Mollifier d) (hh : IsNormalizedLGF h P) {ε : ℝ} (hε : 0 < ε) (z : Space d) :
    Integrable (fun u => |wt κ u| * l2SecF2b P (sphScaleF2b h ε z) u) (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨K, hK⟩ := exists_abs_integral_sq_sphereAvg_sub_abs_log_le_F2b hd ‖z‖
  refine Integrable.mono' (integrable_wt_log hd κ (1 + |K| + |Real.log ε|) 1) ?_ ?_
  · exact ((continuous_wt κ).abs.measurable.mul (measurable_l2SecF2b (measurable_sphScaleF2b hh ε z))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := hu
    have hm2 : ∫ ω, sphScaleF2b h ε z ω u ^ 2 ∂P ≤ |K| + |Real.log ε| + |Real.log u| := by
      have habs : |Real.log (ε * u)| ≤ |Real.log ε| + |Real.log u| := by
        rw [Real.log_mul hε.ne' hu0.ne']; exact abs_add_le _ _
      have := (abs_le.mp (hK hh (mul_pos hε hu0) z le_rfl)).2
      have hK0 := le_abs_self K
      simp only [sphScaleF2b]
      linarith
    have hsq : l2SecF2b P (sphScaleF2b h ε z) u ≤ 1 + |K| + |Real.log ε| + 1 * |Real.log u| := by
      unfold l2SecF2b
      have h0 : 0 ≤ |K| + |Real.log ε| + |Real.log u| := by positivity
      refine (Real.sqrt_le_sqrt hm2).trans ?_
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (l2SecF2b_nonneg P (sphScaleF2b h ε z) u)]
    exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)

/-- **The increments**: `E (fld (t,x) - fld (t',x'))² ≤ C (|t - t'| + e^{max(t,t')} ‖x - x'‖)` for `|t - t'| ≤ 1`; `C` depends on `d` and `κ` only. -/
theorem exists_increment (hd : 2 ≤ d) (κ : Mollifier d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}, IsNormalizedLGF h P → ∀ t t' : ℝ, |t - t'| ≤ 1 → ∀ x x' : Space d,
      ∫ ω, (fld κ h (t, x) ω - fld κ h (t', x') ω) ^ 2 ∂P ≤ C * (|t - t'| + Real.exp (max t t') * ‖x - x'‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_sq_sphereAvg_sub_le_F2b hd
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hμ
  set k₀ : ℝ := ∫ u, |wt κ u| ∂μ with hk₀
  set k₁ : ℝ := ∫ u, |wt κ u| * u ^ (-(1 / 2 : ℝ)) ∂μ with hk₁
  have hw0 : Integrable (fun u => |wt κ u|) μ := integrable_wt_abs hd κ
  have hw1 : Integrable (fun u => |wt κ u| * u ^ (-(1 / 2 : ℝ))) μ := integrable_wt_rpow hd κ
  refine ⟨4 * C * k₀ ^ 2 + 2 * C * k₁ ^ 2, by positivity, fun {Ω} _ {P} _ {h} hh t t' htt x x' => ?_⟩
  set ε : ℝ := Real.exp (-t) with hεdef
  set ε' : ℝ := Real.exp (-t') with hε'def
  have hε : 0 < ε := Real.exp_pos _
  have hε' : 0 < ε' := Real.exp_pos _
  let Δ : Ω → ℝ → ℝ := fun ω u => sphScaleF2b h ε x ω u - sphScaleF2b h ε' x' ω u
  have hwm : Measurable (wt κ) := (continuous_wt κ).measurable
  have hYm := measurable_sphScaleF2b hh ε x
  have hY'm := measurable_sphScaleF2b hh ε' x'
  have hΔm : Measurable fun q : Ω × ℝ => Δ q.1 q.2 := hYm.sub hY'm
  have hΔ2 : ∀ᵐ u ∂μ, MemLp (fun ω => Δ ω u) 2 P := by
    filter_upwards [ae_memLp_sphScaleF2b hd hh hε x, ae_memLp_sphScaleF2b hd hh hε' x'] with u h1 h2
    exact h1.sub h2
  have hae : (fun ω => (fld κ h (t, x) ω - fld κ h (t', x') ω) ^ 2) =ᵐ[P] fun ω => (∫ u, wt κ u * Δ ω u ∂μ) ^ 2 := by
    filter_upwards [ae_radial hd κ hh (sc t) x, ae_radial hd κ hh (sc t') x',
      ae_integrable_mul_F2b hwm hYm (ae_memLp_sphScaleF2b hd hh hε x) (integrable_wt_l2 hd κ hh hε x),
      ae_integrable_mul_F2b hwm hY'm (ae_memLp_sphScaleF2b hd hh hε' x') (integrable_wt_l2 hd κ hh hε' x')] with ω h1 h2 hi1 hi2
    have h1' : fld κ h (t, x) ω = ∫ u, wt κ u * sphScaleF2b h ε x ω u ∂μ := h1
    have h2' : fld κ h (t', x') ω = ∫ u, wt κ u * sphScaleF2b h ε' x' ω u ∂μ := h2
    have h3 : ∀ u, wt κ u * Δ ω u = wt κ u * sphScaleF2b h ε x ω u - wt κ u * sphScaleF2b h ε' x' ω u := fun u => mul_sub _ _ _
    change (fld κ h (t, x) ω - fld κ h (t', x') ω) ^ 2 = (∫ u, wt κ u * Δ ω u ∂μ) ^ 2
    simp_rw [h3]
    rw [h1', h2', integral_sub hi1 hi2]
  rw [integral_congr_ae hae]
  set a : ℝ := √(2 * C * |t - t'|) with ha
  set b : ℝ := √(C * Real.exp (max t t') * ‖x - x'‖) with hb
  have hsec : ∀ u : ℝ, 0 < u → l2SecF2b P Δ u ≤ a + b * u ^ (-(1 / 2 : ℝ)) := by
    intro u hu
    have hle : ∫ ω, Δ ω u ^ 2 ∂P ≤ 2 * C * |t - t'| + C * Real.exp (max t t') * ‖x - x'‖ / u := by
      refine (hC hh.1 (mul_pos hε hu) (mul_pos hε' hu) x x').trans ?_
      rw [mul_div_assoc]
      calc C * ((‖x - x'‖ + |ε * u - ε' * u|) / min (ε * u) (ε' * u)) ≤ C * (2 * |t - t'| + Real.exp (max t t') * ‖x - x'‖ / u) :=
            mul_le_mul_of_nonneg_left (scale_ratio_le_F2b htt hu) hC0
        _ = _ := by ring
    unfold l2SecF2b
    refine (Real.sqrt_le_sqrt hle).trans ((sqrt_add_le_F2b (by positivity) (by positivity)).trans (le_of_eq ?_))
    rw [Real.sqrt_div' _ hu.le, div_eq_mul_inv, Real.sqrt_eq_rpow u, ← Real.rpow_neg hu.le]
  have he : (fun u => |wt κ u| * (a + b * u ^ (-(1 / 2 : ℝ)))) = fun u => a * |wt κ u| + b * (|wt κ u| * u ^ (-(1 / 2 : ℝ))) := by
    funext u; ring
  have hdom : Integrable (fun u => |wt κ u| * (a + b * u ^ (-(1 / 2 : ℝ)))) μ := by
    rw [he]; exact (hw0.const_mul a).add (hw1.const_mul b)
  have hΔint : Integrable (fun u => |wt κ u| * l2SecF2b P Δ u) μ := by
    refine hdom.mono' ((continuous_wt κ).abs.measurable.mul (measurable_l2SecF2b hΔm)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (l2SecF2b_nonneg P Δ u)]
    exact mul_le_mul_of_nonneg_left (hsec u hu) (abs_nonneg _)
  refine (integral_sq_integral_le_F2b hwm hΔm hΔ2 hΔint).trans ?_
  have hS : ∫ u, |wt κ u| * l2SecF2b P Δ u ∂μ ≤ a * k₀ + b * k₁ := by
    have hval : ∫ u, |wt κ u| * (a + b * u ^ (-(1 / 2 : ℝ))) ∂μ = a * k₀ + b * k₁ := by
      rw [he, integral_add (hw0.const_mul a) (hw1.const_mul b), integral_const_mul, integral_const_mul]
    rw [← hval]
    exact integral_mono_ae hΔint hdom ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => mul_le_mul_of_nonneg_left (hsec u hu) (abs_nonneg _)))
  have hS0 : 0 ≤ ∫ u, |wt κ u| * l2SecF2b P Δ u ∂μ := integral_nonneg fun u => mul_nonneg (abs_nonneg _) (l2SecF2b_nonneg P Δ u)
  have ha2 : a ^ 2 = 2 * C * |t - t'| := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = C * Real.exp (max t t') * ‖x - x'‖ := Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ C * k₀ ^ 2 * (Real.exp (max t t') * ‖x - x'‖) := by positivity
  have hx1 : 0 ≤ C * k₁ ^ 2 * |t - t'| := by positivity
  calc (∫ u, |wt κ u| * l2SecF2b P Δ u ∂μ) ^ 2 ≤ (a * k₀ + b * k₁) ^ 2 := pow_le_pow_left₀ hS0 hS 2
    _ ≤ 2 * (a ^ 2 * k₀ ^ 2) + 2 * (b ^ 2 * k₁ ^ 2) := by nlinarith [sq_nonneg (a * k₀ - b * k₁)]
    _ = 4 * C * k₀ ^ 2 * |t - t'| + 2 * C * k₁ ^ 2 * (Real.exp (max t t') * ‖x - x'‖) := by rw [ha2, hb2]; ring
    _ ≤ _ := by nlinarith [hx0, hx1]

end AlmostSureLFPP.Osc
