import ConformalDimension.Field.ProjP

/-!
# White-noise vectors of the field (3.1), the radial Brownian motion and the residual (blueprint B §B4.1–B4.2)

All vectors live in `WN d = L²(ℝ × ℝ^d)` (scale coordinate first), kernel `K = κ₀`, `K_r(z) = r^{-(d+1)/2} K(z/r)`
(`HigherDimLFPP.scaleKernel`).

* `bmVec t` (`b_{0,t}` with the sign of (3.2)): `bandVec κ₀ e^t 1 0 − bandVec κ₀ 1 e^t 0`, so that
  `B_t = W(bmVec t)`; `⟪bmVec s, bmVec t⟫ = (|s| + |t| − |s − t|)/2` (`inner_bmVec`), representative `bmFun`.
* `kVec φ` (`k^φ` of (3.1)): `gramVec (φ − (∫φ)θ) − (∫φ) wnsPt 1 0`, representative
  `kFun φ (r, y) = 1_{r>0} ∫ φ(x) K_r(x − y) dx − 1_{r≥1} K_r(−y) ∫ φ` (`coeFn_kVec`).
* `radVec φ` (`Π k^φ`, the radial part): representative `1_{r>0} m_φ(r) K_r(−y)`,
  `m_φ(r) = ∫ φ(x) k(x/r) dx − 1_{r≥1} ∫ φ` (`mFun`).
* `resVec φ = kVec φ − radVec φ` (`Π^⊥ k^φ`), representative
  `resFun φ (r, y) = 1_{r>0} [∫ φ(x) K_r(x − y) dx − K_r(−y) ∫ φ(x) k(x/r) dx]` (`resFun_apply`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
open HigherDimLFPP (Rd WN scaleKernel bandVec bandKernel)
open HigherDimLQGMetric (DistRd TestRd kappa0)

namespace ConformalDimension.Field

variable {d : ℕ}

/-! ## The radial Brownian vectors `bmVec t` -/

theorem bandVec_eq_zero_of_le {a b : ℝ} (ha : 0 < a) (hab : b ≤ a) (z : Rd d) :
    bandVec (kappa0 d) a b z = 0 := by
  refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
  exact HigherDimLFPP.inner_bandVec_eq_zero_of_le isLFPPKernel_kappa0 ha ha (by simpa using hab) z z

theorem inner_bandVec_zero {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hle : max a a' ≤ min b b') :
    ⟪bandVec (kappa0 d) a b 0, bandVec (kappa0 d) a' b' 0⟫ = Real.log (min b b' / max a a') := by
  rw [HigherDimLFPP.inner_bandVec isLFPPKernel_kappa0 ha ha']
  simp_rw [sub_self, smul_zero, HigherDimLFPP.autoCorr_zero isLFPPKernel_kappa0, one_div]
  have hm : 0 < max a a' := lt_max_of_lt_left ha
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  exact integral_inv_of_pos hm (lt_of_lt_of_le hm hle)

/-- `b_{0,t}` with the sign of (3.2): `B_t = W(bmVec t)`; `bmVec t = −b_{0,t}` (`t ≥ 0`), `b_{t,0}` (`t < 0`). -/
def bmVec (t : ℝ) : WN d :=
  bandVec (kappa0 d) (Real.exp t) 1 0 - bandVec (kappa0 d) 1 (Real.exp t) 0

theorem bmVec_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    bmVec (d := d) t = -bandVec (kappa0 d) 1 (Real.exp t) 0 := by
  rw [bmVec, bandVec_eq_zero_of_le (Real.exp_pos t) (Real.one_le_exp ht), zero_sub]

theorem bmVec_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    bmVec (d := d) t = bandVec (kappa0 d) (Real.exp t) 1 0 := by
  rw [bmVec, bandVec_eq_zero_of_le one_pos (Real.exp_le_one_iff.2 ht), sub_zero]

theorem bmVec_zero : bmVec (d := d) 0 = 0 := by
  rw [bmVec_of_nonneg le_rfl, Real.exp_zero, bandVec_eq_zero_of_le one_pos le_rfl, neg_zero]

/-- `B_{-t} = H_t(0)` for `t ≥ 0` (blueprint C, B-i): `bmVec (-t) = k_{e^{-t}, 1, 0}`. -/
theorem bmVec_neg {t : ℝ} (ht : 0 ≤ t) :
    bmVec (d := d) (-t) = bandVec (kappa0 d) (Real.exp (-t)) 1 0 :=
  bmVec_of_nonpos (by linarith)

/-- **Two-sided Brownian covariance**: `⟪bmVec s, bmVec t⟫ = (|s| + |t| − |s − t|)/2`. -/
theorem inner_bmVec (s t : ℝ) :
    ⟪bmVec (d := d) s, bmVec (d := d) t⟫ = (|s| + |t| - |s - t|) / 2 := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [bmVec_of_nonneg hs, bmVec_of_nonneg ht, inner_neg_left, inner_neg_right, neg_neg,
      inner_bandVec_zero one_pos one_pos (by simp [Real.one_le_exp hs, Real.one_le_exp ht]),
      max_self, div_one]
    rcases le_total s t with hst | hst
    · rw [min_eq_left (Real.exp_le_exp.2 hst), Real.log_exp, abs_of_nonneg hs, abs_of_nonneg ht,
        abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right (Real.exp_le_exp.2 hst), Real.log_exp, abs_of_nonneg hs, abs_of_nonneg ht,
        abs_of_nonneg (by linarith)]; ring
  · rw [bmVec_of_nonneg hs, bmVec_of_nonpos ht, inner_neg_left,
      HigherDimLFPP.inner_bandVec_eq_zero_of_le isLFPPKernel_kappa0 one_pos (Real.exp_pos t)
        (by simp [Real.one_le_exp hs, Real.exp_le_one_iff.2 ht]) 0 0,
      neg_zero, abs_of_nonneg hs, abs_of_nonpos ht, abs_of_nonneg (by linarith)]; ring
  · rw [bmVec_of_nonpos hs, bmVec_of_nonneg ht, inner_neg_right,
      HigherDimLFPP.inner_bandVec_eq_zero_of_le isLFPPKernel_kappa0 (Real.exp_pos s) one_pos
        (by simp [Real.one_le_exp ht, Real.exp_le_one_iff.2 hs]) 0 0,
      neg_zero, abs_of_nonpos hs, abs_of_nonneg ht, abs_of_nonpos (by linarith)]; ring
  · rw [bmVec_of_nonpos hs, bmVec_of_nonpos ht,
      inner_bandVec_zero (Real.exp_pos s) (Real.exp_pos t)
        (by simp [Real.exp_le_one_iff.2 hs, Real.exp_le_one_iff.2 ht]), min_self]
    rcases le_total s t with hst | hst
    · rw [max_eq_right (Real.exp_le_exp.2 hst), one_div, Real.log_inv, Real.log_exp,
        abs_of_nonpos hs, abs_of_nonpos ht, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left (Real.exp_le_exp.2 hst), one_div, Real.log_inv, Real.log_exp,
        abs_of_nonpos hs, abs_of_nonpos ht, abs_of_nonneg (by linarith)]; ring

theorem norm_bmVec_sq (t : ℝ) : ‖bmVec (d := d) t‖ ^ 2 = |t| := by
  rw [← real_inner_self_eq_norm_sq, inner_bmVec, sub_self, abs_zero, sub_zero]; ring

theorem norm_bmVec_sub_sq (s t : ℝ) : ‖bmVec (d := d) s - bmVec (d := d) t‖ ^ 2 = |s - t| := by
  rw [norm_sub_sq_real, norm_bmVec_sq, norm_bmVec_sq, inner_bmVec]; ring

/-- The scale profile `σ_t(r) = 1_{(e^t, 1)}(r) − 1_{(1, e^t)}(r)` of `bmVec t`. -/
def bmSigma (t r : ℝ) : ℝ := (Ioo (Real.exp t) 1).indicator 1 r - (Ioo 1 (Real.exp t)).indicator 1 r

/-- The representative of `bmVec t`: `(r, y) ↦ σ_t(r) K_r(0 − y)`. -/
def bmFun (t : ℝ) (p : ℝ × Rd d) : ℝ := bmSigma t p.1 * scaleKernel (kappa0 d) p.1 (0 - p.2)

theorem bandKernel_zero_eq (a b : ℝ) (p : ℝ × Rd d) :
    bandKernel (kappa0 d) a b 0 p = (Ioo a b).indicator 1 p.1 * scaleKernel (kappa0 d) p.1 (0 - p.2) := by
  simp only [HigherDimLFPP.bandKernel, indicator_apply, Pi.one_apply]
  split_ifs <;> simp

theorem coeFn_bmVec (t : ℝ) : (bmVec (d := d) t : ℝ × Rd d → ℝ) =ᵐ[volume] bmFun t := by
  filter_upwards [Lp.coeFn_sub (bandVec (kappa0 d) (Real.exp t) 1 0) (bandVec (kappa0 d) 1 (Real.exp t) 0),
    HigherDimLFPP.coeFn_bandVec isLFPPKernel_kappa0 (Real.exp_pos t) 1 (0 : Rd d),
    HigherDimLFPP.coeFn_bandVec isLFPPKernel_kappa0 one_pos (Real.exp t) (0 : Rd d)] with p h1 h2 h3
  rw [bmVec, h1, Pi.sub_apply, h2, h3, bandKernel_zero_eq, bandKernel_zero_eq, bmFun, bmSigma]
  ring

theorem measurable_scaleKernel_zero :
    Measurable fun p : ℝ × Rd d => scaleKernel (kappa0 d) p.1 (0 - p.2) := by
  unfold scaleKernel
  exact (measurable_fst.pow_const _).mul ((isLFPPKernel_kappa0 (d := d)).continuous.measurable.comp
    (measurable_fst.inv.smul (measurable_const.sub measurable_snd)))

theorem measurable_bmSigma : Measurable fun q : ℝ × ℝ => bmSigma q.1 q.2 := by
  unfold bmSigma
  have h1 : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioo (Real.exp q.1) 1} :=
    (measurableSet_lt (Real.measurable_exp.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  have h2 : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioo 1 (Real.exp q.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (Real.measurable_exp.comp measurable_fst))
  simp only [indicator_apply, Pi.one_apply]
  exact (Measurable.ite h1 measurable_const measurable_const).sub
    (Measurable.ite h2 measurable_const measurable_const)

theorem measurable_bmFun : Measurable fun q : ℝ × (ℝ × Rd d) => bmFun q.1 q.2 := by
  unfold bmFun
  exact (measurable_bmSigma.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (measurable_scaleKernel_zero.comp measurable_snd)

/-! ## The vector `k^φ` of (3.1) -/

/-- **The vector `k^φ` of (3.1)**: `gramVec (φ − (∫φ) θ) − (∫ φ) wnsPt 1 0`, whose representative is
`1_{r>0} ∫ φ(x) K_r(x − y) dx − 1_{r ≥ 1} K_r(−y) ∫ φ` (`coeFn_kVec`). -/
def kVec (φ : TestRd d) : WN d :=
  HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ) -
    (∫ x, φ x) • HigherDimLQGMetric.wnsPt 1 (0 : Rd d)

/-- The representative of `k^φ`. -/
def kFun (φ : Rd d → ℝ) (p : ℝ × Rd d) : ℝ :=
  (Ioi 0).indicator (fun r => HigherDimLQGMetric.wnsConv r p.2 φ) p.1 -
    (∫ x, φ x) * (Ici 1).indicator (fun r => scaleKernel (kappa0 d) r (0 - p.2)) p.1

theorem coeFn_kVec [NeZero d] (φ : TestRd d) :
    (kVec φ : ℝ × Rd d → ℝ) =ᵐ[volume] kFun φ := by
  set c : ℝ := ∫ x, φ x with hc
  have hφi : Integrable (φ : Rd d → ℝ) := HigherDimLQGMetric.integrable_testOn φ
  have hθi : Integrable (HigherDimLQGMetric.theta d : Rd d → ℝ) :=
    HigherDimLQGMetric.integrable_testOn _
  filter_upwards [Lp.coeFn_sub (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ))
      (c • HigherDimLQGMetric.wnsPt 1 (0 : Rd d)),
    HigherDimLQGMetric.wns_coeFn_gramVec_subTheta φ,
    Lp.coeFn_smul c (HigherDimLQGMetric.wnsPt 1 (0 : Rd d)),
    HigherDimLQGMetric.coeFn_wnsPt (d := d) one_pos 0] with p h1 h2 h3 h4
  rw [kVec, ← hc, h1, Pi.sub_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul]
  obtain ⟨r, y⟩ := p
  have hsub : HigherDimLQGMetric.wnsConv r y (HigherDimLQGMetric.subTheta φ) =
      HigherDimLQGMetric.wnsConv r y (φ : Rd d → ℝ) -
        c * HigherDimLQGMetric.wnsConv r y (HigherDimLQGMetric.theta d : Rd d → ℝ) := by
    rw [show HigherDimLQGMetric.subTheta φ = fun z => φ z - c * HigherDimLQGMetric.theta d z from rfl,
      HigherDimLQGMetric.wnsConv_sub_mul r y hφi hθi]
  simp only [kFun, HigherDimLQGMetric.wnsPtRep, HigherDimLQGMetric.wnsFn]
  rcases le_or_gt r 0 with hr | hr
  · have h1 : r ∉ Ioi (0 : ℝ) := fun h => absurd (mem_Ioi.1 h) (not_lt.2 hr)
    have h2 : r ∉ Ici (1 : ℝ) := fun h => absurd (mem_Ici.1 h) (by linarith)
    have h3 : r ∉ Ioo (0 : ℝ) 1 := fun h => absurd h.1 (not_lt.2 hr)
    simp only [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem h3]
    ring
  rcases lt_or_ge r 1 with hr1 | hr1
  · have h1 : r ∈ Ioi (0 : ℝ) := hr
    have h2 : r ∉ Ici (1 : ℝ) := fun h => absurd (mem_Ici.1 h) (not_le.2 hr1)
    have h3 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, hr1⟩
    simp only [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_mem h3, hsub]
    ring
  · have h1 : r ∈ Ioi (0 : ℝ) := hr
    have h2 : r ∈ Ici (1 : ℝ) := hr1
    have h3 : r ∉ Ioo (0 : ℝ) 1 := fun h => absurd h.2 (not_lt.2 hr1)
    simp only [indicator_of_mem h1, indicator_of_mem h2, indicator_of_notMem h3, hsub]
    ring

/-! ## The radial coefficient `m_φ` and the radial vector `Π k^φ` -/

/-- `m_φ(r) = ∫ φ(x) k(x/r) dx − 1_{r ≥ 1} ∫ φ` (so `⟨k^φ(r,·), K_r(−·)⟩ = m_φ(r)/r`). -/
def mFun (φ : Rd d → ℝ) (r : ℝ) : ℝ :=
  (∫ x, φ x * kk d (r⁻¹ • x)) - (Ici (1 : ℝ)).indicator (fun _ => ∫ x, φ x) r

theorem measurable_mFun (φ : TestRd d) : Measurable (mFun (d := d) φ) := by
  have h : StronglyMeasurable (Function.uncurry fun (r : ℝ) (x : Rd d) => φ x * kk d (r⁻¹ • x)) :=
    ((φ.continuous.measurable.comp measurable_snd).mul
      (continuous_kk.measurable.comp (measurable_fst.inv.smul measurable_snd))).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume)).measurable.sub
    (measurable_const.indicator measurableSet_Ici)

/-- **Bounds for `m_φ`**: `|m_φ(r)| ≤ C r` for `0 < r < 1` and `|m_φ(r)| ≤ C r^{-2}` for `r ≥ 1` (`d ≥ 1`). -/
theorem exists_abs_mFun_le (hd : 1 ≤ d) (φ : TestRd d) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ r, 0 < r → r < 1 → |mFun φ r| ≤ C * r) ∧ (∀ r, 1 ≤ r → |mFun φ r| ≤ C * (r ^ 2)⁻¹) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_testRd φ
  obtain ⟨L, hL0, hL⟩ := HigherDimLFPP.exists_one_sub_autoCorr_le (isLFPPKernel_kappa0 (d := d))
  have hA₂i : Integrable fun x : Rd d => |φ x| * ‖x‖ ^ 2 :=
    (φ.continuous.abs.mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.abs.mul_right)
  set A₂ : ℝ := ∫ x : Rd d, |φ x| * ‖x‖ ^ 2 with hA₂
  have hA₂0 : 0 ≤ A₂ := integral_nonneg fun x => by positivity
  set V : ℝ := HigherDimLQGMetric.volBall d with hV
  have hV0 : 0 ≤ V := HigherDimLQGMetric.volBall_nonneg
  refine ⟨M * 2 ^ d * V + L * A₂, by positivity, fun r hr hr1 => ?_, fun r hr1 => ?_⟩
  · have hr2 : r ∉ Ici (1 : ℝ) := fun h => absurd (mem_Ici.1 h) (not_le.2 hr1)
    rw [mFun, indicator_of_notMem hr2, sub_zero]
    set Bt : Set (Rd d) := closedBall 0 (2 * r) with hBt
    have h1 : ∫ x, |φ x * kk d (r⁻¹ • x)| ≤ ∫ x, Bt.indicator (fun _ => M) x := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
        ((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const measure_closedBall_lt_top.ne)) (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Bt
      · rw [indicator_of_mem hx, abs_mul, abs_of_nonneg (kk_nonneg _)]
        nlinarith [abs_nonneg (φ x), hM x, kk_le_one (d := d) (r⁻¹ • x), kk_nonneg (d := d) (r⁻¹ • x)]
      · rw [indicator_of_notMem hx]
        have hxn : 2 * r < ‖x‖ := by simpa [hBt] using hx
        have h2 : 2 ≤ ‖r⁻¹ • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), le_inv_mul_iff₀ hr]; linarith
        rw [kk_eq_zero h2, mul_zero, abs_zero]
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def,
      HigherDimLQGMetric.volume_closedBall_real _ (by positivity)] at h1
    have hpow : r ^ d ≤ r := pow_le_of_le_one hr.le hr1.le (by omega)
    calc |∫ x, φ x * kk d (r⁻¹ • x)| ≤ (2 * r) ^ d * V * M := abs_integral_le_integral_abs.trans h1
      _ = M * 2 ^ d * V * r ^ d := by rw [mul_pow]; ring
      _ ≤ M * 2 ^ d * V * r := by gcongr
      _ ≤ (M * 2 ^ d * V + L * A₂) * r := by nlinarith [mul_nonneg hL0 hA₂0]
  · have hr0 : 0 < r := by linarith
    rw [mFun, indicator_of_mem (show r ∈ Ici (1 : ℝ) from hr1),
      ← integral_sub (integrable_mul_kk_left φ (Real.log r) |>.congr ?_)
        (HigherDimLQGMetric.integrable_testOn φ)]
    · have h1 : ∫ x, |φ x * kk d (r⁻¹ • x) - φ x| ≤ ∫ x, L * (r ^ 2)⁻¹ * (|φ x| * ‖x‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (hA₂i.const_mul _) (Eventually.of_forall fun x => ?_)
        dsimp only
        have h2 := hL (r⁻¹ • x)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)] at h2
        have e : φ x * kk d (r⁻¹ • x) - φ x = -(φ x * (1 - kk d (r⁻¹ • x))) := by ring
        rw [e, abs_neg, abs_mul, abs_of_nonneg h2.1]
        calc |φ x| * (1 - kk d (r⁻¹ • x)) ≤ |φ x| * (L * (r⁻¹ * ‖x‖) ^ 2) :=
              mul_le_mul_of_nonneg_left h2.2 (abs_nonneg _)
          _ = L * (r ^ 2)⁻¹ * (|φ x| * ‖x‖ ^ 2) := by rw [mul_pow, inv_pow]; ring
      rw [integral_const_mul] at h1
      calc |∫ x, (φ x * kk d (r⁻¹ • x) - φ x)| ≤ L * (r ^ 2)⁻¹ * A₂ :=
            abs_integral_le_integral_abs.trans h1
        _ ≤ (M * 2 ^ d * V + L * A₂) * (r ^ 2)⁻¹ := by
            have : 0 ≤ (r ^ 2)⁻¹ := by positivity
            nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hM0 (by positivity : (0 : ℝ) ≤ 2 ^ d)) hV0) this]
    · exact Eventually.of_forall fun x => by
        simp only [Real.exp_neg, Real.exp_log hr0]

/-- The representative of `Π k^φ`: `(r, y) ↦ 1_{r>0} m_φ(r) K_r(0 − y)`. -/
def radFun (φ : Rd d → ℝ) (p : ℝ × Rd d) : ℝ :=
  (Ioi 0).indicator (fun r => mFun φ r * scaleKernel (kappa0 d) r (0 - p.2)) p.1

theorem measurable_radFun (φ : TestRd d) : Measurable (radFun (d := d) φ) := by
  unfold radFun
  simp only [indicator_apply]
  exact Measurable.ite (measurableSet_Ioi.preimage measurable_fst)
    (((measurable_mFun φ).comp measurable_fst).mul measurable_scaleKernel_zero) measurable_const

theorem integral_scaleKernel_zero_sq {r : ℝ} (hr : 0 < r) :
    ∫ y : Rd d, scaleKernel (kappa0 d) r (0 - y) ^ 2 = r⁻¹ := by
  have h := HigherDimLFPP.integral_scaleKernel_mul (κ := kappa0 d) hr (0 : Rd d) 0
  simp only [sub_self, smul_zero, HigherDimLFPP.autoCorr_zero isLFPPKernel_kappa0, one_div] at h
  simpa only [sq] using h

theorem integrable_scaleKernel_zero_sq {r : ℝ} (hr : 0 < r) :
    Integrable fun y : Rd d => scaleKernel (kappa0 d) r (0 - y) ^ 2 := by
  simpa only [sq] using HigherDimLFPP.integrable_scaleKernel_mul isLFPPKernel_kappa0 hr (0 : Rd d) 0

theorem memLp_radFun (hd : 1 ≤ d) (φ : TestRd d) : MemLp (radFun (d := d) φ) 2 volume := by
  obtain ⟨C, hC0, hC1, hC2⟩ := exists_abs_mFun_le hd φ
  have hm := measurable_radFun φ
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hm2 : Measurable fun p : ℝ × Rd d => radFun φ p ^ 2 := hm.pow_const 2
  have hfib : ∀ r : ℝ, ∀ y : Rd d, radFun φ (r, y) ^ 2 =
      (Ioi 0).indicator (fun r => mFun φ r ^ 2 * scaleKernel (kappa0 d) r (0 - y) ^ 2) r := by
    intro r y
    simp only [radFun, indicator_apply]
    split_ifs <;> ring
  rw [show (volume : Measure (ℝ × Rd d)) = volume.prod volume from rfl]
  refine (integrable_prod_iff hm2.aestronglyMeasurable).2 ⟨Eventually.of_forall fun r => ?_, ?_⟩
  · simp only [hfib]
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hr]
      exact (integrable_scaleKernel_zero_sq hr).const_mul _
    · simp only [indicator_of_notMem hr]
      exact integrable_zero _ _ _
  · set g : ℝ → ℝ := fun r => (Ioc 0 1).indicator (fun _ => C ^ 2) r +
      (Ioi 1).indicator (fun r => C ^ 2 * r ^ (-5 : ℝ)) r with hg
    have hgi : Integrable g := by
      refine Integrable.add ?_ ?_
      · exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
      · exact (integrable_indicator_iff measurableSet_Ioi).2
          ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _)
    have hmeas : StronglyMeasurable fun r : ℝ => ∫ y : Rd d, ‖radFun φ (r, y) ^ 2‖ :=
      (hm2.norm.stronglyMeasurable).integral_prod_right (ν := volume)
    refine hgi.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
    have hg0 : 0 ≤ g r := by
      simp only [hg]
      exact add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
        (indicator_nonneg (fun r hr => by have : 0 < r := lt_trans one_pos hr; positivity) _)
    have hnn : ∀ y : Rd d, 0 ≤ (Ioi 0).indicator
        (fun r => mFun φ r ^ 2 * scaleKernel (kappa0 d) r (0 - y) ^ 2) r :=
      fun y => indicator_nonneg (fun _ _ => by positivity) _
    have e1 : ∫ y : Rd d, ‖radFun φ (r, y) ^ 2‖ = ∫ y : Rd d, (Ioi 0).indicator
        (fun r => mFun φ r ^ 2 * scaleKernel (kappa0 d) r (0 - y) ^ 2) r := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hfib, Real.norm_eq_abs, abs_of_nonneg (hnn y)]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _), e1]
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · have hr0 : 0 < r := hr
      simp only [indicator_of_mem hr]
      rw [integral_const_mul, integral_scaleKernel_zero_sq hr0]
      rcases lt_or_ge r 1 with hr1 | hr1
      · have h1 := hC1 r hr0 hr1
        have hg' : g r = C ^ 2 := by
          simp only [hg, indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr0, hr1.le⟩),
            indicator_of_notMem (show r ∉ Ioi (1 : ℝ) from fun h => absurd (mem_Ioi.1 h) (not_lt.2 hr1.le)),
            add_zero]
        rw [hg']
        have h2 : mFun φ r ^ 2 ≤ (C * r) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc mFun φ r ^ 2 * r⁻¹ ≤ (C * r) ^ 2 * r⁻¹ := by gcongr
          _ = C ^ 2 * r := by field_simp
          _ ≤ C ^ 2 := by nlinarith [sq_nonneg C]
      · have h1 := hC2 r hr1
        have h2 : mFun φ r ^ 2 ≤ (C * (r ^ 2)⁻¹) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h3 : mFun φ r ^ 2 * r⁻¹ ≤ C ^ 2 * r ^ (-5 : ℝ) := by
          rw [Real.rpow_neg hr0.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc mFun φ r ^ 2 * r⁻¹ ≤ (C * (r ^ 2)⁻¹) ^ 2 * r⁻¹ := by gcongr
            _ = C ^ 2 * (r ^ 5)⁻¹ := by field_simp
        rcases eq_or_lt_of_le hr1 with h | h
        · subst h
          simp only [hg, indicator_of_mem (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩),
            indicator_of_notMem (show (1 : ℝ) ∉ Ioi (1 : ℝ) from fun h => lt_irrefl 1 (mem_Ioi.1 h)),
            add_zero]
          simpa using h3
        · simp only [hg, indicator_of_notMem (show r ∉ Ioc (0 : ℝ) 1 from fun h' => absurd h'.2 (not_le.2 h)),
            indicator_of_mem (show r ∈ Ioi (1 : ℝ) from h), zero_add]
          exact h3
    · simp only [indicator_of_notMem hr, integral_zero]
      exact hg0

/-- **The radial vector `Π k^φ`** (blueprint B4.2(b)). -/
def radVec (hd : 1 ≤ d) (φ : TestRd d) : WN d := (memLp_radFun hd φ).toLp _

theorem coeFn_radVec (hd : 1 ≤ d) (φ : TestRd d) :
    (radVec hd φ : ℝ × Rd d → ℝ) =ᵐ[volume] radFun φ := MemLp.coeFn_toLp _

/-! ## The residual vector `Π^⊥ k^φ` -/

/-- **The residual vector `Π^⊥ k^φ = k^φ − Π k^φ`**. -/
def resVec (hd : 1 ≤ d) (φ : TestRd d) : WN d := kVec φ - radVec hd φ

/-- The representative of `Π^⊥ k^φ`: `1_{r>0} [∫ φ(x) K_r(x − y) dx − K_r(−y) ∫ φ(x) k(x/r) dx]`
(the pinning at scale `1` cancels). -/
def resFun (φ : Rd d → ℝ) (p : ℝ × Rd d) : ℝ :=
  (Ioi 0).indicator (fun r => HigherDimLQGMetric.wnsConv r p.2 φ -
    scaleKernel (kappa0 d) r (0 - p.2) * ∫ x, φ x * kk d (r⁻¹ • x)) p.1

theorem kFun_sub_radFun (φ : Rd d → ℝ) : kFun φ - radFun φ = resFun φ := by
  funext p
  obtain ⟨r, y⟩ := p
  simp only [Pi.sub_apply, kFun, radFun, resFun, mFun]
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem hr]
    by_cases hr1 : r ∈ Ici (1 : ℝ)
    · simp only [indicator_of_mem hr1]; ring
    · simp only [indicator_of_notMem hr1]; ring
  · have hr1 : r ∉ Ici (1 : ℝ) := fun h => hr (mem_Ioi.2 (lt_of_lt_of_le one_pos (mem_Ici.1 h)))
    simp only [indicator_of_notMem hr, indicator_of_notMem hr1]; ring

theorem coeFn_resVec [NeZero d] (hd : 1 ≤ d) (φ : TestRd d) :
    (resVec hd φ : ℝ × Rd d → ℝ) =ᵐ[volume] resFun φ := by
  filter_upwards [Lp.coeFn_sub (kVec φ) (radVec hd φ), coeFn_kVec φ, coeFn_radVec hd φ] with p h1 h2 h3
  rw [resVec, h1, Pi.sub_apply, h2, h3, ← kFun_sub_radFun]
  rfl

/-! ## The fibre identity and orthogonality `Π^⊥ k^φ ⊥ b_{s,t}` -/

theorem continuous_scaleKernel_kappa0 (r : ℝ) : Continuous (scaleKernel (kappa0 d) r) :=
  HigherDimLFPP.continuous_scaleKernel isLFPPKernel_kappa0 r

theorem scaleKernel_eq_zero {r : ℝ} (hr : 0 < r) {z : Rd d} (hz : r ≤ ‖z‖) :
    scaleKernel (kappa0 d) r z = 0 := by
  have h : 1 ≤ ‖r⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), le_inv_mul_iff₀ hr]; linarith
  simp only [scaleKernel, kappa0_eq_zero h, mul_zero]

theorem integrable_scaleKernel {r : ℝ} (hr : 0 < r) : Integrable (scaleKernel (kappa0 d) r) := by
  refine (continuous_scaleKernel_kappa0 r).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Rd d) r) fun z hz => ?_)
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  exact scaleKernel_eq_zero hr hz.le

theorem exists_abs_scaleKernel_le (r : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Rd d, |scaleKernel (kappa0 d) r z| ≤ B := by
  obtain ⟨A, hA⟩ := (isLFPPKernel_kappa0 (d := d)).exists_bound
  exact ⟨|r ^ (-((d : ℝ) + 1) / 2)| * A, (abs_nonneg _).trans (HigherDimLFPP.abs_scaleKernel_le' hA r 0),
    fun z => HigherDimLFPP.abs_scaleKernel_le' hA r z⟩

/-- **Fibre identity**: `∫ (∫ φ(z) K_r(z − y) dz) K_r(w − y) dy = r⁻¹ ∫ φ(z) k((z − w)/r) dz` (`k = K ⋆ K`). -/
theorem integral_wnsConv_mul_scaleKernel {r : ℝ} (hr : 0 < r) {φ : Rd d → ℝ} (hφ : Integrable φ)
    (w : Rd d) :
    ∫ y, HigherDimLQGMetric.wnsConv r y φ * scaleKernel (kappa0 d) r (w - y) =
      r⁻¹ * ∫ z, φ z * kk d (r⁻¹ • (z - w)) := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_scaleKernel_le (d := d) r
  set F : Rd d → Rd d → ℝ := fun z y =>
    scaleKernel (kappa0 d) r (z - y) * φ z * scaleKernel (kappa0 d) r (w - y) with hF
  have hKw : Integrable fun y : Rd d => scaleKernel (kappa0 d) r (w - y) :=
    (integrable_scaleKernel hr).comp_sub_left w
  have hcK : Continuous fun q : Rd d × Rd d => scaleKernel (kappa0 d) r (q.1 - q.2) :=
    (continuous_scaleKernel_kappa0 r).comp (continuous_fst.sub continuous_snd)
  have hcKw : Continuous fun q : Rd d × Rd d => scaleKernel (kappa0 d) r (w - q.2) :=
    (continuous_scaleKernel_kappa0 r).comp (continuous_const.sub continuous_snd)
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ((hφ.norm.mul_prod hKw.norm).const_mul B).mono'
      ((hcK.aestronglyMeasurable.mul (hφ.aestronglyMeasurable.comp_fst (ν := volume))).mul
        hcKw.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, hF, Real.norm_eq_abs, abs_mul]
    have := hB (q.1 - q.2)
    nlinarith [abs_nonneg (φ q.1), abs_nonneg (scaleKernel (kappa0 d) r (w - q.2)),
      mul_nonneg (abs_nonneg (φ q.1)) (abs_nonneg (scaleKernel (kappa0 d) r (w - q.2)))]
  have e1 : ∀ y, HigherDimLQGMetric.wnsConv r y φ * scaleKernel (kappa0 d) r (w - y) = ∫ z, F z y := by
    intro y
    rw [HigherDimLQGMetric.wnsConv, ← integral_mul_const]
  have e2 : ∀ z, ∫ y, F z y = φ z * (kk d (r⁻¹ • (z - w)) / r) := by
    intro z
    have h := HigherDimLFPP.integral_scaleKernel_mul (κ := kappa0 d) hr z w
    rw [← h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hF]; ring
  simp_rw [e1]
  rw [← integral_integral_swap hFi]
  simp_rw [e2]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [div_eq_mul_inv]; ring

theorem memLp_resFun [NeZero d] (hd : 1 ≤ d) (φ : TestRd d) : MemLp (resFun φ) 2 volume :=
  (Lp.memLp (resVec hd φ)).ae_eq (coeFn_resVec hd φ)

theorem memLp_bmFun (t : ℝ) : MemLp (bmFun (d := d) t) 2 volume :=
  (Lp.memLp (bmVec (d := d) t)).ae_eq (coeFn_bmVec t)

/-- **Orthogonality** `Π^⊥ k^φ ⊥ b_{s,t}` (fibrewise: `∫ (Π^⊥ k^φ)(r, y) K_r(−y) dy = 0`). -/
theorem inner_resVec_bmVec [NeZero d] (hd : 1 ≤ d) (φ : TestRd d) (s : ℝ) :
    ⟪resVec hd φ, bmVec (d := d) s⟫ = 0 := by
  have hint : Integrable (fun p => resFun φ p * bmFun s p) (volume.prod volume) :=
    (memLp_resFun hd φ).integrable_mul (memLp_bmFun s)
  rw [HigherDimLQGMetric.wns_inner_eq_integral]
  have e0 : ∫ q, (resVec hd φ : ℝ × Rd d → ℝ) q * (bmVec s : ℝ × Rd d → ℝ) q =
      ∫ q, resFun φ q * bmFun s q :=
    integral_congr_ae (by filter_upwards [coeFn_resVec hd φ, coeFn_bmVec s] with q h1 h2; rw [h1, h2])
  rw [e0, show (volume : Measure (ℝ × Rd d)) = volume.prod volume from rfl, integral_prod _ hint]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun r => ?_)
  simp only [Pi.zero_apply]
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · have hr0 : 0 < r := hr
    have e : ∀ y : Rd d, resFun φ (r, y) * bmFun s (r, y) = bmSigma s r *
        (HigherDimLQGMetric.wnsConv r y φ * scaleKernel (kappa0 d) r (0 - y) -
          (∫ x, φ x * kk d (r⁻¹ • x)) * scaleKernel (kappa0 d) r (0 - y) ^ 2) := by
      intro y
      simp only [resFun, bmFun, indicator_of_mem hr]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub _ ((integrable_scaleKernel_zero_sq hr0).const_mul _),
      integral_const_mul, integral_scaleKernel_zero_sq hr0,
      integral_wnsConv_mul_scaleKernel hr0 (HigherDimLQGMetric.integrable_testOn φ) 0]
    · simp only [sub_zero]; ring
    · have h := (memLp_resFun hd φ)
      have hK : Integrable fun y : Rd d => HigherDimLQGMetric.wnsConv r y φ *
          scaleKernel (kappa0 d) r (0 - y) := by
        obtain ⟨B, hB0, hB⟩ := exists_abs_scaleKernel_le (d := d) r
        have hKi : Integrable fun y : Rd d => scaleKernel (kappa0 d) r (0 - y) :=
          (integrable_scaleKernel hr0).comp_sub_left 0
        have hφB : ∀ y, |HigherDimLQGMetric.wnsConv r y φ| ≤ B * ∫ z, |φ z| := by
          intro y
          rw [HigherDimLQGMetric.wnsConv]
          refine (abs_integral_le_integral_abs).trans ?_
          rw [← integral_const_mul]
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
            ((HigherDimLQGMetric.integrable_testOn φ).norm.const_mul B)
            (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)
        have hcont : Continuous fun y : Rd d => HigherDimLQGMetric.wnsConv r y φ := by
          unfold HigherDimLQGMetric.wnsConv
          exact continuous_of_dominated (bound := fun z => B * |φ z|)
            (fun y => ((continuous_scaleKernel_kappa0 r).comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
              (HigherDimLQGMetric.integrable_testOn φ).aestronglyMeasurable)
            (fun y => Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _))
            ((HigherDimLQGMetric.integrable_testOn φ).norm.const_mul B)
            (Eventually.of_forall fun z => ((continuous_scaleKernel_kappa0 r).comp
              (continuous_const.sub continuous_id)).mul continuous_const)
        refine (hKi.norm.const_mul (B * ∫ z, |φ z|)).mono'
          (hcont.aestronglyMeasurable.mul hKi.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hφB y) (abs_nonneg _)
      exact hK
  · simp only [resFun, indicator_of_notMem hr, zero_mul, integral_zero]

/-! ## The radial vector as a time integral of the Brownian vectors -/

theorem integrable_psiPhi (hd : 1 ≤ d) (φ : TestRd d) : Integrable (psiPhi (d := d) φ) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_psiPhi_le hd φ
  refine ((integrable_exp_neg_mul_abs (c := 1) one_pos).const_mul C).mono'
    (continuous_psiPhi φ).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, one_mul]
  exact hC t

theorem bmSigma_of_lt_one {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (t : ℝ) :
    bmSigma t r = (Iio (Real.log r)).indicator 1 t := by
  have h2 : r ∉ Ioo 1 (Real.exp t) := fun h => absurd h.1 (not_lt.2 hr1.le)
  rw [bmSigma, indicator_of_notMem h2, sub_zero]
  by_cases ht : t < Real.log r
  · rw [indicator_of_mem (show t ∈ Iio (Real.log r) from ht),
      indicator_of_mem (show r ∈ Ioo (Real.exp t) 1 from ⟨(Real.lt_log_iff_exp_lt hr).1 ht, hr1⟩)]
    rfl
  · rw [indicator_of_notMem (show t ∉ Iio (Real.log r) from ht),
      indicator_of_notMem (show r ∉ Ioo (Real.exp t) 1 from fun h =>
        ht ((Real.lt_log_iff_exp_lt hr).2 h.1))]

theorem bmSigma_of_one_lt {r : ℝ} (hr1 : 1 < r) (t : ℝ) :
    bmSigma t r = -(Ioi (Real.log r)).indicator 1 t := by
  have hr : 0 < r := lt_trans one_pos hr1
  have h1 : r ∉ Ioo (Real.exp t) 1 := fun h => absurd h.2 (not_lt.2 hr1.le)
  rw [bmSigma, indicator_of_notMem h1, zero_sub]
  by_cases ht : Real.log r < t
  · rw [indicator_of_mem (show t ∈ Ioi (Real.log r) from ht),
      indicator_of_mem (show r ∈ Ioo 1 (Real.exp t) from ⟨hr1, by
        rw [← Real.exp_log hr]; exact Real.exp_lt_exp.2 ht⟩)]
    rfl
  · rw [indicator_of_notMem (show t ∉ Ioi (Real.log r) from ht),
      indicator_of_notMem (show r ∉ Ioo 1 (Real.exp t) from fun h => ht (by
        rw [← Real.exp_lt_exp, Real.exp_log hr]; exact h.2))]

theorem bmSigma_of_nonpos {r : ℝ} (hr : r ≤ 0) (t : ℝ) : bmSigma t r = 0 := by
  have h1 : r ∉ Ioo (Real.exp t) 1 := fun h => absurd (lt_trans (Real.exp_pos t) h.1) (not_lt.2 hr)
  have h2 : r ∉ Ioo 1 (Real.exp t) := fun h => absurd (lt_trans one_pos h.1) (not_lt.2 hr)
  rw [bmSigma, indicator_of_notMem h1, indicator_of_notMem h2, sub_zero]

/-- `∫ ψ_φ(t) σ_t(r) dt = m_φ(r)` for `r > 0`, `r ≠ 1` (the fundamental theorem of calculus for `M_φ`). -/
theorem integral_psiPhi_mul_bmSigma (hd : 1 ≤ d) (φ : TestRd d) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    ∫ t, psiPhi φ t * bmSigma t r = mFun φ r := by
  have hψ := integrable_psiPhi hd φ
  have hcont : Continuous (mPhi (d := d) φ) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_mPhi φ t).continuousAt
  rcases lt_or_gt_of_ne hr1 with h | h
  · simp_rw [bmSigma_of_lt_one hr h]
    have e : (fun t => psiPhi φ t * (Iio (Real.log r)).indicator 1 t) =
        (Iio (Real.log r)).indicator (psiPhi φ) := by
      funext t; by_cases ht : t ∈ Iio (Real.log r)
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]
    rw [e, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
      integral_Iic_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
        (fun t _ => hasDerivAt_mPhi φ t) hψ.integrableOn (tendsto_mPhi_atBot hd φ),
      sub_zero, mPhi_log _ hr, mFun, indicator_of_notMem (fun h' => absurd (mem_Ici.1 h') (not_le.2 h)),
      sub_zero]
  · simp_rw [bmSigma_of_one_lt h]
    have e : (fun t => psiPhi φ t * -(Ioi (Real.log r)).indicator 1 t) =
        fun t => -(Ioi (Real.log r)).indicator (psiPhi φ) t := by
      funext t; by_cases ht : t ∈ Ioi (Real.log r)
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]
    rw [e, integral_neg, integral_indicator measurableSet_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
        (fun t _ => hasDerivAt_mPhi φ t) hψ.integrableOn (tendsto_mPhi_atTop φ),
      mPhi_log _ hr, mFun, indicator_of_mem (show r ∈ Ici (1 : ℝ) from h.le)]
    ring

theorem integral_bmFun_sq (t : ℝ) : ∫ p, bmFun (d := d) t p ^ 2 = |t| := by
  rw [← norm_bmVec_sq (d := d) t, ← real_inner_self_eq_norm_sq,
    HigherDimLQGMetric.wns_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bmVec (d := d) t] with p hp
  rw [hp, sq]

theorem integral_coeFn_sq (g : WN d) : ∫ p, (g : ℝ × Rd d → ℝ) p ^ 2 = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, HigherDimLQGMetric.wns_inner_eq_integral]
  simp only [sq]

theorem ae_fst_ne_one : ∀ᵐ p : ℝ × Rd d, p.1 ≠ 1 := by
  have h : (volume : Measure (ℝ × Rd d)) ({1} ×ˢ univ) = 0 := by
    rw [show (volume : Measure (ℝ × Rd d)) = volume.prod volume from rfl, Measure.prod_prod,
      measure_singleton, zero_mul]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) h
  exact ⟨by simpa using hp, mem_univ _⟩

/-- **The radial vector is the time integral of the Brownian vectors against `ψ_φ`** (weak form):
`⟪Π k^φ, g⟫ = ∫ ψ_φ(t) ⟪b_t, g⟫ dt` for every `g ∈ L²`. -/
theorem inner_radVec_eq_integral (hd : 1 ≤ d) (φ : TestRd d) (g : WN d) :
    ⟪radVec hd φ, g⟫ = ∫ t, psiPhi φ t * ⟪bmVec (d := d) t, g⟫ := by
  set G : ℝ × Rd d → ℝ := (g : ℝ × Rd d → ℝ) with hG
  obtain ⟨C, hC0, hC⟩ := exists_abs_psiPhi_le hd φ
  have hGm : AEStronglyMeasurable G volume := Lp.aestronglyMeasurable g
  set H : ℝ × (ℝ × Rd d) → ℝ := fun q => psiPhi φ q.1 * (bmFun q.1 q.2 * G q.2) with hH
  have hHm : AEStronglyMeasurable H (volume.prod volume) :=
    ((continuous_psiPhi φ).measurable.comp measurable_fst).aestronglyMeasurable.mul
      ((measurable_bmFun (d := d)).aestronglyMeasurable.mul (hGm.comp_snd (μ := volume)))
  have hHi : Integrable H (volume.prod volume) := by
    refine (integrable_prod_iff hHm).2 ⟨Eventually.of_forall fun t => ?_, ?_⟩
    · exact ((memLp_bmFun t).integrable_mul (Lp.memLp g)).const_mul (psiPhi φ t)
    · have hb : Integrable fun t : ℝ => C * (1 + ‖g‖ ^ 2) * ((1 + |t|) * Real.exp (-|t|)) :=
        integrable_one_add_abs_mul_exp_neg_abs.const_mul _
      refine hb.mono' (hHm.norm.integral_prod_right') (Eventually.of_forall fun t => ?_)
      have hi1 : Integrable fun p => bmFun (d := d) t p ^ 2 := (memLp_bmFun t).integrable_sq
      have hi2 : Integrable fun p => G p ^ 2 := (Lp.memLp g).integrable_sq
      have h1 : ∫ p, ‖H (t, p)‖ ≤ |psiPhi φ t| * ((|t| + ‖g‖ ^ 2) / 2) := by
        have e : ∫ p, ‖H (t, p)‖ = |psiPhi φ t| * ∫ p, |bmFun t p * G p| := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp only [hH, Real.norm_eq_abs, abs_mul]
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← integral_bmFun_sq (d := d) t, ← integral_coeFn_sq g, ← integral_add hi1 hi2,
          ← integral_div]
        refine integral_mono_of_nonneg (Eventually.of_forall fun p => abs_nonneg _)
          ((hi1.add hi2).div_const 2) (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [abs_mul]
        nlinarith [sq_nonneg (|bmFun t p| - |G p|), sq_abs (bmFun t p), sq_abs (G p)]
      rw [Real.norm_of_nonneg (integral_nonneg fun p => norm_nonneg _)]
      refine h1.trans ?_
      have h2 := hC t
      have h3 : (|t| + ‖g‖ ^ 2) / 2 ≤ (1 + ‖g‖ ^ 2) * (1 + |t|) := by
        nlinarith [abs_nonneg t, sq_nonneg ‖g‖, mul_nonneg (abs_nonneg t) (sq_nonneg ‖g‖)]
      calc |psiPhi φ t| * ((|t| + ‖g‖ ^ 2) / 2) ≤ (C * Real.exp (-|t|)) * ((1 + ‖g‖ ^ 2) * (1 + |t|)) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = C * (1 + ‖g‖ ^ 2) * ((1 + |t|) * Real.exp (-|t|)) := by ring
  -- the left side
  have hL : ⟪radVec hd φ, g⟫ = ∫ p, radFun φ p * G p := by
    rw [HigherDimLQGMetric.wns_inner_eq_integral]
    exact integral_congr_ae (by filter_upwards [coeFn_radVec hd φ] with p hp; rw [hp])
  -- the right side
  have hR : ∀ t, psiPhi φ t * ⟪bmVec (d := d) t, g⟫ = ∫ p, H (t, p) := fun t => by
    rw [HigherDimLQGMetric.wns_inner_eq_integral, ← integral_const_mul]
    exact integral_congr_ae (by filter_upwards [coeFn_bmVec (d := d) t] with p hp; rw [hp])
  simp_rw [hR]
  rw [hL, integral_integral_swap (f := fun t p => H (t, p)) hHi]
  refine integral_congr_ae ?_
  filter_upwards [ae_fst_ne_one (d := d)] with p hp
  obtain ⟨r, y⟩ := p
  have e : ∀ t, H (t, (r, y)) = psiPhi φ t * bmSigma t r * (scaleKernel (kappa0 d) r (0 - y) * G (r, y)) :=
    fun t => by simp only [hH, bmFun]; ring
  simp_rw [e]
  rw [integral_mul_const]
  by_cases hr : 0 < r
  · rw [integral_psiPhi_mul_bmSigma hd φ hr hp, radFun, indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
    ring
  · have h0 : ∀ t, psiPhi φ t * bmSigma t r = 0 := fun t => by
      rw [bmSigma_of_nonpos (not_lt.1 hr), mul_zero]
    simp_rw [h0]
    rw [radFun, indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
    simp

/-! ## Dilation covariance of `Π^⊥ k^φ` -/

/-- `φ(e^{-s} ·)` as a test function (HigherDimLQGMetric's `testAffinePull (e^s) 0`). -/
abbrev dilTest (s : ℝ) (φ : TestRd d) : TestRd d :=
  HigherDimLQGMetric.testAffinePull (Real.exp s) 0 φ

theorem dilTest_apply (s : ℝ) (φ : TestRd d) (x : Rd d) :
    dilTest s φ x = φ (Real.exp (-s) • x) := by
  rw [HigherDimLQGMetric.testAffinePull_apply (Real.exp_pos s).ne', sub_zero, Real.exp_neg]

/-- Change of variables `x = e^s u` on `ℝ^d`: `∫ f = e^{ds} ∫ f(e^s ·)`. -/
theorem integral_eq_exp_mul_integral_comp (s : ℝ) (f : Rd d → ℝ) :
    ∫ x, f x = Real.exp (d * s) * ∫ u, f (Real.exp s • u) := by
  rw [Measure.integral_comp_smul, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
    abs_of_pos (by positivity), ← Real.exp_nat_mul, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne',
    one_mul]

/-- `K_r(e^s z) = e^{-s(d+1)/2} K_{e^{-s} r}(z)`. -/
theorem scaleKernel_exp_smul (s : ℝ) {r : ℝ} (hr : 0 < r) (z : Rd d) :
    scaleKernel (kappa0 d) r (Real.exp s • z) =
      Real.exp (-(s * ((d : ℝ) + 1) / 2)) * scaleKernel (kappa0 d) (Real.exp (-s) * r) z := by
  have h1 : r⁻¹ • Real.exp s • z = (Real.exp (-s) * r)⁻¹ • z := by
    rw [smul_smul, mul_inv, Real.exp_neg, inv_inv, mul_comm]
  have h2 : (Real.exp (-s) * r) ^ (-((d : ℝ) + 1) / 2) =
      Real.exp (s * ((d : ℝ) + 1) / 2) * r ^ (-((d : ℝ) + 1) / 2) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hr.le, ← Real.exp_mul]
    congr 2; ring
  simp only [scaleKernel, h1, h2, ← mul_assoc, ← Real.exp_add]
  rw [show -(s * ((d : ℝ) + 1) / 2) + s * ((d : ℝ) + 1) / 2 = 0 by ring, Real.exp_zero, one_mul]

/-- **Scaling of the residual representative**: `resFun(φ(e^{-s}·))(p) = e^{s(d−1)/2} resFun(φ)(e^{-s} p)`. -/
theorem resFun_dilTest (s : ℝ) (φ : TestRd d) (p : ℝ × Rd d) :
    resFun (dilTest s φ) p = Real.exp (s * ((d : ℝ) - 1) / 2) * resFun φ (Real.exp (-s) • p) := by
  obtain ⟨r, y⟩ := p
  simp only [Prod.smul_mk, smul_eq_mul, resFun]
  by_cases hr : 0 < r
  · have hr' : 0 < Real.exp (-s) * r := by positivity
    rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr),
      indicator_of_mem (show Real.exp (-s) * r ∈ Ioi (0 : ℝ) from hr')]
    -- the convolution term
    have hc : HigherDimLQGMetric.wnsConv r y (dilTest s φ) = Real.exp (s * ((d : ℝ) - 1) / 2) *
        HigherDimLQGMetric.wnsConv (Real.exp (-s) * r) (Real.exp (-s) • y) φ := by
      rw [HigherDimLQGMetric.wnsConv, integral_eq_exp_mul_integral_comp s, HigherDimLQGMetric.wnsConv,
        ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have e1 : Real.exp s • u - y = Real.exp s • (u - Real.exp (-s) • y) := by
        rw [smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
      have e2 : dilTest s φ (Real.exp s • u) = φ u := by
        rw [dilTest_apply, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      have e5 : Real.exp (d * s) * Real.exp (-(s * ((d : ℝ) + 1) / 2)) =
          Real.exp (s * ((d : ℝ) - 1) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      show Real.exp (d * s) * (scaleKernel (kappa0 d) r (Real.exp s • u - y) * dilTest s φ (Real.exp s • u)) =
        Real.exp (s * ((d : ℝ) - 1) / 2) *
          (scaleKernel (kappa0 d) (Real.exp (-s) * r) (u - Real.exp (-s) • y) * φ u)
      rw [e1, e2, scaleKernel_exp_smul s hr, ← e5]
      ring
    -- the radial term
    have hk : ∫ x, dilTest s φ x * kk d (r⁻¹ • x) =
        Real.exp (d * s) * ∫ u, φ u * kk d ((Real.exp (-s) * r)⁻¹ • u) := by
      rw [integral_eq_exp_mul_integral_comp s]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have e2 : dilTest s φ (Real.exp s • u) = φ u := by
        rw [dilTest_apply, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      have e3 : r⁻¹ • Real.exp s • u = (Real.exp (-s) * r)⁻¹ • u := by
        rw [smul_smul, mul_inv, Real.exp_neg, inv_inv, mul_comm]
      show dilTest s φ (Real.exp s • u) * kk d (r⁻¹ • Real.exp s • u) =
        φ u * kk d ((Real.exp (-s) * r)⁻¹ • u)
      rw [e2, e3]
    have hK : scaleKernel (kappa0 d) r (0 - y) = Real.exp (-(s * ((d : ℝ) + 1) / 2)) *
        scaleKernel (kappa0 d) (Real.exp (-s) * r) (0 - Real.exp (-s) • y) := by
      have e : (0 : Rd d) - y = Real.exp s • (0 - Real.exp (-s) • y) := by
        rw [zero_sub, zero_sub, smul_neg, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          one_smul]
      rw [e, scaleKernel_exp_smul s hr]
    have e4 : Real.exp (-(s * ((d : ℝ) + 1) / 2)) * Real.exp (d * s) =
        Real.exp (s * ((d : ℝ) - 1) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hc, hk, hK, ← e4]
    ring
  · have hr' : ¬ 0 < Real.exp (-s) * r := fun h => hr (pos_of_mul_pos_right h (Real.exp_pos _).le)
    rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
      indicator_of_notMem (show Real.exp (-s) * r ∉ Ioi (0 : ℝ) from hr'), mul_zero]

/-- **Dilation covariance of the residual Gram matrix**:
`⟪Π^⊥ k^{φ(e^{-s}·)}, Π^⊥ k^{ψ(e^{-s}·)}⟫ = e^{2ds} ⟪Π^⊥ k^φ, Π^⊥ k^ψ⟫`. -/
theorem inner_resVec_dilTest [NeZero d] (hd : 1 ≤ d) (s : ℝ) (φ ψ : TestRd d) :
    ⟪resVec hd (dilTest s φ), resVec hd (dilTest s ψ)⟫ =
      Real.exp (2 * d * s) * ⟪resVec hd φ, resVec hd ψ⟫ := by
  have hrep : ∀ (χ : TestRd d), (resVec hd χ : ℝ × Rd d → ℝ) =ᵐ[volume] resFun χ :=
    fun χ => coeFn_resVec hd χ
  have h1 : ⟪resVec hd (dilTest s φ), resVec hd (dilTest s ψ)⟫ =
      ∫ p, resFun (dilTest s φ) p * resFun (dilTest s ψ) p := by
    rw [HigherDimLQGMetric.wns_inner_eq_integral]
    exact integral_congr_ae (by
      filter_upwards [hrep (dilTest s φ), hrep (dilTest s ψ)] with p h1 h2; rw [h1, h2])
  have h2 : ⟪resVec hd φ, resVec hd ψ⟫ = ∫ p, resFun φ p * resFun ψ p := by
    rw [HigherDimLQGMetric.wns_inner_eq_integral]
    exact integral_congr_ae (by filter_upwards [hrep φ, hrep ψ] with p h1 h2; rw [h1, h2])
  rw [h1, h2]
  simp_rw [resFun_dilTest]
  have e : (fun p : ℝ × Rd d => Real.exp (s * ((d : ℝ) - 1) / 2) * resFun φ (Real.exp (-s) • p) *
      (Real.exp (s * ((d : ℝ) - 1) / 2) * resFun ψ (Real.exp (-s) • p))) =
      fun p => Real.exp (s * ((d : ℝ) - 1) / 2) * Real.exp (s * ((d : ℝ) - 1) / 2) *
        (fun q => resFun φ q * resFun ψ q) (Real.exp (-s) • p) := by
    funext p
    simp only
    ring
  have hcv := Measure.integral_comp_smul ((volume : Measure ℝ).prod (volume : Measure (Rd d)))
    (fun q => resFun φ q * resFun ψ q) (Real.exp (-s))
  rw [show (volume : Measure (ℝ × Rd d)) = (volume : Measure ℝ).prod (volume : Measure (Rd d)) from rfl]
  rw [e, integral_const_mul, hcv, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [abs_of_pos (by positivity), ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add,
    ← Real.exp_add]
  congr 1; push_cast; ring

/-! ## Bands of the residual vanish at `0` (Lemma B4.3(d)) -/

/-- The band-restricted residual point vector `1_{(r₁,r₂)}(r) [K_r(x − y) − k(x/r) K_r(−y)]` (`= 1_{(r₁,r₂)} Π^⊥ k^{δ_x}`). -/
def resBandFun (r₁ r₂ : ℝ) (x : Rd d) (p : ℝ × Rd d) : ℝ :=
  bandKernel (kappa0 d) r₁ r₂ x p - kk d (p.1⁻¹ • x) * bandKernel (kappa0 d) r₁ r₂ 0 p

theorem memLp_resBandFun {r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ : ℝ) (x : Rd d) :
    MemLp (resBandFun r₁ r₂ x) 2 volume := by
  have h0 := HigherDimLFPP.memLp_bandKernel isLFPPKernel_kappa0 hr₁ r₂ (0 : Rd d)
  have hm : AEStronglyMeasurable (fun p : ℝ × Rd d => kk d (p.1⁻¹ • x) * bandKernel (kappa0 d) r₁ r₂ 0 p)
      volume :=
    (continuous_kk.measurable.comp (measurable_fst.inv.smul measurable_const)).aestronglyMeasurable.mul
      h0.aestronglyMeasurable
  refine (HigherDimLFPP.memLp_bandKernel isLFPPKernel_kappa0 hr₁ r₂ x).sub
    (h0.mono hm (Eventually.of_forall fun p => ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (kk_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (kk_le_one _)

/-- The vector `1_{(r₁,r₂)} Π^⊥ k^{δ_x}` (blueprint B4.3(d), B5.1(d)). -/
def resBandVec {r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ : ℝ) (x : Rd d) : WN d :=
  (memLp_resBandFun hr₁ r₂ x).toLp _

theorem coeFn_resBandVec {r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ : ℝ) (x : Rd d) :
    (resBandVec hr₁ r₂ x : ℝ × Rd d → ℝ) =ᵐ[volume] resBandFun r₁ r₂ x := MemLp.coeFn_toLp _

theorem resBandFun_zero (r₁ r₂ : ℝ) : resBandFun (d := d) r₁ r₂ 0 = 0 := by
  funext p
  simp only [resBandFun, smul_zero, kk_zero, one_mul, sub_self, Pi.zero_apply]

/-- **Every scale band of the residual vanishes at `0`** (Lemma B4.3(d)): `1_{(r₁,r₂)} Π^⊥ k^{δ_0} = 0`
(since `k(0) = 1` and `K` is radial). -/
theorem resBandVec_zero {r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ : ℝ) : resBandVec (d := d) hr₁ r₂ 0 = 0 := by
  rw [resBandVec]
  simp only [resBandFun_zero]
  exact MemLp.toLp_zero _

/-- The band field integrates to the band part of the residual: `∫ φ(x) 1_{(r₁,r₂)} Π^⊥ k^{δ_x} dx =
1_{(r₁,r₂)} Π^⊥ k^φ` (pointwise identity of representatives, `r₁ ≥ 0`). -/
theorem integral_mul_resBandFun {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ : ℝ) (φ : TestRd d) (p : ℝ × Rd d) :
    ∫ x, φ x * resBandFun r₁ r₂ x p = (Ioo r₁ r₂).indicator 1 p.1 * resFun φ p := by
  obtain ⟨r, y⟩ := p
  by_cases hr : r ∈ Ioo r₁ r₂
  · have hr0 : 0 < r := lt_of_le_of_lt hr₁ hr.1
    have e : ∀ x : Rd d, φ x * resBandFun r₁ r₂ x (r, y) =
        scaleKernel (kappa0 d) r (x - y) * φ x - scaleKernel (kappa0 d) r (0 - y) * (φ x * kk d (r⁻¹ • x)) := by
      intro x
      simp only [resBandFun, HigherDimLFPP.bandKernel, indicator_of_mem hr]; ring
    simp_rw [e]
    have hφi := HigherDimLQGMetric.integrable_testOn φ
    rw [integral_sub (HigherDimLQGMetric.integrable_scaleKernel_mul_wns r y hφi)
      ((integrable_mul_kk_left φ (Real.log r)).congr (Eventually.of_forall fun x => by
        simp only [Real.exp_neg, Real.exp_log hr0]) |>.const_mul _),
      integral_const_mul, indicator_of_mem hr, Pi.one_apply, one_mul, resFun,
      indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr0)]
    rfl
  · have e : ∀ x : Rd d, φ x * resBandFun r₁ r₂ x (r, y) = 0 := by
      intro x
      simp only [resBandFun, HigherDimLFPP.bandKernel, indicator_of_notMem hr, mul_zero, sub_zero]
    simp_rw [e]
    rw [integral_zero, indicator_of_notMem hr, zero_mul]

end ConformalDimension.Field
