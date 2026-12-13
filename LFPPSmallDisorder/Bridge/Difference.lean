import LFPPSmallDisorder.Defs.Bridge
import HigherDimLQGMetric.WNSplit.Vectors
import HigherDimLQGMetric.Field.Affine
import HigherDimLFPP.Field.BandVec

/-!
# B3 (part 1) — The remainder vector: variance and increments (packet P-LS-B3)

SD (1.2) l. 39–47; LS-L1 N5–N6 (blueprint `blueprint/LS-L1.md` §5.2, Steps 2–3). Plan
`planning/PACKETS-LS.md` §8 B3.

Throughout `κ₀ = kappa0 d` is the kernel of the host Gram vector (`HigherDimLQGMetric.gramVec`), and
`ϑ = θ dz` is the host normalizing bump measure. For an SD mollifier `φ ≥ 0`, `∫ φ = 1`, put

* `sdMoll φ ε x = (φ(u) du)` pushed by `u ↦ x − ε u` (the probability measure `φ_ε(x − ·) dz`);
* `sdFieldVec φ ε x = ε^{-d} gramVec (subTheta φ((x − ·)/ε))`, the white-noise vector of `h*_ε(x)` for the
  host realization `⟨h, ψ⟩ = W(gramVec (subTheta ψ))`;
* `sdRemVec φ ε x = sdFieldVec φ ε x − k_{ε,1,x}`, the vector of `h*_ε(x) − H_{ε,1}(x)`.

Results (all with explicit `ε ∈ (0, 1)`):

* `sdFieldVec_eq_bandVecM` (`L1:N5#decomposition`, first half): `sdFieldVec φ ε x = v_{(0,∞)}(sdMoll, ϑ)`;
* `sdRemVec_eq_decomp` (`L1:N5#decomposition`): `sdRemVec = v_{(0,ε]}(sdMoll, 0) + v_{(ε,1)}(sdMoll, δ_x)
  + v_{[1,∞)}(sdMoll, ϑ) − v_{(0,1)}(ϑ, 0)`;
* `sdB3_norm_fine_sq` (`L1:N5#fine`): the fine piece has the ε- and x-independent norm of
  `v_{(0,1]}(φ dz, 0)` (exact scale invariance, `HigherDimLFPP.mixInt_map`);
* `sdB3_norm_middle_sq_le` (`L1:N5#middle`): `‖v_{(ε,1)}(sdMoll, δ_x)‖² ≤ L D²` (translation bound
  `1 − C(v) ≤ L |v|²`; no growth bound on `δ_x` is needed);
* `sdB3_norm_coarse_sq_le` (`L1:N5#coarse`): `‖v_{[1,∞)}(sdMoll, ϑ)‖² ≤ L (‖x‖ + D + 1)²`;
* `sdConstVec` (`L1:N5#constant`): the fixed vector `v_{(0,1)}(ϑ, 0)`;
* `exists_sdRemVec_norm_sq_le` (`L1:N5`): `‖sdRemVec φ ε x‖² ≤ V` on the box `[-2, 2]^d`;
* `exists_sdRemVec_sub_sq_le` (`L1:N6`): `‖sdRemVec φ ε z − sdRemVec φ ε w‖² ≤ L ‖z − w‖² / ε²` for
  `‖z − w‖ ≤ ε`, from the exact scale invariance `‖sdFieldVec z − sdFieldVec w‖ = ‖gramVec (φ − φ(· − a))‖`,
  `a = (z − w)/ε`, and the host's quadratic bound of `logCovF`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd WN bandVec bandVecM bandFun IsPairable scaleConv scalePair scaleCov mixInt
  autoCorr scaleKernel IsLFPPKernel)
open HigherDimLQGMetric (TestRd testAffinePull posM gramVec subTheta theta kappa0 wnsConv wnsFn
  IsBddSupp)

variable {d : ℕ}

/-! ## Definitions -/

/-- The law `φ(u) du` pushed by `u ↦ x − ε u`: for `φ ≥ 0`, `∫ φ = 1` this is the probability measure
`φ_ε(x − ·) dz` of SD (1.2). -/
def sdMoll (φ : TestRd d) (ε : ℝ) (x : Rd d) : Measure (Rd d) :=
  (posM (φ : Rd d → ℝ)).map fun u => (-ε) • u + x

/-- The white-noise vector of `h*_ε(x)` for the host realization `⟨h, ψ⟩ = W(gramVec (subTheta ψ))`. -/
def sdFieldVec (φ : TestRd d) (ε : ℝ) (x : Rd d) : WN d :=
  (ε ^ d)⁻¹ • gramVec (subTheta (testAffinePull (-ε) x φ))

/-- The remainder vector of `h*_ε(x) − H_{ε,1}(x)`. -/
def sdRemVec (φ : TestRd d) (ε : ℝ) (x : Rd d) : WN d :=
  sdFieldVec φ ε x - bandVec (kappa0 d) ε 1 x

/-- `L1:N5#constant`: the fixed vector `v_{(0,1)}(θ dz, 0)` of the normalization. -/
def sdConstVec (d : ℕ) : WN d :=
  bandVecM (kappa0 d) (Ioo 0 1) (posM (theta d : Rd d → ℝ)) 0

/-! ## Basic facts on the measures -/

theorem sdB3_measurable_affine (ε : ℝ) (x : Rd d) : Measurable fun u : Rd d => (-ε) • u + x :=
  ((continuous_const_smul (-ε)).add continuous_const).measurable

theorem sdB3_isProbabilityMeasure_posM {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1) :
    IsProbabilityMeasure (posM (φ : Rd d → ℝ)) := by
  constructor
  rw [HigherDimLQGMetric.posM_univ, ← ofReal_integral_eq_lintegral_ofReal
    (HigherDimLQGMetric.integrable_testOn φ) (ae_of_all _ h0), h1, ENNReal.ofReal_one]

theorem sdB3_isProbabilityMeasure_sdMoll {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1)
    (ε : ℝ) (x : Rd d) : IsProbabilityMeasure (sdMoll φ ε x) := by
  have := sdB3_isProbabilityMeasure_posM h0 h1
  exact (Measure.isProbabilityMeasure_map_iff (sdB3_measurable_affine ε x).aemeasurable).2 this

theorem sdB3_isFiniteMeasure_theta : IsFiniteMeasure (posM (theta d : Rd d → ℝ)) := by
  obtain ⟨M, hM⟩ := HigherDimLQGMetric.wns_exists_isBddSupp_theta (d := d)
  exact HigherDimLQGMetric.isFiniteMeasure_posM hM

theorem sdB3_isProbabilityMeasure_theta : IsProbabilityMeasure (posM (theta d : Rd d → ℝ)) :=
  sdB3_isProbabilityMeasure_posM HigherDimLQGMetric.wns_theta_nonneg
    HigherDimLQGMetric.integral_theta

/-- `sdMoll φ ε x` lives on `B̄(x, ε D)` when `φ` vanishes outside `B̄(0, D)`. -/
theorem sdB3_ae_sdMoll_norm_le {φ : TestRd d} {M D : ℝ} (hφ : IsBddSupp (φ : Rd d → ℝ) M D)
    {ε : ℝ} (hε : 0 ≤ ε) (x : Rd d) : ∀ᵐ y ∂(sdMoll φ ε x), ‖y - x‖ ≤ ε * D := by
  have hm : MeasurableSet {y : Rd d | ‖y - x‖ ≤ ε * D} :=
    measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  rw [sdMoll, ae_map_iff (sdB3_measurable_affine ε x).aemeasurable hm]
  filter_upwards [HigherDimLQGMetric.ae_posM_norm_le hφ] with u hu
  simp only [add_sub_cancel_right, norm_smul, norm_neg, Real.norm_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left hu hε

/-! ## Band integrands of the mollifier measures -/

theorem sdB3_integral_posM {f : Rd d → ℝ} (hf : Measurable f) (F : Rd d → ℝ) :
    ∫ u, F u ∂(posM f) = ∫ u, F u * max (f u) 0 := by
  rw [posM, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  ring

theorem sdB3_continuous_scaleKernel (t : ℝ) : Continuous (scaleKernel (kappa0 d) t) :=
  HigherDimLFPP.continuous_scaleKernel HigherDimLQGMetric.wns_isLFPPKernel t

/-- `(sdMoll φ ε x * K_t)(y) = ε^{-d} ∫ K_t(z − y) φ((x − z)/ε) dz`. -/
theorem sdB3_scaleConv_sdMoll {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) {ε : ℝ} (hε : 0 < ε)
    (x : Rd d) (t : ℝ) (y : Rd d) :
    scaleConv (kappa0 d) t (sdMoll φ ε x) y = (ε ^ d)⁻¹ * wnsConv t y (testAffinePull (-ε) x φ) := by
  have hT := sdB3_measurable_affine (d := d) ε x
  have hne : (-ε) ≠ 0 := neg_ne_zero.2 hε.ne'
  have hc : Continuous fun z : Rd d => scaleKernel (kappa0 d) t (z - y) :=
    (sdB3_continuous_scaleKernel t).comp (continuous_id.sub continuous_const)
  rw [HigherDimLFPP.scaleConv, sdMoll, integral_map hT.aemeasurable hc.aestronglyMeasurable,
    sdB3_integral_posM φ.continuous.measurable]
  have h := HigherDimLQGMetric.integral_comp_affinePt_abs
    (fun z => scaleKernel (kappa0 d) t (z - y) * testAffinePull (-ε) x φ z) (-ε) x
  simp only [HigherDimLQGMetric.testAffinePull_apply_affinePt hne, abs_neg, abs_of_pos hε] at h
  unfold wnsConv
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [max_eq_left (h0 u)]

theorem sdB3_scaleConv_theta (t : ℝ) (y : Rd d) :
    scaleConv (kappa0 d) t (posM (theta d : Rd d → ℝ)) y = wnsConv t y (theta d : Rd d → ℝ) := by
  rw [HigherDimLQGMetric.wns_scaleConv_posM (theta d).continuous.measurable, wnsConv]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [max_eq_left (HigherDimLQGMetric.wns_theta_nonneg z)]

theorem sdB3_integral_pull {φ : TestRd d} (h1 : ∫ x, φ x = 1) {ε : ℝ} (hε : 0 < ε) (x : Rd d) :
    ∫ z, testAffinePull (-ε) x φ z = ε ^ d := by
  rw [HigherDimLQGMetric.integral_testAffinePull_of_ne φ (neg_ne_zero.2 hε.ne') x, abs_neg,
    abs_of_pos hε, h1, mul_one]

theorem sdB3_bandFun_sdMoll_sub_theta {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1)
    {ε : ℝ} (hε : 0 < ε) (x : Rd d) :
    bandFun (kappa0 d) (Ioi 0) (sdMoll φ ε x) - bandFun (kappa0 d) (Ioi 0) (posM (theta d : Rd d → ℝ)) =
      (ε ^ d)⁻¹ • wnsFn (Ioi 0) (subTheta (testAffinePull (-ε) x φ)) := by
  have e : subTheta (testAffinePull (-ε) x φ) =
      fun z => testAffinePull (-ε) x φ z - ε ^ d * theta d z := by
    funext z
    unfold subTheta
    rw [sdB3_integral_pull h1 hε x]
  funext p
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, HigherDimLFPP.bandFun_apply, wnsFn]
  by_cases ht : p.1 ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht, sdB3_scaleConv_sdMoll h0 hε,
      sdB3_scaleConv_theta, e, HigherDimLQGMetric.wnsConv_sub_mul _ _
        (HigherDimLQGMetric.integrable_testOn _) (HigherDimLQGMetric.integrable_testOn _),
      mul_sub, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, indicator_of_notMem ht]
    ring

/-- **Identification principle**: if the band integrand of `(μ, ν)` over `(0, ∞)` is `c` times the
integrand of a mean-zero bounded boundedly supported `f`, then `(μ, ν)` is pairable and
`v_{(0,∞)}(μ, ν) = c • gramVec f`. -/
theorem sdB3_bandVecM_eq_smul_gramVec [NeZero d] {μ ν : Measure (Rd d)} {f : Rd d → ℝ} {M D : ℝ}
    (hf : IsBddSupp f M D) (hf0 : ∫ z, f z = 0) (c : ℝ)
    (h : bandFun (kappa0 d) (Ioi 0) μ - bandFun (kappa0 d) (Ioi 0) ν = c • wnsFn (Ioi 0) f) :
    IsPairable (kappa0 d) (Ioi 0) μ ν ∧ bandVecM (kappa0 d) (Ioi 0) μ ν = c • gramVec f := by
  have hm : MemLp (wnsFn (Ioi 0) f) 2 volume := HigherDimLQGMetric.memLp_wnsFn_Ioi hf hf0
  have hp : IsPairable (kappa0 d) (Ioi 0) μ ν := by
    rw [IsPairable, h]
    exact hm.const_smul c
  refine ⟨hp, Lp.ext ?_⟩
  have hg : (gramVec f : ℝ × Rd d → ℝ) =ᵐ[volume] wnsFn (Ioi 0) f := by
    have h2 := HigherDimLFPP.coeFn_bandVecM (HigherDimLQGMetric.wns_isPairable_Ioi_posM hf hf0)
    rw [HigherDimLQGMetric.bandFun_posM_sub_eq_wnsFn hf] at h2
    exact h2
  filter_upwards [HigherDimLFPP.coeFn_bandVecM hp, Lp.coeFn_smul c (gramVec f), hg] with p h1 h2 h3
  rw [h1, h, h2, Pi.smul_apply, Pi.smul_apply, h3]

/-- **`L1:N5#decomposition`, first half**: `sdFieldVec φ ε x = v_{(0,∞)}(sdMoll φ ε x, θ dz)`, and the
pair is pairable. -/
theorem sdFieldVec_eq_bandVecM [NeZero d] {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1)
    {ε : ℝ} (hε : 0 < ε) (x : Rd d) :
    IsPairable (kappa0 d) (Ioi 0) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ)) ∧
      sdFieldVec φ ε x = bandVecM (kappa0 d) (Ioi 0) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ)) := by
  obtain ⟨M, D, hS⟩ := HigherDimLQGMetric.exists_isBddSupp_subTheta (testAffinePull (-ε) x φ)
  obtain ⟨hp, he⟩ := sdB3_bandVecM_eq_smul_gramVec hS (HigherDimLQGMetric.integral_subTheta _)
    (ε ^ d)⁻¹ (sdB3_bandFun_sdMoll_sub_theta h0 h1 hε x)
  exact ⟨hp, he.symm⟩

/-! ## Exact scale invariance of the scale densities -/

/-- Pushing both pairs by `u ↦ x − ε u` rescales the scale density:
`scalePair κ₀ t (T_*α) (T_*β) (T_*α) (T_*β) = ε⁻¹ scalePair κ₀ (t/ε) α β α β`. -/
theorem sdB3_scalePair_map {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : Rd d) (α β : Measure (Rd d))
    [SFinite α] [SFinite β] :
    scalePair (kappa0 d) t (α.map fun u => (-ε) • u + x) (β.map fun u => (-ε) • u + x)
        (α.map fun u => (-ε) • u + x) (β.map fun u => (-ε) • u + x) =
      ε⁻¹ * scalePair (kappa0 d) (t / ε) α β α β := by
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  have hg : Measurable fun p : Rd d × Rd d => autoCorr (kappa0 d) (t⁻¹ • (p.1 - p.2)) / t :=
    (((HigherDimLFPP.continuous_autoCorr hκ).comp
      ((continuous_fst.sub continuous_snd).const_smul t⁻¹)).div_const t).measurable
  rw [HigherDimLFPP.scalePair, HigherDimLFPP.mixInt_map (sdB3_measurable_affine ε x) hg,
    HigherDimLFPP.scalePair, ← HigherDimLFPP.mixInt_const_mul]
  refine congrArg (fun g => mixInt g α β α β) ?_
  funext z w
  have hε' : ε ≠ 0 := hε.ne'
  have ht' : t ≠ 0 := ht.ne'
  have e : t⁻¹ • ((-ε) • z + x - ((-ε) • w + x)) = -((t / ε)⁻¹ • (z - w)) := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, smul_smul, ← neg_smul]
    congr 1
    field_simp
  rw [e, HigherDimLFPP.autoCorr_neg]
  field_simp

/-- Change of variables `t = ε s` on `(0, ε]`. -/
theorem sdB3_setIntegral_Ioc_comp_div (f : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioc 0 ε, ε⁻¹ * f (t / ε) = ∫ s in Ioc 0 1, f s := by
  rw [← intervalIntegral.integral_of_le hε.le, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div f hε.ne', zero_div,
    div_self hε.ne', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

/-- Change of variables `t = ε s` on `(0, ∞)`. -/
theorem sdB3_setIntegral_Ioi_comp_div (f : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioi 0, ε⁻¹ * f (t / ε) = ∫ s in Ioi 0, f s := by
  simp_rw [div_eq_inv_mul _ ε]
  rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 (inv_pos.2 hε), mul_zero, inv_inv,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

/-- **`L1:N5#fine`**: the fine piece `v_{(0,ε]}(sdMoll φ ε x, 0)` has the norm of `v_{(0,1]}(φ dz, 0)`,
independently of `ε` and `x`. -/
theorem sdB3_norm_fine_sq {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1) {ε : ℝ}
    (hε : 0 < ε) (x : Rd d) (hp : IsPairable (kappa0 d) (Ioc 0 ε) (sdMoll φ ε x) 0)
    (hp1 : IsPairable (kappa0 d) (Ioc 0 1) (posM (φ : Rd d → ℝ)) 0) :
    ‖bandVecM (kappa0 d) (Ioc 0 ε) (sdMoll φ ε x) 0‖ ^ 2 =
      ‖bandVecM (kappa0 d) (Ioc 0 1) (posM (φ : Rd d → ℝ)) 0‖ ^ 2 := by
  have := sdB3_isProbabilityMeasure_posM h0 h1
  have := sdB3_isProbabilityMeasure_sdMoll h0 h1 ε x
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  rw [← HigherDimLFPP.scaleCov_self, ← HigherDimLFPP.scaleCov_self,
    HigherDimLFPP.scaleCov_eq_integral hκ measurableSet_Ioc (fun t ht => ht.1) hp hp,
    HigherDimLFPP.scaleCov_eq_integral hκ measurableSet_Ioc (fun t ht => ht.1) hp1 hp1]
  have e : EqOn (fun t => scalePair (kappa0 d) t (sdMoll φ ε x) 0 (sdMoll φ ε x) 0)
      (fun t => ε⁻¹ * scalePair (kappa0 d) (t / ε) (posM (φ : Rd d → ℝ)) 0
        (posM (φ : Rd d → ℝ)) 0) (Ioc 0 ε) := by
    intro t ht
    have h := sdB3_scalePair_map hε ht.1 x (posM (φ : Rd d → ℝ)) 0
    rw [Measure.map_zero] at h
    exact h
  rw [setIntegral_congr_fun measurableSet_Ioc e]
  exact sdB3_setIntegral_Ioc_comp_div
    (fun s => scalePair (kappa0 d) s (posM (φ : Rd d → ℝ)) 0 (posM (φ : Rd d → ℝ)) 0) hε

/-! ## The translation bound for the scale densities -/

/-- A.e. distance bound on a product of two measures living near `a` and `b`. -/
theorem sdB3_ae_prod_dist_le {α β : Measure (Rd d)} [SFinite α] [SFinite β] {a b : Rd d} {r s : ℝ}
    (hα : ∀ᵐ z ∂α, ‖z - a‖ ≤ r) (hβ : ∀ᵐ z ∂β, ‖z - b‖ ≤ s) :
    ∀ᵐ p ∂(α.prod β), ‖p.1 - p.2‖ ≤ r + s + ‖a - b‖ := by
  have h1 : ∀ᵐ p ∂(α.prod β), ‖p.1 - a‖ ≤ r := Measure.quasiMeasurePreserving_fst.ae hα
  have h2 : ∀ᵐ p ∂(α.prod β), ‖p.2 - b‖ ≤ s := Measure.quasiMeasurePreserving_snd.ae hβ
  filter_upwards [h1, h2] with p hp1 hp2
  calc ‖p.1 - p.2‖ = ‖(p.1 - a) - (p.2 - b) + (a - b)‖ := by congr 1; abel
    _ ≤ ‖p.1 - a‖ + ‖p.2 - b‖ + ‖a - b‖ :=
        (norm_add_le _ _).trans (by linarith [norm_sub_le (p.1 - a) (p.2 - b)])
    _ ≤ r + s + ‖a - b‖ := by linarith

/-- **Translation bound**: for probability measures at mutual distance `≤ D` a.e.,
`scalePair κ₀ t μ ν μ ν ≤ 2 L D² / t³` (from `C ≤ 1` and `1 − C(v) ≤ L |v|²`). -/
theorem sdB3_scalePair_le_of_dist {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ v : Rd d, 1 - autoCorr (kappa0 d) v ≤ L * ‖v‖ ^ 2) {t : ℝ} (ht : 0 < t)
    (μ ν : Measure (Rd d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℝ}
    (h1 : ∀ᵐ p ∂(μ.prod ν), ‖p.1 - p.2‖ ≤ D) (h2 : ∀ᵐ p ∂(ν.prod μ), ‖p.1 - p.2‖ ≤ D) :
    scalePair (kappa0 d) t μ ν μ ν ≤ 2 * L * D ^ 2 / t ^ 3 := by
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  have hle : ∀ z w : Rd d, autoCorr (kappa0 d) (t⁻¹ • (z - w)) / t - 1 / t ≤ 0 := fun z w => by
    rw [sub_nonpos]
    exact div_le_div_of_nonneg_right (HigherDimLFPP.autoCorr_le_one hκ _) ht.le
  have hcross : ∀ (α β : Measure (Rd d)) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      (∀ᵐ p ∂(α.prod β), ‖p.1 - p.2‖ ≤ D) →
        -(∫ p, (autoCorr (kappa0 d) (t⁻¹ • (p.1 - p.2)) / t - 1 / t) ∂(α.prod β)) ≤
          L * D ^ 2 / t ^ 3 := by
    intro α β _ _ hD
    have hb : ∀ᵐ p ∂(α.prod β),
        |autoCorr (kappa0 d) (t⁻¹ • (p.1 - p.2)) / t - 1 / t| ≤ L * D ^ 2 / t ^ 3 := by
      filter_upwards [hD] with p hp
      have h1 := hL (t⁻¹ • (p.1 - p.2))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)] at h1
      rw [abs_of_nonpos (hle _ _)]
      have hsq : ‖p.1 - p.2‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
      have ht3 : 0 < t ^ 3 := by positivity
      calc -(autoCorr (kappa0 d) (t⁻¹ • (p.1 - p.2)) / t - 1 / t)
          = (1 - autoCorr (kappa0 d) (t⁻¹ • (p.1 - p.2))) / t := by ring
        _ ≤ L * (t⁻¹ * ‖p.1 - p.2‖) ^ 2 / t := div_le_div_of_nonneg_right h1 ht.le
        _ = L * ‖p.1 - p.2‖ ^ 2 / t ^ 3 := by field_simp
        _ ≤ L * D ^ 2 / t ^ 3 := by gcongr
    have h := HigherDimLFPP.FieldAux.abs_integral_prod_le
      (g := fun z w => autoCorr (kappa0 d) (t⁻¹ • (z - w)) / t - 1 / t) α β hb
    rw [probReal_univ, probReal_univ, mul_one, mul_one] at h
    exact (neg_le_abs _).trans h
  have hself : ∀ (α : Measure (Rd d)),
      ∫ p, (autoCorr (kappa0 d) (t⁻¹ • (p.1 - p.2)) / t - 1 / t) ∂(α.prod α) ≤ 0 :=
    fun α => integral_nonpos fun p => hle _ _
  rw [HigherDimLFPP.scalePair_eq_mixInt_sub_one hκ t μ ν μ ν (by rw [probReal_univ, probReal_univ])]
  simp only [HigherDimLFPP.mixInt]
  have a1 := hself μ
  have a4 := hself ν
  have a2 := hcross μ ν h1
  have a3 := hcross ν μ h2
  have key := add_le_add (add_le_add (add_le_add a2 a3) a1) a4
  calc _ = _ := by ring
    _ ≤ _ := key
    _ = 2 * L * D ^ 2 / t ^ 3 := by ring

/-- `∫_S f ≤ c / (2 a²)` when `f ≤ c t⁻³` on `S ⊆ [a, ∞)`. -/
theorem sdB3_setIntegral_le_of_rpow {f : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) {a c : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hSa : S ⊆ Ici a) (hf : IntegrableOn f S)
    (hb : ∀ t ∈ S, f t ≤ c * t ^ (-3 : ℝ)) : ∫ t in S, f t ≤ c / (2 * a ^ 2) := by
  have hint : IntegrableOn (fun t : ℝ => c * t ^ (-3 : ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul c
  have hint' : IntegrableOn (fun t : ℝ => c * t ^ (-3 : ℝ)) (Ici a) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 hint
  calc ∫ t in S, f t ≤ ∫ t in S, c * t ^ (-3 : ℝ) := setIntegral_mono_on hf (hint'.mono_set hSa) hS hb
    _ ≤ ∫ t in Ici a, c * t ^ (-3 : ℝ) := by
        refine setIntegral_mono_set hint' ?_ (Eventually.of_forall hSa)
        refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
        exact mul_nonneg hc (Real.rpow_nonneg (ha.le.trans ht) _)
    _ = c / (2 * a ^ 2) := by
        rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
          integral_Ioi_rpow_of_lt (by norm_num) ha]
        have h2 : a ^ ((-3 : ℝ) + 1) = (a ^ 2)⁻¹ := by
          rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le,
            Real.rpow_natCast]
        rw [h2]
        field_simp
        ring

theorem sdB3_rpow_neg_three {t : ℝ} (ht : 0 < t) : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]

/-- **`L1:N5#middle`**: `‖v_{(ε,1)}(sdMoll φ ε x, δ_x)‖² ≤ L D²` (`φ = 0` outside `B̄(0, D)`). -/
theorem sdB3_norm_middle_sq_le {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1) {M D : ℝ}
    (hφ : IsBddSupp (φ : Rd d → ℝ) M D) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ v : Rd d, 1 - autoCorr (kappa0 d) v ≤ L * ‖v‖ ^ 2) {ε : ℝ} (hε : 0 < ε) (x : Rd d) :
    ‖bandVecM (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) (Measure.dirac x)‖ ^ 2 ≤ L * D ^ 2 := by
  have := sdB3_isProbabilityMeasure_sdMoll h0 h1 ε x
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  have hp : IsPairable (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) (Measure.dirac x) :=
    HigherDimLFPP.isPairable_of_subset_Icc hκ measurableSet_Ioo hε Ioo_subset_Icc_self _ _
  have hS0 : Ioo ε 1 ⊆ Ioi (0 : ℝ) := fun t ht => hε.trans ht.1
  rw [← HigherDimLFPP.scaleCov_self,
    HigherDimLFPP.scaleCov_eq_integral hκ measurableSet_Ioo hS0 hp hp]
  have hμ := sdB3_ae_sdMoll_norm_le hφ hε.le x
  have hδ : ∀ᵐ z ∂(Measure.dirac x), ‖z - x‖ ≤ 0 :=
    (ae_dirac_iff (measurableSet_le (continuous_norm.comp
      (continuous_id.sub continuous_const)).measurable measurable_const)).2 (by simp)
  have hd1 := sdB3_ae_prod_dist_le hμ hδ
  have hd2 := sdB3_ae_prod_dist_le hδ hμ
  simp only [sub_self, norm_zero, add_zero, zero_add] at hd1 hd2
  calc ∫ t in Ioo ε 1, scalePair (kappa0 d) t (sdMoll φ ε x) (Measure.dirac x) (sdMoll φ ε x)
        (Measure.dirac x)
      ≤ 2 * L * (ε * D) ^ 2 / (2 * ε ^ 2) := by
        refine sdB3_setIntegral_le_of_rpow measurableSet_Ioo hε (by positivity)
          (fun t ht => le_of_lt ht.1)
          (HigherDimLFPP.integrableOn_scalePair hκ measurableSet_Ioo hS0 hp hp) fun t ht => ?_
        have ht0 : 0 < t := hS0 ht
        rw [sdB3_rpow_neg_three ht0, ← div_eq_mul_inv]
        exact sdB3_scalePair_le_of_dist hL0 hL ht0 _ _ hd1 hd2
    _ = L * D ^ 2 := by field_simp

/-- **`L1:N5#coarse`**: `‖v_{[1,∞)}(sdMoll φ ε x, θ dz)‖² ≤ L (D + 1 + ‖x‖)²` for `ε ≤ 1`, `D ≥ 0`. -/
theorem sdB3_norm_coarse_sq_le {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1) {M D : ℝ}
    (hφ : IsBddSupp (φ : Rd d → ℝ) M D) (hD : 0 ≤ D) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ v : Rd d, 1 - autoCorr (kappa0 d) v ≤ L * ‖v‖ ^ 2) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x : Rd d) :
    IsPairable (kappa0 d) (Ici 1) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ)) ∧
      ‖bandVecM (kappa0 d) (Ici 1) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ))‖ ^ 2 ≤
        L * (D + 1 + ‖x‖) ^ 2 := by
  have := sdB3_isProbabilityMeasure_sdMoll h0 h1 ε x
  have := sdB3_isProbabilityMeasure_theta (d := d)
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  obtain ⟨Mθ, hθ⟩ := HigherDimLQGMetric.wns_exists_isBddSupp_theta (d := d)
  have hμ := sdB3_ae_sdMoll_norm_le hφ hε.le x
  have hθ0 : ∀ᵐ z ∂(posM (theta d : Rd d → ℝ)), ‖z - 0‖ ≤ 1 := by
    simpa only [sub_zero] using HigherDimLQGMetric.ae_posM_norm_le hθ
  have hεD : ε * D ≤ D := mul_le_of_le_one_left hD hε1
  have hR : ∀ᵐ z ∂(sdMoll φ ε x), ‖z‖ ≤ D + 1 + ‖x‖ := by
    filter_upwards [hμ] with z hz
    calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ D + 1 + ‖x‖ := by linarith
  have hRθ : ∀ᵐ z ∂(posM (theta d : Rd d → ℝ)), ‖z‖ ≤ D + 1 + ‖x‖ := by
    filter_upwards [hθ0] with z hz
    rw [sub_zero] at hz
    linarith [norm_nonneg x]
  have hp : IsPairable (kappa0 d) (Ici 1) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ)) :=
    HigherDimLFPP.isPairable_of_subset_Ici hκ measurableSet_Ici one_pos subset_rfl _ _
      (by rw [probReal_univ, probReal_univ]) hR hRθ
  refine ⟨hp, ?_⟩
  have hS0 : Ici (1 : ℝ) ⊆ Ioi 0 := fun t (ht : 1 ≤ t) => (show (0 : ℝ) < t from
    lt_of_lt_of_le one_pos ht)
  have hd1 := sdB3_ae_prod_dist_le hμ hθ0
  have hd2 := sdB3_ae_prod_dist_le hθ0 hμ
  rw [sub_zero] at hd1
  rw [zero_sub, norm_neg] at hd2
  have hd1' : ∀ᵐ p ∂((sdMoll φ ε x).prod (posM (theta d : Rd d → ℝ))), ‖p.1 - p.2‖ ≤
      D + 1 + ‖x‖ := hd1.mono fun p hp => by linarith
  have hd2' : ∀ᵐ p ∂((posM (theta d : Rd d → ℝ)).prod (sdMoll φ ε x)), ‖p.1 - p.2‖ ≤
      D + 1 + ‖x‖ := hd2.mono fun p hp => by linarith
  rw [← HigherDimLFPP.scaleCov_self,
    HigherDimLFPP.scaleCov_eq_integral hκ measurableSet_Ici hS0 hp hp]
  calc ∫ t in Ici 1, scalePair (kappa0 d) t (sdMoll φ ε x) (posM (theta d : Rd d → ℝ))
        (sdMoll φ ε x) (posM (theta d : Rd d → ℝ))
      ≤ 2 * L * (D + 1 + ‖x‖) ^ 2 / (2 * 1 ^ 2) := by
        refine sdB3_setIntegral_le_of_rpow measurableSet_Ici one_pos (by positivity) subset_rfl
          (HigherDimLFPP.integrableOn_scalePair hκ measurableSet_Ici hS0 hp hp) fun t ht => ?_
        have ht0 : 0 < t := hS0 ht
        rw [sdB3_rpow_neg_three ht0, ← div_eq_mul_inv]
        exact sdB3_scalePair_le_of_dist hL0 hL ht0 _ _ hd1' hd2'
    _ = L * (D + 1 + ‖x‖) ^ 2 := by ring

/-! ## The decomposition and the variance bound -/

theorem sdB3_isPairable_trans {κ : Rd d → ℝ} {S : Set ℝ} {μ ν ρ : Measure (Rd d)}
    (h1 : IsPairable κ S μ ν) (h2 : IsPairable κ S ν ρ) : IsPairable κ S μ ρ := by
  have e : bandFun κ S μ - bandFun κ S ρ =
      (bandFun κ S μ - bandFun κ S ν) + (bandFun κ S ν - bandFun κ S ρ) := by abel
  rw [IsPairable, e]
  exact MemLp.add h1 h2

/-- The fine piece of `sdMoll φ ε x` is pairable (`ε < 1`). -/
theorem sdB3_isPairable_fine [NeZero d] {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (x : Rd d) :
    IsPairable (kappa0 d) (Ioc 0 ε) (sdMoll φ ε x) 0 := by
  have hp := (sdFieldVec_eq_bandVecM h0 h1 hε x).1
  have hθ : IsPairable (kappa0 d) (Ioo 0 1) (posM (theta d : Rd d → ℝ)) 0 :=
    HigherDimLQGMetric.wns_isPairable_theta_fine one_pos
  exact sdB3_isPairable_trans
    (hp.mono_set measurableSet_Ioc (show Ioc (0 : ℝ) ε ⊆ Ioi 0 from fun t ht => ht.1))
    (hθ.mono_set measurableSet_Ioc
      (show Ioc (0 : ℝ) ε ⊆ Ioo 0 1 from fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hε1⟩))

/-- The fine band `v_{(0,1]}(φ dz, 0)` of the mollifier itself is pairable. -/
theorem sdB3_isPairable_fine_one [NeZero d] {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) :
    IsPairable (kappa0 d) (Ioc 0 1) (posM (φ : Rd d → ℝ)) 0 := by
  have h := HigherDimLQGMetric.wns_isPairable_fine (d := d) two_pos φ
  rw [HigherDimLQGMetric.wns_posM_neg_eq_zero h0] at h
  exact h.mono_set measurableSet_Ioc
    (show Ioc (0 : ℝ) 1 ⊆ Ioo 0 2 from fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 one_lt_two⟩)

/-- **`L1:N5#decomposition`**: for `0 < ε < 1`,
`sdRemVec φ ε x = v_{(0,ε]}(sdMoll, 0) + v_{(ε,1)}(sdMoll, δ_x) + v_{[1,∞)}(sdMoll, ϑ) − v_{(0,1)}(ϑ, 0)`. -/
theorem sdRemVec_eq_decomp [NeZero d] {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (x : Rd d) :
    sdRemVec φ ε x = bandVecM (kappa0 d) (Ioc 0 ε) (sdMoll φ ε x) 0 +
      bandVecM (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) (Measure.dirac x) +
      bandVecM (kappa0 d) (Ici 1) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ)) - sdConstVec d := by
  have := sdB3_isProbabilityMeasure_sdMoll h0 h1 ε x
  have := sdB3_isFiniteMeasure_theta (d := d)
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  obtain ⟨hp, hu⟩ := sdFieldVec_eq_bandVecM h0 h1 hε x
  have hθ : IsPairable (kappa0 d) (Ioo 0 1) (posM (theta d : Rd d → ℝ)) 0 :=
    HigherDimLQGMetric.wns_isPairable_theta_fine one_pos
  have hU1 : Ioi (0 : ℝ) = Ioc 0 ε ∪ (Ioo ε 1 ∪ Ici 1) := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc, mem_Ioo, mem_Ici]
    constructor
    · intro ht
      rcases le_or_gt t ε with h | h
      · exact Or.inl ⟨ht, h⟩
      · rcases lt_or_ge t 1 with h' | h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inr (Or.inr h')
    · rintro (h | h | h)
      · exact h.1
      · exact hε.trans h.1
      · exact lt_of_lt_of_le one_pos h
  have hU2 : Ioo (0 : ℝ) 1 = Ioc 0 ε ∪ Ioo ε 1 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioo]
    constructor
    · intro ht
      rcases le_or_gt t ε with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨h, ht.2⟩
    · rintro (h | h)
      · exact ⟨h.1, lt_of_le_of_lt h.2 hε1⟩
      · exact ⟨hε.trans h.1, h.2⟩
  have hd1 : Disjoint (Ioc 0 ε) (Ioo ε 1 ∪ Ici (1 : ℝ)) := by
    rw [Set.disjoint_left]
    rintro t ht (h | h)
    · exact absurd h.1 (not_lt.2 ht.2)
    · exact absurd (lt_of_le_of_lt ht.2 hε1) (not_lt.2 h)
  have hd2 : Disjoint (Ioo ε 1) (Ici (1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro t ht h
    exact absurd ht.2 (not_lt.2 h)
  have hd3 : Disjoint (Ioc 0 ε) (Ioo ε (1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro t ht h
    exact absurd h.1 (not_lt.2 ht.2)
  have hp' : IsPairable (kappa0 d) (Ioc 0 ε ∪ (Ioo ε 1 ∪ Ici 1)) (sdMoll φ ε x)
      (posM (theta d : Rd d → ℝ)) := hU1 ▸ hp
  have hθ' : IsPairable (kappa0 d) (Ioc 0 ε ∪ Ioo ε 1) (posM (theta d : Rd d → ℝ)) 0 := hU2 ▸ hθ
  have e1 : bandVecM (kappa0 d) (Ioi 0) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ)) =
      bandVecM (kappa0 d) (Ioc 0 ε) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ)) +
        (bandVecM (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ)) +
          bandVecM (kappa0 d) (Ici 1) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ))) := by
    rw [hU1, HigherDimLFPP.bandVecM_union measurableSet_Ioc
        (measurableSet_Ioo.union measurableSet_Ici) hd1 hp',
      HigherDimLFPP.bandVecM_union measurableSet_Ioo measurableSet_Ici hd2
        (hp'.mono_set (measurableSet_Ioo.union measurableSet_Ici) subset_union_right)]
  have hμf := sdB3_isPairable_fine h0 h1 hε hε1 x
  have hθf : IsPairable (kappa0 d) (Ioc 0 ε) (posM (theta d : Rd d → ℝ)) 0 :=
    hθ'.mono_set measurableSet_Ioc subset_union_left
  have e2 : bandVecM (kappa0 d) (Ioc 0 ε) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ)) =
      bandVecM (kappa0 d) (Ioc 0 ε) (sdMoll φ ε x) 0 -
        bandVecM (kappa0 d) (Ioc 0 ε) (posM (theta d : Rd d → ℝ)) 0 :=
    HigherDimLFPP.bandVecM_sub hμf hθf
  have hI : ∀ (μ : Measure (Rd d)) [IsFiniteMeasure μ], IsPairable (kappa0 d) (Ioo ε 1) μ 0 :=
    fun μ _ => HigherDimLFPP.isPairable_of_subset_Icc hκ measurableSet_Ioo hε Ioo_subset_Icc_self _ _
  have e3 : bandVecM (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ)) =
      bandVecM (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) 0 -
        bandVecM (kappa0 d) (Ioo ε 1) (posM (theta d : Rd d → ℝ)) 0 :=
    HigherDimLFPP.bandVecM_sub (hI _) (hI _)
  have e4 : bandVecM (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) (Measure.dirac x) =
      bandVecM (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) 0 -
        bandVecM (kappa0 d) (Ioo ε 1) (Measure.dirac x) 0 :=
    HigherDimLFPP.bandVecM_sub (hI _) (hI _)
  have e5 : sdConstVec d = bandVecM (kappa0 d) (Ioc 0 ε) (posM (theta d : Rd d → ℝ)) 0 +
      bandVecM (kappa0 d) (Ioo ε 1) (posM (theta d : Rd d → ℝ)) 0 := by
    rw [sdConstVec, hU2]
    exact HigherDimLFPP.bandVecM_union measurableSet_Ioc measurableSet_Ioo hd3 hθ'
  rw [sdRemVec, hu, ← HigherDimLFPP.bandVecM_dirac_zero, e1, e2, e3, e4, e5]
  abel

/-- **`L1:N5`** (point variance of the remainder): for every radius `R ≥ 0` there is `V > 0` with
`‖sdRemVec φ ε x‖² ≤ V` for all `ε ∈ (0, 1)` and `‖x‖ ≤ R`. -/
theorem exists_sdRemVec_norm_sq_le [NeZero d] {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x)
    (h1 : ∫ x, φ x = 1) (R : ℝ) :
    ∃ V : ℝ, 0 < V ∧ ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x : Rd d, ‖x‖ ≤ R → ‖sdRemVec φ ε x‖ ^ 2 ≤ V := by
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  obtain ⟨L, hL0, hL⟩ := HigherDimLFPP.exists_one_sub_autoCorr_le hκ
  have hL' : ∀ v : Rd d, 1 - autoCorr (kappa0 d) v ≤ L * ‖v‖ ^ 2 := fun v => (hL v).2
  obtain ⟨M, D₀, hφ₀⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn φ
  set D := max D₀ 0 with hDdef
  have hD : 0 ≤ D := le_max_right _ _
  have hφ : IsBddSupp (φ : Rd d → ℝ) M D := hφ₀.mono le_rfl (le_max_left _ _)
  set A : ℝ := ‖bandVecM (kappa0 d) (Ioc 0 1) (posM (φ : Rd d → ℝ)) 0‖ with hA
  set S : ℝ := A + Real.sqrt (L * D ^ 2) + Real.sqrt (L * (D + 1 + max R 0) ^ 2) + ‖sdConstVec d‖
    with hS
  refine ⟨S ^ 2 + 1, by positivity, fun ε hε x hx => ?_⟩
  have hsq : ∀ (a b : ℝ), 0 ≤ a → a ^ 2 ≤ b → a ≤ Real.sqrt b := fun a b ha hab => by
    rw [← Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt hab
  have hfine : ‖bandVecM (kappa0 d) (Ioc 0 ε) (sdMoll φ ε x) 0‖ = A := by
    have h := sdB3_norm_fine_sq h0 h1 hε.1 x (sdB3_isPairable_fine h0 h1 hε.1 hε.2 x)
      (sdB3_isPairable_fine_one h0)
    rw [hA]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hmid : ‖bandVecM (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) (Measure.dirac x)‖ ≤
      Real.sqrt (L * D ^ 2) :=
    hsq _ _ (norm_nonneg _) (sdB3_norm_middle_sq_le h0 h1 hφ hL0 hL' hε.1 x)
  have hcoarse : ‖bandVecM (kappa0 d) (Ici 1) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ))‖ ≤
      Real.sqrt (L * (D + 1 + max R 0) ^ 2) := by
    refine hsq _ _ (norm_nonneg _) ((sdB3_norm_coarse_sq_le h0 h1 hφ hD hL0 hL' hε.1 hε.2.le x).2.trans ?_)
    have hxR : ‖x‖ ≤ max R 0 := hx.trans (le_max_left _ _)
    gcongr
  have hle : ‖sdRemVec φ ε x‖ ≤ S := by
    rw [sdRemVec_eq_decomp h0 h1 hε.1 hε.2 x]
    calc _ ≤ ‖bandVecM (kappa0 d) (Ioc 0 ε) (sdMoll φ ε x) 0 +
          bandVecM (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) (Measure.dirac x) +
          bandVecM (kappa0 d) (Ici 1) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ))‖ +
          ‖sdConstVec d‖ := norm_sub_le _ _
      _ ≤ ‖bandVecM (kappa0 d) (Ioc 0 ε) (sdMoll φ ε x) 0‖ +
          ‖bandVecM (kappa0 d) (Ioo ε 1) (sdMoll φ ε x) (Measure.dirac x)‖ +
          ‖bandVecM (kappa0 d) (Ici 1) (sdMoll φ ε x) (posM (theta d : Rd d → ℝ))‖ +
          ‖sdConstVec d‖ := by gcongr; exact norm_add₃_le
      _ ≤ S := by rw [hS, hfine]; gcongr
  have hS0 : 0 ≤ S := (norm_nonneg _).trans hle
  calc ‖sdRemVec φ ε x‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ S ^ 2 + 1 := by linarith

/-! ## Increments -/

theorem sdB3_measurable_add (a : Rd d) : Measurable fun u : Rd d => u + a :=
  (continuous_id.add continuous_const).measurable

/-- `((φ dz)(· − a) * K_t)(y) = ∫ K_t(z − y) φ(z − a) dz`. -/
theorem sdB3_scaleConv_translate {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (a : Rd d) (t : ℝ)
    (y : Rd d) :
    scaleConv (kappa0 d) t ((posM (φ : Rd d → ℝ)).map fun u => u + a) y =
      wnsConv t y (fun u => φ (u - a)) := by
  have hc : Continuous fun z : Rd d => scaleKernel (kappa0 d) t (z - y) :=
    (sdB3_continuous_scaleKernel t).comp (continuous_id.sub continuous_const)
  rw [HigherDimLFPP.scaleConv, integral_map (sdB3_measurable_add a).aemeasurable
    hc.aestronglyMeasurable, sdB3_integral_posM φ.continuous.measurable, wnsConv,
    ← integral_add_right_eq_self (fun u => scaleKernel (kappa0 d) t (u - y) * φ (u - a)) a]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [max_eq_left (h0 u), add_sub_cancel_right]

theorem sdB3_scaleConv_posM {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (t : ℝ) (y : Rd d) :
    scaleConv (kappa0 d) t (posM (φ : Rd d → ℝ)) y = wnsConv t y (φ : Rd d → ℝ) := by
  rw [HigherDimLQGMetric.wns_scaleConv_posM φ.continuous.measurable, wnsConv]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [max_eq_left (h0 z)]

/-- The translation difference `ψ_a = φ − φ(· − a)` is bounded by `K ‖a‖`, vanishes outside
`B̄(0, D + ‖a‖)` and has mean zero. -/
theorem sdB3_isBddSupp_translate_sub {φ : TestRd d} {K : NNReal} (hK : LipschitzWith K φ) {M D : ℝ}
    (hφ : IsBddSupp (φ : Rd d → ℝ) M D) (a : Rd d) :
    IsBddSupp (fun u => φ u - φ (u - a)) (K * ‖a‖) (D + ‖a‖) ∧ ∫ u, (φ u - φ (u - a)) = 0 := by
  refine ⟨⟨φ.continuous.measurable.sub (φ.continuous.comp (continuous_id.sub continuous_const)).measurable,
    fun u => ?_, fun u hu => ?_⟩, ?_⟩
  · have := hK.dist_le_mul u (u - a)
    rwa [Real.dist_eq, dist_eq_norm, sub_sub_cancel] at this
  · have h1 : φ u = 0 := hφ.eq_zero u (by linarith [norm_nonneg a])
    have h2 : φ (u - a) = 0 := hφ.eq_zero (u - a) (by
      have := norm_sub_norm_le u a
      linarith)
    rw [h1, h2, sub_zero]
  · rw [integral_sub (HigherDimLQGMetric.integrable_testOn φ)
      ((HigherDimLQGMetric.integrable_testOn φ).comp_sub_right a),
      integral_sub_right_eq_self (fun u => φ u) a, sub_self]

/-- Quadratic bound for the Gram vector of a translation difference: `‖gramVec ψ_a‖² ≤ C ‖a‖²`
for `‖a‖ ≤ 1` (host `abs_logCovF_self_le`). -/
theorem sdB3_exists_norm_gramVec_translate_le [NeZero d] (φ : TestRd d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Rd d, ‖a‖ ≤ 1 →
      ‖gramVec (fun u => φ u - φ (u - a))‖ ^ 2 ≤ C * ‖a‖ ^ 2 := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport φ.contDiff
    (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  obtain ⟨M, D₀, hφ₀⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn φ
  set D := max D₀ 0 with hDdef
  have hD : 0 ≤ D := le_max_right _ _
  have hφ : IsBddSupp (φ : Rd d → ℝ) M D := hφ₀.mono le_rfl (le_max_left _ _)
  set Vc : ℝ := (volume (Metric.closedBall (0 : Rd d) (D + 1))).toReal with hVc
  set c₁ : ℝ := 1 + max 0 (Real.log (2 * (D + 1))) with hc₁
  have hVc0 : 0 ≤ Vc := ENNReal.toReal_nonneg
  have hc₁0 : 0 ≤ c₁ := by have : 0 ≤ max 0 (Real.log (2 * (D + 1))) := le_max_left _ _; linarith
  have hvB := HigherDimLQGMetric.volBall_nonneg (d := d)
  refine ⟨(K : ℝ) ^ 2 * (Vc * (HigherDimLQGMetric.volBall d + Vc * c₁)), by positivity,
    fun a ha => ?_⟩
  obtain ⟨hS, hS0⟩ := sdB3_isBddSupp_translate_sub hK hφ a
  have hS' : IsBddSupp (fun u => φ u - φ (u - a)) (K * ‖a‖) (D + 1) :=
    hS.mono le_rfl (by linarith)
  set m : ℝ := (K : ℝ) * ‖a‖ with hm
  have hm0 : 0 ≤ m := by positivity
  have hN := hS'.integral_abs_le
  have hN0 : 0 ≤ ∫ u, |φ u - φ (u - a)| := integral_nonneg fun u => abs_nonneg _
  rw [← real_inner_self_eq_norm_sq, HigherDimLQGMetric.inner_gramVec hS' hS0 hS' hS0]
  refine (le_abs_self _).trans ((HigherDimLQGMetric.abs_logCovF_self_le hS').trans ?_)
  rw [← hVc] at hN
  rw [← hc₁]
  calc (∫ u, |φ u - φ (u - a)|) * (m * HigherDimLQGMetric.volBall d +
        (∫ u, |φ u - φ (u - a)|) * c₁)
      ≤ (m * Vc) * (m * HigherDimLQGMetric.volBall d + (m * Vc) * c₁) := by gcongr
    _ = (K : ℝ) ^ 2 * (Vc * (HigherDimLQGMetric.volBall d + Vc * c₁)) * ‖a‖ ^ 2 := by
        rw [hm]; ring

/-- `sdFieldVec φ ε z − sdFieldVec φ ε w = v_{(0,∞)}(sdMoll φ ε z, sdMoll φ ε w)`, a pairable pair. -/
theorem sdB3_sdFieldVec_sub [NeZero d] {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1)
    {ε : ℝ} (hε : 0 < ε) (z w : Rd d) :
    IsPairable (kappa0 d) (Ioi 0) (sdMoll φ ε z) (sdMoll φ ε w) ∧
      sdFieldVec φ ε z - sdFieldVec φ ε w =
        bandVecM (kappa0 d) (Ioi 0) (sdMoll φ ε z) (sdMoll φ ε w) := by
  have := sdB3_isProbabilityMeasure_sdMoll h0 h1 ε z
  have := sdB3_isProbabilityMeasure_sdMoll h0 h1 ε w
  have := sdB3_isFiniteMeasure_theta (d := d)
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  obtain ⟨hz, ez⟩ := sdFieldVec_eq_bandVecM h0 h1 hε z
  obtain ⟨hw, ew⟩ := sdFieldVec_eq_bandVecM h0 h1 hε w
  refine ⟨sdB3_isPairable_trans hz (HigherDimLFPP.isPairable_comm.1 hw), ?_⟩
  rw [ez, ew, HigherDimLFPP.bandVecM_sub_bandVecM hκ hz hw, add_comm (posM _) (sdMoll φ ε w),
    HigherDimLFPP.bandVecM_add_right hκ]

/-- `sdMoll φ ε w` is the push of `(φ dz)(· − a)`, `a = ε⁻¹ (z − w)`, by `u ↦ z − ε u`. -/
theorem sdB3_sdMoll_eq_map_translate {φ : TestRd d} {ε : ℝ} (hε : 0 < ε) (z w : Rd d) :
    sdMoll φ ε w = ((posM (φ : Rd d → ℝ)).map fun u => u + ε⁻¹ • (z - w)).map
      fun u => (-ε) • u + z := by
  rw [sdMoll, Measure.map_map (sdB3_measurable_affine ε z) (sdB3_measurable_add _)]
  congr 1
  funext u
  simp only [Function.comp_apply, smul_add, smul_smul, mul_inv_cancel₀ hε.ne', neg_smul,
    one_smul, smul_sub]
  abel

/-- **Exact scale invariance of the increments**: `‖sdFieldVec φ ε z − sdFieldVec φ ε w‖² =
‖gramVec (φ − φ(· − a))‖²` with `a = ε⁻¹ (z − w)`. -/
theorem sdB3_norm_sdFieldVec_sub_sq [NeZero d] {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x)
    (h1 : ∫ x, φ x = 1) {ε : ℝ} (hε : 0 < ε) (z w : Rd d) :
    ‖sdFieldVec φ ε z - sdFieldVec φ ε w‖ ^ 2 =
      ‖gramVec (fun u => φ u - φ (u - ε⁻¹ • (z - w)))‖ ^ 2 := by
  set a : Rd d := ε⁻¹ • (z - w) with ha
  have := sdB3_isProbabilityMeasure_posM h0 h1
  have := sdB3_isProbabilityMeasure_sdMoll h0 h1 ε z
  have := sdB3_isProbabilityMeasure_sdMoll h0 h1 ε w
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  obtain ⟨hp, he⟩ := sdB3_sdFieldVec_sub h0 h1 hε z w
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport φ.contDiff
    (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  obtain ⟨M, D, hφ⟩ := HigherDimLQGMetric.exists_isBddSupp_testOn φ
  obtain ⟨hS, hS0⟩ := sdB3_isBddSupp_translate_sub hK hφ a
  have hfun : bandFun (kappa0 d) (Ioi 0) (posM (φ : Rd d → ℝ)) -
      bandFun (kappa0 d) (Ioi 0) ((posM (φ : Rd d → ℝ)).map fun u => u + a) =
        (1 : ℝ) • wnsFn (Ioi 0) (fun u => φ u - φ (u - a)) := by
    rw [one_smul]
    funext p
    simp only [Pi.sub_apply, HigherDimLFPP.bandFun_apply, wnsFn]
    by_cases ht : p.1 ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht, sdB3_scaleConv_posM h0,
        sdB3_scaleConv_translate h0,
        HigherDimLQGMetric.wnsConv_sub _ _ (HigherDimLQGMetric.integrable_testOn φ)
          ((HigherDimLQGMetric.integrable_testOn φ).comp_sub_right a)]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, indicator_of_notMem ht, sub_zero]
  obtain ⟨hp1, he1⟩ := sdB3_bandVecM_eq_smul_gramVec hS hS0 1 hfun
  rw [one_smul] at he1
  rw [he, ← he1, ← HigherDimLFPP.scaleCov_self, ← HigherDimLFPP.scaleCov_self,
    HigherDimLFPP.scaleCov_eq_integral hκ measurableSet_Ioi (fun t ht => ht) hp hp,
    HigherDimLFPP.scaleCov_eq_integral hκ measurableSet_Ioi (fun t ht => ht) hp1 hp1]
  have e : EqOn (fun t => scalePair (kappa0 d) t (sdMoll φ ε z) (sdMoll φ ε w) (sdMoll φ ε z)
        (sdMoll φ ε w))
      (fun t => ε⁻¹ * scalePair (kappa0 d) (t / ε) (posM (φ : Rd d → ℝ))
        ((posM (φ : Rd d → ℝ)).map fun u => u + a) (posM (φ : Rd d → ℝ))
        ((posM (φ : Rd d → ℝ)).map fun u => u + a)) (Ioi 0) := by
    intro t ht
    have h := sdB3_scalePair_map hε ht z (posM (φ : Rd d → ℝ))
      ((posM (φ : Rd d → ℝ)).map fun u => u + a)
    rw [← sdB3_sdMoll_eq_map_translate hε z w] at h
    exact h
  rw [setIntegral_congr_fun measurableSet_Ioi e]
  exact sdB3_setIntegral_Ioi_comp_div (fun s => scalePair (kappa0 d) s (posM (φ : Rd d → ℝ))
    ((posM (φ : Rd d → ℝ)).map fun u => u + a) (posM (φ : Rd d → ℝ))
    ((posM (φ : Rd d → ℝ)).map fun u => u + a)) hε

/-- **`L1:N6`** (increments of the remainder): there is `L₁ > 0` with
`‖sdRemVec φ ε z − sdRemVec φ ε w‖² ≤ L₁ ‖z − w‖² / ε²` for `ε ∈ (0, 1)` and `‖z − w‖ ≤ ε`. -/
theorem exists_sdRemVec_sub_sq_le [NeZero d] {φ : TestRd d} (h0 : ∀ x, 0 ≤ φ x)
    (h1 : ∫ x, φ x = 1) :
    ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ z w : Rd d, ‖z - w‖ ≤ ε →
      ‖sdRemVec φ ε z - sdRemVec φ ε w‖ ^ 2 ≤ L₁ * ‖z - w‖ ^ 2 / ε ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := sdB3_exists_norm_gramVec_translate_le φ
  obtain ⟨Lb, hLb0, hLb⟩ :=
    HigherDimLFPP.exists_norm_bandVec_sub_sq_le (HigherDimLQGMetric.wns_isLFPPKernel (d := d))
  refine ⟨2 * C + 2 * Lb + 1, by positivity, fun ε hε z w hzw => ?_⟩
  have hε0 := hε.1
  have ha : ‖ε⁻¹ • (z - w)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε0.le), inv_mul_le_iff₀ hε0, mul_one]
    exact hzw
  have hu : ‖sdFieldVec φ ε z - sdFieldVec φ ε w‖ ^ 2 ≤ C * ‖z - w‖ ^ 2 / ε ^ 2 := by
    rw [sdB3_norm_sdFieldVec_sub_sq h0 h1 hε0 z w]
    refine (hC _ ha).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε0.le)]
    field_simp
  have hb := hLb ε hε0 1 z w
  have e : sdRemVec φ ε z - sdRemVec φ ε w =
      (sdFieldVec φ ε z - sdFieldVec φ ε w) -
        (bandVec (kappa0 d) ε 1 z - bandVec (kappa0 d) ε 1 w) := by
    rw [sdRemVec, sdRemVec]; abel
  rw [e]
  have h2 : ∀ x y : WN d, ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y => by
    have := norm_sub_le x y
    nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]
  have hq : 0 ≤ ‖z - w‖ ^ 2 / ε ^ 2 := by positivity
  calc _ ≤ 2 * ‖sdFieldVec φ ε z - sdFieldVec φ ε w‖ ^ 2 +
        2 * ‖bandVec (kappa0 d) ε 1 z - bandVec (kappa0 d) ε 1 w‖ ^ 2 := h2 _ _
    _ ≤ 2 * (C * ‖z - w‖ ^ 2 / ε ^ 2) + 2 * (Lb * ‖z - w‖ ^ 2 / ε ^ 2) := by gcongr
    _ ≤ (2 * C + 2 * Lb + 1) * ‖z - w‖ ^ 2 / ε ^ 2 := by
        have : (2 * C + 2 * Lb + 1) * ‖z - w‖ ^ 2 / ε ^ 2 =
            2 * (C * ‖z - w‖ ^ 2 / ε ^ 2) + 2 * (Lb * ‖z - w‖ ^ 2 / ε ^ 2) +
              ‖z - w‖ ^ 2 / ε ^ 2 := by ring
        linarith

end LFPPSmallDisorder
