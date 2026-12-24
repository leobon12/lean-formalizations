import StrongConfluence.CmaMollify
import HigherDimLQGMetric.LogEnergy.Affine

/-!
# Mollification inside the Cameron–Martin space

`exists_test_near`: let `ψ_n` be test functions of integral zero whose transforms converge to `u` in `L²(|ζ|^{-d}dζ)`, and let `∫ f ψ_n → 0` for every test function `f` which vanishes near the compact set `K`. Then `u` is a limit of transforms of
test functions of integral zero supported in `U`, for every open `U ⊇ K`.

Proof. For a bump `ρ` of small support, `ρ ⋆ ψ_n` converges uniformly to a continuous `κ` (`exists_uniform_limit`), which vanishes away from `K`; `FT κ = FT ρ · u` (`FT_eq_of_tendsto`). So `∫ κ = 0` (`eq_zero_of_memLp`), and `ρ ⋆ κ` is a test function in `U` with transform `(FT ρ)² u`,
which is close to `u` by dominated convergence.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology FourierTransform Metric
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open scoped ENNReal ContDiff

namespace StrongConfluence.Cma

variable {d : ℕ}

/-- The difference of two test functions of integral zero. -/
def sub0 (φ ψ : TestRd0 d) : TestRd0 d := ⟨φ.1 - ψ.1, by
  change ∫ z, (φ.1 z - ψ.1 z) = 0
  rw [integral_sub (integrable_test _) (integrable_test _), φ.2, ψ.2, sub_zero]⟩

theorem FT_sub0 (φ ψ : TestRd0 d) : FT (sub0 φ ψ).1 = FT φ.1 - FT ψ.1 := funext fun ζ => FT_sub (integrable_test φ.1) (integrable_test ψ.1) ζ

/-- The covariance norm is a constant times the norm of the transform. -/
theorem exists_logNorm_eq (hd : 1 ≤ d) : ∃ a : ℝ, 0 < a ∧ ∀ φ : TestRd0 d, logNorm φ.1 = a * (eLpNorm (FT φ.1) 2 (wt d)).toReal := by
  obtain ⟨κd, h0, h⟩ := logCovRd_eq_fourier hd
  refine ⟨Real.sqrt κd, Real.sqrt_pos.2 h0, fun φ => ?_⟩
  have hm := memLp_test hd φ
  rw [logNorm, h φ, Real.sqrt_mul h0.le, hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _),
    integral_wt, Real.sqrt_eq_rpow (∫ ζ : Rd d, _)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, smul_eq_mul, one_div]; rfl

/-- `|(ρ ⋆ φ)(x)| ≤ C ‖φ‖`, with `C` independent of `x`. -/
theorem exists_cv_bound (hd : 1 ≤ d) {ρ : Rd d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : TestRd0 d) (x : Rd d), |cv ρ φ.1 x| ≤ C * (eLpNorm (FT φ.1) 2 (wt d)).toReal := by
  obtain ⟨a, ha, hn⟩ := exists_logNorm_eq hd
  have hρ' : ContDiff ℝ ∞ fun y => ρ (-y) := hρ.comp contDiff_neg
  have hc' : HasCompactSupport fun y => ρ (-y) := hc.comp_homeomorph (Homeomorph.neg _)
  obtain ⟨C, hC, hb⟩ := exists_isCMBounded hd hρ' hc'
  refine ⟨C * a, mul_nonneg hC ha.le, fun φ x => ?_⟩
  have h := (IsCMBounded.comp_affine hb hρ'.continuous one_pos x) φ
  rw [hn, ← mul_assoc] at h
  refine le_trans (le_of_eq ?_) h
  rw [cv_apply]
  simp only [inv_one, one_smul, neg_sub]

theorem cv_sub0 {ρ : Rd d → ℝ} (hρ : Continuous ρ) (φ ψ : TestRd0 d) (x : Rd d) : cv ρ (sub0 φ ψ).1 x = cv ρ φ.1 x - cv ρ ψ.1 x := by
  have hi : ∀ φ : TestRd0 d, Integrable fun y => ρ (x - y) * φ.1 y := fun φ =>
    ((hρ.comp (continuous_const.sub continuous_id)).mul φ.1.continuous).integrable_of_hasCompactSupport φ.1.hasCompactSupport.mul_left
  simp only [cv_apply]
  rw [← integral_sub (hi φ) (hi ψ)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change ρ (x - y) * (φ.1 y - ψ.1 y) = _
  ring

/-- `ρ ⋆ ψ_n` converges uniformly if the transforms of `ψ_n` converge in `L²(|ζ|^{-d}dζ)`. -/
theorem exists_uniform_limit (hd : 1 ≤ d) {ρ : Rd d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) {ψ : ℕ → TestRd0 d} {u : Rd d → ℂ} (hu : MemLp u 2 (wt d))
    (h : Tendsto (fun n => eLpNorm (FT (ψ n).1 - u) 2 (wt d)) atTop (𝓝 0)) : ∃ κ : Rd d → ℝ, TendstoUniformly (fun n => cv ρ (ψ n).1) κ atTop := by
  obtain ⟨C, hC, hb⟩ := exists_cv_bound hd hρ hc
  have hm : ∀ n, MemLp (FT (ψ n).1 - u) 2 (wt d) := fun n => (memLp_test hd (ψ n)).sub hu
  set e : ℕ → ℝ := fun n => (eLpNorm (FT (ψ n).1 - u) 2 (wt d)).toReal with he
  have he0 : Tendsto e atTop (𝓝 0) := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hd2 : ∀ n m x, dist (cv ρ (ψ n).1 x) (cv ρ (ψ m).1 x) ≤ C * (e n + e m) := fun n m x => by
    rw [Real.dist_eq, ← cv_sub0 hρ.continuous]
    refine (hb _ x).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [FT_sub0, ← sub_sub_sub_cancel_right (FT (ψ n).1) (FT (ψ m).1) u, he, ← ENNReal.toReal_add (hm n).2.ne (hm m).2.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hm n).2.ne, (hm m).2.ne⟩) (eLpNorm_sub_le (hm n).1 (hm m).1 one_le_two)
  have hU : UniformCauchySeqOn (fun n => cv ρ (ψ n).1) atTop univ := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    have h1 : Tendsto (fun n => C * e n) atTop (𝓝 0) := by simpa using he0.const_mul C
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const (half_pos hε))
    refine ⟨N, fun n hn m hm x _ => (hd2 n m x).trans_lt ?_⟩
    have := hN n hn; have := hN m hm
    rw [mul_add]; linarith
  choose κ hκ using fun x => cauchySeq_tendsto_of_complete (hU.cauchySeq (mem_univ x))
  exact ⟨κ, tendstoUniformlyOn_univ.1 (hU.tendstoUniformlyOn_of_tendsto fun x _ => hκ x)⟩

theorem norm_FT_le_one {ρ : Rd d → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∫ x, ρ x = 1) (ζ : Rd d) : ‖FT ρ ζ‖ ≤ 1 := by
  refine (norm_FT_le ρ ζ).trans_eq ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (h0 _), h1]

/-- One mollifier: a limit `κ` which is continuous, vanishes off the `r`-neighbourhood of `K`, and has transform `FT ρ · u`. -/
theorem exists_kappa (hd : 1 ≤ d) {K : Set (Rd d)} (hK : IsCompact K) {ψ : ℕ → TestRd0 d} {u : Rd d → ℂ} (hu : MemLp u 2 (wt d))
    (h : Tendsto (fun n => eLpNorm (FT (ψ n).1 - u) 2 (wt d)) atTop (𝓝 0))
    (h0 : ∀ f : TestRd d, (∀ᶠ x in 𝓝ˢ K, f x = 0) → Tendsto (fun n => ∫ x, f x * (ψ n).1 x) atTop (𝓝 0))
    {ρ : Rd d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1) {r : ℝ} (hr : ∀ x, r ≤ ‖x‖ → ρ x = 0) :
    ∃ κ : Rd d → ℝ, Continuous κ ∧ HasCompactSupport κ ∧ (∀ x, x ∉ cthickening r K → κ x = 0) ∧ (∀ᵐ ζ, FT κ ζ = FT ρ ζ * u ζ) := by
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨κ, hκ⟩ := exists_uniform_limit hd hρ hc hu h
  have hcont : Continuous κ := hκ.continuous (Eventually.of_forall fun n => hc.continuous_convolution_left _ hρ.continuous (integrable_test (ψ n).1).locallyIntegrable).frequently
  have hoff : ∀ x, x ∉ cthickening r K → κ x = 0 := fun x hx => by
    let f : TestRd d := ⟨fun y => ρ (x - y), hρ.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩
    have hf : ∀ᶠ y in 𝓝ˢ K, f y = 0 := by
      have ho : IsOpen {y | r < dist x y} := isOpen_lt continuous_const (continuous_const.dist continuous_id)
      refine eventually_of_mem (ho.mem_nhdsSet.2 fun y hy => ?_) fun y (hy : r < dist x y) => hr _ (by rw [← dist_eq_norm]; exact hy.le)
      by_contra hlt
      exact hx (mem_cthickening_of_dist_le x y r K hy (not_lt.1 hlt))
    refine tendsto_nhds_unique (hκ.tendsto_at x) ((h0 f hf).congr fun n => ?_)
    rw [cv_apply]; rfl
  have hcs : HasCompactSupport κ := HasCompactSupport.intro hK.cthickening hoff
  have hκi : Integrable κ := hcont.integrable_of_hasCompactSupport hcs
  have hmul : ∀ {v : Rd d → ℂ}, MemLp v 2 (wt d) → MemLp (FT ρ * v) 2 (wt d) := fun {v} hv =>
    hv.of_le ((continuous_FT hρi).aestronglyMeasurable.mul hv.1) (ae_of_all _ fun ζ => by
      rw [Pi.mul_apply, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_FT_le_one hρ0 hρ1 ζ))
  have hFT : ∀ n, FT (cv ρ (ψ n).1) = FT ρ * FT (ψ n).1 := fun n => funext fun ζ => FT_cv hρi (integrable_test _) ζ
  refine ⟨κ, hcont, hcs, hoff, FT_eq_of_tendsto hd (fun n => hρi.integrable_convolution _ (integrable_test (ψ n).1)) hκi hκ (fun n => ?_) (hmul hu) ?_⟩
  · change MemLp (FT (cv ρ (ψ n).1)) 2 (wt d)
    rw [hFT]; exact hmul (memLp_test hd _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) fun n => ?_
    change eLpNorm (FT (cv ρ (ψ n).1) - FT ρ * u) 2 (wt d) ≤ _
    rw [hFT, ← mul_sub]
    exact eLpNorm_mono_ae (ae_of_all _ fun ζ => by
      rw [Pi.mul_apply, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_FT_le_one hρ0 hρ1 ζ))

/-- **Mollification inside the Cameron–Martin space.** -/
theorem exists_test_near (hd : 1 ≤ d) {K U : Set (Rd d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {ψ : ℕ → TestRd0 d} {u : Rd d → ℂ} (hu : MemLp u 2 (wt d))
    (h : Tendsto (fun n => eLpNorm (FT (ψ n).1 - u) 2 (wt d)) atTop (𝓝 0))
    (h0 : ∀ f : TestRd d, (∀ᶠ x in 𝓝ˢ K, f x = 0) → Tendsto (fun n => ∫ x, f x * (ψ n).1 x) atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ χ : TestRd0 d, tsupport χ.1 ⊆ U ∧ eLpNorm (FT χ.1 - u) 2 (wt d) < ε := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨ρ, hs, hc, hn, h1, hb, hl⟩ := exists_mollifiers d
  have hρi : ∀ n, Integrable (ρ n) := fun n => (hs n).continuous.integrable_of_hasCompactSupport (hc n)
  have hlim := tendsto_mul_eLpNorm (m := fun n => FT (ρ n) * FT (ρ n)) (fun n => (continuous_FT (hρi n)).mul (continuous_FT (hρi n)))
    (fun n ζ => by
      rw [Pi.mul_apply, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_FT_le_one (hn n) (h1 n) ζ)).trans (norm_FT_le_one (hn n) (h1 n) ζ))
    (fun ζ => by simpa using (hl ζ).mul (hl ζ)) hu
  obtain ⟨n, hnε, hnδ⟩ := ((hlim.eventually_lt_const hε).and ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hδ))).exists
  obtain ⟨κ, hκc, hκs, hκ0, hκF⟩ := exists_kappa hd hK hu h h0 (hs n) (hc n) (hn n) (h1 n) (hb n)
  have hκi : Integrable κ := hκc.integrable_of_hasCompactSupport hκs
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hsupp : Function.support (cv (ρ n) κ) ⊆ cthickening δ K := fun x hx => by
    by_contra hxK
    refine hx ?_
    rw [cv_apply]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    change ρ n (x - y) * κ y = 0
    by_cases hy : 1 / ((n : ℝ) + 1) ≤ ‖x - y‖
    · rw [hb n _ hy, zero_mul]
    · rw [hκ0 y fun hyK => hxK ?_, mul_zero]
      have h2 : x ∈ cthickening (1 / ((n : ℝ) + 1)) (cthickening (1 / ((n : ℝ) + 1)) K) := mem_cthickening_of_dist_le x y _ _ hyK (le_of_eq_of_le (dist_eq_norm x y) (not_le.1 hy).le)
      exact cthickening_mono (by linarith) _ (cthickening_cthickening_subset hr.le hr.le K h2)
  have hts : tsupport (cv (ρ n) κ) ⊆ cthickening δ K := closure_minimal hsupp isClosed_cthickening
  have hmean : ∫ x, κ x = 0 := by
    have h2 : MemLp (FT κ) 2 (wt d) := hu.of_le (continuous_FT hκi).aestronglyMeasurable ((ae_wt_iff hd).2 (hκF.mono fun ζ hζ => by
      rw [hζ, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_FT_le_one (hn n) (h1 n) ζ)))
    have h3 := eq_zero_of_memLp hd (continuous_FT hκi) h2
    rw [FT_zero] at h3; exact_mod_cast h3
  let χ : TestRd d := ⟨cv (ρ n) κ, (hc n).contDiff_convolution_left _ (hs n) hκi.locallyIntegrable, hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hts, subset_univ _⟩
  have hχ : ∫ x, χ x = 0 := by
    change ∫ x, cv (ρ n) κ x = 0
    rw [cv, integral_convolution _ (hρi n) hκi, hmean, map_zero]
  refine ⟨⟨χ, hχ⟩, hts.trans hδU, lt_of_eq_of_lt (eLpNorm_congr_ae ((ae_wt_iff hd).2 (hκF.mono fun ζ hζ => ?_))) hnε⟩
  change FT (cv (ρ n) κ) ζ - u ζ = FT (ρ n) ζ * FT (ρ n) ζ * u ζ - u ζ
  rw [FT_cv (hρi n) hκi, hζ, mul_assoc]

end StrongConfluence.Cma
