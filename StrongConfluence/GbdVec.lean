import StrongConfluence.NoiZoom
import StrongConfluence.NoiLaw
import StrongConfluence.NoiShift
import StrongConfluence.NrmDefs

/-!
# The Gaussian bounds, part 1: the vectors of the averages `h_r(z)` in `L²(ℝ × ℝ^d)`

* `tst r z = r^{-d} ρ₀((· - z)/r)`, `Nrm.avg g r z = (g, tst r z)` (`avg_eq`)
* `norm_fine_le`: `‖fineVector φ‖ ≤ M ‖fineVector ψ‖` if `|φ| ≤ M ψ`; `exists_fine_bound`: `≤ C sup|φ|` for `φ` supported in a fixed ball. Both follow from `K ≥ 0`.
* `norm_fine_sq_le`: `‖fineVector 1 φ‖² ≤ log(1/r) + ‖fineVector r φ‖²` for a probability density `φ`; `norm_fine_tst`: `‖fineVector r (tst r z)‖` does not depend on `r, z`
* `coarseInt φ`: the vector of `∫ φ g`, orthogonal to all `fineVector 1 ψ`
* `field_ae'`: `(h,φ) = W(fineVector 1 φ + coarseInt φ)`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open HigherDimLFPP (scaleKernel bandVec)
open StrongConfluence.Noi
open StrongConfluence.Nrm hiding Test
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Gbd

variable {d : ℕ}

/-- `r^{-d} ρ₀((· - z)/r)` -/
def tst (r : ℝ) (z : Space d) : Test d := (r ^ d)⁻¹ • testAffinePull r z (rho0 d).toFun

theorem avg_eq (g : Distribution d) (r : ℝ) (z : Space d) : avg g r z = g (tst r z) := affineComp_apply_eq_apply_smul r z g _

theorem tst_apply {r : ℝ} (hr : 0 < r) (z x : Space d) : tst r z x = (r ^ d)⁻¹ * (rho0 d).toFun (r⁻¹ • (x - z)) := by
  change (r ^ d)⁻¹ * testAffinePull r z (rho0 d).toFun x = _
  rw [testAffinePull_apply hr.ne']

theorem tst_nonneg {r : ℝ} (hr : 0 < r) (z x : Space d) : 0 ≤ tst r z x := by
  rw [tst_apply hr]; exact mul_nonneg (by positivity) ((rho0 d).nonneg _)

theorem integral_tst {r : ℝ} (hr : 0 < r) (z : Space d) : ∫ x, tst r z x = 1 := by
  change ∫ x, (r ^ d)⁻¹ * testAffinePull r z (rho0 d).toFun x = 1
  rw [integral_const_mul, integral_testAffinePull _ hr, (rho0 d).mass, mul_one, inv_mul_cancel₀ (by positivity)]

/-- a radius of the support of a test function -/
theorem exists_supp (φ : Test d) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, D < ‖x‖ → φ x = 0 := by
  obtain ⟨D, hD⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨max D 0, le_max_right _ _, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  exact ((mem_closedBall_zero_iff.1 (hD h)).trans (le_max_left _ _)).not_gt hx

theorem exists_sup (φ : Test d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  exact ⟨max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩

theorem tst_supp {D : ℝ} (hD : ∀ x, D < ‖x‖ → (rho0 d).toFun x = 0) {r : ℝ} (hr : 0 < r) {z x : Space d} (hx : r * D + ‖z‖ < ‖x‖) : tst r z x = 0 := by
  rw [tst_apply hr, hD, mul_zero]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, lt_div_iff₀ hr]
  linarith [norm_sub_norm_le x z, mul_comm D r]

variable [NeZero d] (K : NoiseKernel d)

/-! ### Fine vectors -/

theorem fineVector_sub_test (b : Scale) (φ ψ : Test d) : fineVector K b (φ - ψ) = fineVector K b φ - fineVector K b ψ := by
  apply Lp.ext
  filter_upwards [coeFn_fineVector K b (φ - ψ), coeFn_fineVector K b φ, coeFn_fineVector K b ψ, Lp.coeFn_sub (fineVector K b φ) (fineVector K b ψ)] with p h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3]
  simp only [KernelBand.wnsFn]
  by_cases hp : p.1 ∈ Ioo 0 b.1
  · rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp, ← KernelBand.wnsConv_sub K _ _ (integrable_testOn φ) (integrable_testOn ψ)]; rfl
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, indicator_of_notMem hp, sub_zero]

theorem fineVector_smul_test (b : Scale) (c : ℝ) (φ : Test d) : fineVector K b (c • φ) = c • fineVector K b φ := by
  apply Lp.ext
  filter_upwards [coeFn_fineVector K b (c • φ), coeFn_fineVector K b φ, Lp.coeFn_smul c (fineVector K b φ)] with p h1 h2 h4
  rw [h1, h4, Pi.smul_apply, h2]
  simp only [KernelBand.wnsFn]
  by_cases hp : p.1 ∈ Ioo 0 b.1
  · rw [indicator_of_mem hp, indicator_of_mem hp, KernelBand.wnsConv, KernelBand.wnsConv, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ c _)
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, smul_zero]

omit [NeZero d] in
theorem scaleKernel_nonneg {t : ℝ} (ht : 0 < t) (v : Space d) : 0 ≤ scaleKernel K.1 t v := mul_nonneg (Real.rpow_nonneg ht.le _) (K.2.nonneg _)

theorem norm_fine_le (b : Scale) {φ ψ : Test d} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, |φ x| ≤ M * ψ x) : ‖fineVector K b φ‖ ≤ M * ‖fineVector K b ψ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_fineVector K b φ, coeFn_fineVector K b ψ] with p h1 h2
  rw [h1, h2, KernelBand.wnsFn, KernelBand.wnsFn]
  by_cases hp : p.1 ∈ Ioo 0 b.1
  · rw [indicator_of_mem hp, indicator_of_mem hp]
    have hi := KernelBand.integrable_scaleKernel_mul_wns K p.1 p.2 (integrable_testOn ψ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hM)
    rw [KernelBand.wnsConv, KernelBand.wnsConv, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.const_mul M) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (scaleKernel_nonneg K hp.1 _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h z) (scaleKernel_nonneg K hp.1 _)
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, norm_zero, mul_zero]

theorem inner_fine_nonneg (b : Scale) {φ ψ : Test d} (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) : 0 ≤ ⟪fineVector K b φ, fineVector K b ψ⟫ := by
  rw [inner_eq_integral]
  refine integral_nonneg_of_ae ?_
  filter_upwards [coeFn_fineVector K b φ, coeFn_fineVector K b ψ] with p h1 h2
  rw [h1, h2, KernelBand.wnsFn, KernelBand.wnsFn]
  by_cases hp : p.1 ∈ Ioo 0 b.1
  · rw [indicator_of_mem hp, indicator_of_mem hp]
    exact mul_nonneg (integral_nonneg fun z => mul_nonneg (scaleKernel_nonneg K hp.1 _) (hφ z)) (integral_nonneg fun z => mul_nonneg (scaleKernel_nonneg K hp.1 _) (hψ z))
  · rw [indicator_of_notMem hp, zero_mul]; exact le_rfl

/-- `‖fineVector φ‖ ≤ C sup |φ|`, for `φ` with support in a fixed ball -/
theorem exists_fine_bound (b : Scale) (D : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : Test d) (M : ℝ), 0 ≤ M → (∀ x, |φ x| ≤ M) → (∀ x, D < ‖x‖ → φ x = 0) → ‖fineVector K b φ‖ ≤ C * M := by
  let f : ContDiffBump (0 : Space d) := ⟨|D| + 1, |D| + 2, by positivity, by linarith⟩
  let ψ : Test d := ⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩
  refine ⟨‖fineVector K b ψ‖, norm_nonneg _, fun φ M hM h1 h2 => ?_⟩
  rw [mul_comm]
  refine norm_fine_le K b hM fun x => ?_
  change |φ x| ≤ M * f x
  rcases le_or_gt ‖x‖ (|D| + 1) with h | h
  · rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h), mul_one]; exact h1 x
  · rw [h2 x (by linarith [le_abs_self D]), abs_zero]; exact mul_nonneg hM f.nonneg

/-- `‖∫ φ(x) k_{a,b,x} dx‖² ≤ log(b/a)` for a probability density `φ` -/
theorem norm_fine_sub_le {a b : Scale} (hab : a.1 ≤ b.1) {φ : Test d} (hφ : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1) : ‖fineVector K b φ - fineVector K a φ‖ ^ 2 ≤ Real.log (b.1 / a.1) := by
  set V := fineVector K b φ - fineVector K a φ with hV
  have hl : 0 ≤ Real.log (b.1 / a.1) := Real.log_nonneg ((one_le_div a.2).2 hab)
  have h2 : ∀ x, ‖bandVec K.1 a.1 b.1 x‖ = √(Real.log (b.1 / a.1)) := fun x => by
    rw [← HigherDimLFPP.norm_bandVec_sq K.2 a.2 hab x, Real.sqrt_sq (norm_nonneg _)]
  have h3 : ‖V‖ ^ 2 ≤ √(Real.log (b.1 / a.1)) * ‖V‖ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [hV]
    rw [← integral_mul_inner_bandVec K hab φ V]
    calc _ ≤ ∫ x, φ x * (√(Real.log (b.1 / a.1)) * ‖V‖) := by
          refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le ((integrable_testOn φ).mul_const _) (ae_of_all _ fun x => ?_))
          rw [norm_mul, Real.norm_of_nonneg (hφ x), ← h2 x]
          exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hφ x)
      _ = _ := by rw [integral_mul_const, h1, one_mul]
  have h4 : ‖V‖ ≤ √(Real.log (b.1 / a.1)) := by
    rcases (norm_nonneg V).eq_or_lt with h | h
    · rw [← h]; exact Real.sqrt_nonneg _
    · rw [pow_two] at h3; exact le_of_mul_le_mul_right h3 h
  exact (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (Real.sq_sqrt hl).le

theorem inner_fine_fine {a b : Scale} (hab : a.1 ≤ b.1) (φ : Test d) : ⟪fineVector K b φ, fineVector K a φ⟫ = ‖fineVector K a φ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fineVector K b φ, coeFn_fineVector K a φ] with p h1 h2
  rw [h1, h2, KernelBand.wnsFn, KernelBand.wnsFn]
  by_cases hp : p.1 ∈ Ioo 0 a.1
  · have hp' : p.1 ∈ Ioo 0 b.1 := ⟨hp.1, hp.2.trans_le hab⟩
    rw [indicator_of_mem hp, indicator_of_mem hp']
  · rw [indicator_of_notMem hp, mul_zero, mul_zero]

theorem norm_fine_sq_le {a b : Scale} (hab : a.1 ≤ b.1) {φ : Test d} (hφ : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1) : ‖fineVector K b φ‖ ^ 2 ≤ Real.log (b.1 / a.1) + ‖fineVector K a φ‖ ^ 2 := by
  have h := norm_fine_sub_le K hab hφ h1
  rw [norm_sub_sq_real, inner_fine_fine K hab] at h
  linarith

theorem norm_fine_tst (r : Scale) (z : Space d) : ‖fineVector K r (tst r.1 z)‖ = ‖fineVector K ⟨1, zero_lt_one⟩ (rho0 d).toFun‖ := by
  rw [tst, fineVector_smul_test, ← simV_fineVector K z r.2, LinearIsometryEquiv.norm_map]

/-! ### Coarse vectors -/

omit [NeZero d] in
theorem exists_coarse_lipschitz : ∃ L : ℝ, 0 < L ∧ ∀ x y : Space d, ‖coarseVector K ⟨1, zero_lt_one⟩ x - coarseVector K ⟨1, zero_lt_one⟩ y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_coarseVector_sub_sq_le K
  refine ⟨√L + 1, by positivity, fun x y => ?_⟩
  have h := hL ⟨1, zero_lt_one⟩ x y
  rw [one_pow, div_one] at h
  have h2 : ‖coarseVector K ⟨1, zero_lt_one⟩ x - coarseVector K ⟨1, zero_lt_one⟩ y‖ ≤ √L * ‖x - y‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rwa [mul_pow, Real.sq_sqrt hL0]
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

omit [NeZero d] in
theorem continuous_coarse : Continuous (coarseVector (d := d) K ⟨1, zero_lt_one⟩) := by
  obtain ⟨L, hL, h⟩ := exists_coarse_lipschitz K
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun x y => by rw [dist_eq_norm, dist_eq_norm]; exact h x y).continuous

/-- the vector of `∫ φ g` -/
def coarseInt (φ : Test d) : WhiteNoiseIndex d := ∫ x, φ x • coarseVector K ⟨1, zero_lt_one⟩ x

omit [NeZero d] in
theorem integrable_coarse (φ : Test d) : Integrable fun x => φ x • coarseVector K ⟨1, zero_lt_one⟩ x :=
  (φ.continuous.smul (continuous_coarse K)).integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right

omit [NeZero d] in
theorem inner_coarseInt (φ : Test d) (G : WhiteNoiseIndex d) : ∫ x, φ x * ⟪coarseVector K ⟨1, zero_lt_one⟩ x, G⟫ = ⟪coarseInt K φ, G⟫ := by
  rw [real_inner_comm, coarseInt, ← integral_inner (integrable_coarse K φ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change _ = ⟪G, φ x • _⟫
  rw [real_inner_smul_right, real_inner_comm]

theorem inner_fine_coarseInt (ψ φ : Test d) : ⟪coarseInt K φ, fineVector K ⟨1, zero_lt_one⟩ ψ⟫ = 0 := by
  rw [← inner_coarseInt]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  have h : ⟪fineVector K ⟨1, zero_lt_one⟩ ψ, coarseVector K ⟨1, zero_lt_one⟩ x⟫ = 0 := by
    rw [fineVector_eq_wnsFine, KernelBand.wnsFine, coarseVector_eq_bandVecM]
    apply HigherDimLFPP.inner_bandVecM_eq_zero_of_disjoint
    exact disjoint_left.mpr fun s hs ht => (not_lt.2 ht) hs.2
  change φ x * _ = 0
  rw [real_inner_comm, h, mul_zero]

omit [NeZero d] in
theorem exists_coarseInt_bound (D : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Test d, (∀ x, 0 ≤ φ x) → ∫ x, φ x = 1 → (∀ x, D < ‖x‖ → φ x = 0) → ‖coarseInt K φ‖ ≤ C := by
  obtain ⟨L, hL, h⟩ := exists_coarse_lipschitz K
  refine ⟨L * |D|, by positivity, fun φ h0 h1 h2 => ?_⟩
  calc ‖coarseInt K φ‖ ≤ ∫ x, φ x * (L * |D|) := by
        refine norm_integral_le_of_norm_le ((integrable_testOn φ).mul_const _) (ae_of_all _ fun x => ?_)
        rw [norm_smul, Real.norm_of_nonneg (h0 x)]
        by_cases hx : D < ‖x‖
        · rw [h2 x hx, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (h0 x)
          have h3 := h x 0
          rw [coarseVector_zero, sub_zero, sub_zero] at h3
          exact h3.trans (mul_le_mul_of_nonneg_left ((not_lt.1 hx).trans (le_abs_self D)) hL.le)
    _ = L * |D| := by rw [integral_mul_const, h1, one_mul]

variable {K} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem coarse_ae (S : Setup K P) (φ : Test d) : (fun ω => ofCont (S.g ω) φ) =ᵐ[P] S.W (coarseInt K φ) := by
  have h := wns_ae_integral_mul_eq S.whiteNoise S.coarse.continuous S.coarse.measurable S.coarse.ae_eq (coarseVector_locally_bounded K ⟨1, zero_lt_one⟩) φ.continuous φ.hasCompactSupport (inner_coarseInt K φ)
  simpa only [ofCont_apply] using h

/-- `(h,φ) = W(fineVector 1 φ + coarseInt φ)` -/
theorem field_ae' (S : Setup K P) (φ : Test d) : (fun ω => field S ω φ) =ᵐ[P] S.W (fineVector K ⟨1, zero_lt_one⟩ φ + coarseInt K φ) := by
  filter_upwards [S.fine.ae_pairing φ, coarse_ae S φ, S.whiteNoise.add_ae (fineVector K ⟨1, zero_lt_one⟩ φ) (coarseInt K φ)] with ω h1 h2 h3
  change S.Hfine ω φ + ofCont (S.g ω) φ = _
  rw [h1, h2, h3]

end StrongConfluence.Gbd
