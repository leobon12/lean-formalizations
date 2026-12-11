import GMCTilings.Normalizer.Kahane
import GMCTilings.Normalizer.Resolvent

/-!
# Lemma 4.1: the Laplace transform of the mass of a small ball

`laplace_ball_le`: for `‖x‖ ≤ 1`, `r ≤ 1/2`, `K > 0`,
`E exp{-K r^{-2γ²} μ_{H,γ}(B(x,θr))} ≤ C E[1 ∧ (c₂ K e^{X_v})^{-q}]`, for `v = log(1/r) + K₀` and `X_v ∼ N(-D_γ v, γ² v)`, with constants not depending on `x`, `r`, `K`.
(4.d) is the comparison with a Gaussian scalar, Step 2 is W4's uniform negative moment.

`lintegral_lapPsi_le`: the integral (4.2).

T3 compares with a fixed variable `𝒲`, the limit chaos. The negative moment of W4 is uniform in the mollification scale, so here the limit `δ ↓ 0` is taken only on the left side.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-! ### A bump -/

/-- A continuous bump, with values in `[0,1]`, supported in `B̄(0,1/2)`. -/
noncomputable def bump0 (ξ : Rd d) : ℝ := max 0 (1 - 2 * ‖ξ‖)

lemma continuous_bump0 : Continuous (bump0 (d := d)) := by
  unfold bump0
  fun_prop

lemma bump0_nonneg (ξ : Rd d) : 0 ≤ bump0 ξ := le_max_left _ _

lemma bump0_le_one (ξ : Rd d) : bump0 ξ ≤ 1 := max_le zero_le_one (by linarith [norm_nonneg ξ])

lemma bump0_eq_zero {ξ : Rd d} (hξ : 1 / 2 ≤ ‖ξ‖) : bump0 ξ = 0 := max_eq_left (by linarith)

lemma norm_le_of_bump0_ne_zero {ξ : Rd d} (hξ : bump0 ξ ≠ 0) : ‖ξ‖ < 1 / 2 := by
  by_contra hcon
  exact hξ (bump0_eq_zero (not_lt.1 hcon))

lemma tsupport_bump0 : tsupport (bump0 (d := d)) ⊆ closedBall 0 (1 / 2) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro ξ hξ
  rw [mem_closedBall_zero_iff]
  exact (norm_le_of_bump0_ne_zero hξ).le

lemma hasCompactSupport_bump0 : HasCompactSupport (bump0 (d := d)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (subset_tsupport _ |>.trans tsupport_bump0)

lemma integral_bump0_pos : 0 < ∫ ξ : Rd d, bump0 ξ := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) continuous_bump0 hasCompactSupport_bump0 bump0_nonneg ?_
  simp [bump0]

/-- The bump at `x`, at scale `a`. -/
noncomputable def bumpAt (a : ℝ) (x y : Rd d) : ℝ := bump0 (a⁻¹ • (y - x))

lemma continuous_bumpAt (a : ℝ) (x : Rd d) : Continuous (bumpAt a x) := by
  have : Continuous fun y : Rd d => a⁻¹ • (y - x) := by fun_prop
  exact continuous_bump0.comp this

lemma bumpAt_nonneg (a : ℝ) (x y : Rd d) : 0 ≤ bumpAt a x y := bump0_nonneg _

lemma bumpAt_smul_add {a : ℝ} (ha : 0 < a) (x ξ : Rd d) : bumpAt a x (a • ξ + x) = bump0 ξ := by
  unfold bumpAt
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

lemma norm_sub_lt_of_bumpAt_ne_zero {a : ℝ} (ha : 0 < a) {x y : Rd d} (hy : bumpAt a x y ≠ 0) : ‖y - x‖ < a / 2 := by
  have h1 := norm_le_of_bump0_ne_zero hy
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_lt_iff₀ ha] at h1
  linarith

lemma hasCompactSupport_bumpAt {a : ℝ} (ha : 0 < a) (x : Rd d) : HasCompactSupport (bumpAt a x) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (a / 2)) fun y hy => ?_
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_lt_of_bumpAt_ne_zero ha hy).le

/-- The integral of the bump is at most the mass of the ball. -/
lemma integral_bumpAt_le {a : ℝ} (ha : 0 < a) (x : Rd d) (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] :
    ∫ y, bumpAt a x y ∂μ ≤ (μ (ball x a)).toReal := by
  have hb : μ (ball x a) ≠ ⊤ := (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall x a).measure_lt_top |>.ne
  have hi : Integrable ((ball x a).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const hb)
  have hi' : ∫ y, (ball x a).indicator (fun _ => (1 : ℝ)) y ∂μ = (μ (ball x a)).toReal := by
    rw [integral_indicator measurableSet_ball]
    simp [Measure.real]
  rw [← hi']
  refine integral_mono_of_nonneg (ae_of_all _ fun y => bumpAt_nonneg a x y) hi (ae_of_all _ fun y => ?_)
  by_cases hy : bumpAt a x y = 0
  · simp only [hy]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  · have hmem : y ∈ ball x a := by
      rw [mem_ball, dist_eq_norm]
      linarith [norm_sub_lt_of_bumpAt_ne_zero ha hy]
    rw [indicator_of_mem hmem]
    exact bump0_le_one _

/-! ### The field at the mollified scale -/

/-- `n̲`: the lower bound of `n_δ` on `B̄(0,2)`. -/
noncomputable def nLow (d : ℕ) (β : ℝ) : ℝ := Real.exp (β ^ 2 * kappaSphere d - β ^ 2 * (2 ^ d + Real.log (2 + 2)))

lemma nLow_pos (d : ℕ) (β : ℝ) : 0 < nLow d β := Real.exp_pos _

/-- The mollified integral of the bump dominates the exact-variance integral. -/
theorem le_gmcInt_bumpAt (hd : 2 ≤ d) (β : ℝ) (g : DistRd d) {a s : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) (hs : 0 < s) (hs1 : s ≤ 1) {x : Rd d} (hx : ‖x‖ ≤ 1) :
    nLow d β * (a ^ d * ∫ ξ, bump0 ξ * exactN β s g (a • ξ + x)) ≤ gmcInt β g s (bumpAt a x) := by
  have hd1 : 1 ≤ d := by omega
  unfold gmcInt
  have h1 := integral_comp_affinePt (fun y => bumpAt a x y * gmcDens β g s y) ha x
  have hpow : (a ^ d) ≠ 0 := (pow_pos ha d).ne'
  have e1 : ∫ y, bumpAt a x y * gmcDens β g s y = a ^ d * ∫ ξ, bumpAt a x (a • ξ + x) * gmcDens β g s (a • ξ + x) := by
    rw [h1]
    field_simp
  rw [e1, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos ha d).le
  rw [← integral_const_mul]
  have hcE : Continuous fun ξ : Rd d => exactN β s g (a • ξ + x) :=
    (continuous_exactN hd β hs g).comp ((continuous_const_smul a).add continuous_const)
  have hcD : Continuous fun ξ : Rd d => gmcDens β g s (a • ξ + x) :=
    (continuous_gmcDens β g hs).comp ((continuous_const_smul a).add continuous_const)
  have hi1 : Integrable fun ξ : Rd d => nLow d β * (bump0 ξ * exactN β s g (a • ξ + x)) :=
    ((continuous_bump0.mul hcE).integrable_of_hasCompactSupport hasCompactSupport_bump0.mul_right).const_mul _
  have hi2 : Integrable fun ξ : Rd d => bumpAt a x (a • ξ + x) * gmcDens β g s (a • ξ + x) := by
    simp_rw [bumpAt_smul_add ha]
    exact (continuous_bump0.mul hcD).integrable_of_hasCompactSupport hasCompactSupport_bump0.mul_right
  refine integral_mono hi1 hi2 fun ξ => ?_
  simp only
  rw [bumpAt_smul_add ha, gmcDens_eq_mul hd1 β g hs]
  by_cases hξ : bump0 ξ = 0
  · simp [hξ]
  have hn : ‖a • ξ + x‖ ≤ 2 := by
    have h2 := norm_le_of_bump0_ne_zero hξ
    have h3 : ‖a • ξ‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      nlinarith [norm_nonneg ξ]
    linarith [norm_add_le (a • ξ) x]
  have hl := le_nnK hd β hs hs1 hn
  have he := exactN_pos β s g (a • ξ + x)
  have hb := bump0_nonneg ξ
  calc nLow d β * (bump0 ξ * exactN β s g (a • ξ + x))
      = bump0 ξ * (nLow d β * exactN β s g (a • ξ + x)) := by ring
    _ ≤ bump0 ξ * (nnK β s (a • ξ + x) * exactN β s g (a • ξ + x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl he.le) hb

/-! ### Step 2: negative moments -/

lemma exp_neg_le_rpow {w q : ℝ} (hw : 0 < w) (hq : 0 < q) : Real.exp (-w) ≤ q ^ q * w ^ (-q) := by
  have h1 : w / q ≤ Real.exp (w / q) := by
    have := Real.add_one_le_exp (w / q)
    linarith
  have h2 : (w / q) ^ q ≤ Real.exp w := by
    have h3 := Real.rpow_le_rpow (by positivity) h1 hq.le
    rwa [← Real.exp_mul, div_mul_cancel₀ _ hq.ne'] at h3
  have h4 : Real.exp (-w) = (Real.exp w)⁻¹ := Real.exp_neg w
  have h5 : q ^ q * w ^ (-q) = ((w / q) ^ q)⁻¹ := by
    rw [Real.div_rpow hw.le hq.le, inv_div, Real.rpow_neg hw.le]
    rfl
  rw [h4, h5]
  exact inv_anti₀ (by positivity) h2

/-- The Laplace transform of the exact-variance integral, uniformly in the scale. -/
theorem exists_lintegral_exp_neg_le (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (h2β : 2 * β ^ 2 < d) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 → ∀ y, 0 < y →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(y * ∫ ξ, bump0 ξ * exactN β t (h ω) ξ))) ∂P ≤ ENNReal.ofReal (C * min 1 (y ^ (-q))) := by
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  set B := negB q (∫ x : Rd d, bump0 x) (e2Bar d β (∫ x : Rd d, bump0 x) 1 (1 / 2) + 1) (e3Bar d β (∫ x : Rd d, bump0 x) 1 (1 / 2) + 1) with hB
  refine ⟨max 1 (q ^ q * B), le_max_left _ _, fun t ht ht1 y hy => ?_⟩
  have hneg := hh.lintegral_exactS_rpow_neg_le hd β ht ht1 continuous_bump0 hasCompactSupport_bump0 bump0_nonneg bump0_le_one tsupport_bump0
    integral_bump0_pos hq h2β
  rw [← hB] at hneg
  have hWpos : ∀ ω, 0 < ∫ ξ, bump0 ξ * exactN β t (h ω) ξ := fun ω => by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (continuous_bump0.mul (continuous_exactN hd2 β ht (h ω))) hasCompactSupport_bump0.mul_right
      (fun x => mul_nonneg (bump0_nonneg x) (exactN_pos _ _ _ _).le) (mul_ne_zero ?_ (exactN_pos _ _ _ _).ne')
    simp [bump0]
  have hqq : 0 ≤ q ^ q := by positivity
  have hyq : 0 < y ^ (-q) := by positivity
  -- the two bounds
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(y * ∫ ξ, bump0 ξ * exactN β t (h ω) ξ))) ∂P ≤ 1 := by
    calc _ ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => by
          rw [ENNReal.ofReal_le_one]
          exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hy (hWpos ω)).le)
      _ = 1 := by simp
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(y * ∫ ξ, bump0 ξ * exactN β t (h ω) ξ))) ∂P ≤
      ENNReal.ofReal (q ^ q * y ^ (-q)) * ENNReal.ofReal B := by
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (q ^ q * y ^ (-q)) * ENNReal.ofReal ((∫ ξ, bump0 ξ * exactN β t (h ω) ξ) ^ (-q)) ∂P :=
          lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ((exp_neg_le_rpow (mul_pos hy (hWpos ω)) hq).trans (le_of_eq ?_))
            rw [Real.mul_rpow hy.le (hWpos ω).le]
            ring
      _ = ENNReal.ofReal (q ^ q * y ^ (-q)) * ∫⁻ ω, ENNReal.ofReal ((∫ ξ, bump0 ξ * exactN β t (h ω) ξ) ^ (-q)) ∂P := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := mul_le_mul_right hneg _
  have hC : 0 ≤ max 1 (q ^ q * B) := zero_le_one.trans (le_max_left _ _)
  rcases le_total 1 (y ^ (-q)) with hle | hle
  · rw [min_eq_left hle, mul_one]
    exact h1.trans (ENNReal.one_le_ofReal.2 (le_max_left _ _))
  · rw [min_eq_right hle]
    refine h2.trans ?_
    by_cases hB0 : 0 ≤ B
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc q ^ q * y ^ (-q) * B = q ^ q * B * y ^ (-q) := by ring
        _ ≤ max 1 (q ^ q * B) * y ^ (-q) := mul_le_mul_of_nonneg_right (le_max_right _ _) hyq.le
    · rw [ENNReal.ofReal_of_nonpos (not_le.1 hB0).le, mul_zero]
      exact zero_le

/-! ### (4.d) with Step 2 -/

/-- `E[1 ∧ (c e^{X_v})^{-q}]`, for `X_v ∼ N(-Dv, β²v)`. -/
noncomputable def lapJ (β D q c v : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (min 1 ((c * Real.exp y) ^ (-q))) ∂(gaussianReal (-D * v) (β ^ 2 * v).toNNReal)

/-- Kahane's comparison with the negative moment, at one mollification scale. -/
theorem ofReal_integral_exp_le (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} {q C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ t, 0 < t → t ≤ 1 → ∀ y, 0 < y →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(y * ∫ ξ, bump0 ξ * exactN β t (h ω) ξ))) ∂P ≤ ENNReal.ofReal (C * min 1 (y ^ (-q))))
    {a t τ : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ 1) (hτ : 0 < τ) {x : Rd d} (c : ℝ≥0)
    (hcov : ∀ u ∈ tsupport (bump0 (d := d)), ∀ v ∈ tsupport (bump0 (d := d)),
      β ^ 2 * covBil (mollTest (a * t) (a • u + x)) (mollTest (a * t) (a • v + x)) ≤ β ^ 2 * covBil (mollTest t u) (mollTest t v) + c) :
    ENNReal.ofReal (∫ ω, Real.exp (-(τ * ∫ ξ, bump0 ξ * exactN β (a * t) (h ω) (a • ξ + x))) ∂P) ≤
      ENNReal.ofReal C * ∫⁻ g, ENNReal.ofReal (min 1 ((τ * Real.exp (g - c / 2)) ^ (-q))) ∂(gaussianReal 0 c) := by
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  have hK := kahane_laplace hd2 hh β continuous_bump0 hasCompactSupport_bump0 bump0_nonneg integral_bump0_pos (mul_pos ha ht) ht c hcov hτ.le
  have hW : Measurable fun ω => ∫ ξ, bump0 ξ * exactN β t (h ω) ξ := by
    have := measurable_integral_exactN hd2 hh β continuous_bump0 hasCompactSupport_bump0 ht 1 (0 : Rd d)
    simpa using this
  have hWnn : ∀ ω, 0 ≤ ∫ ξ, bump0 ξ * exactN β t (h ω) ξ := fun ω =>
    integral_nonneg fun ξ => mul_nonneg (bump0_nonneg ξ) (exactN_pos _ _ _ _).le
  have hm : Measurable fun z : Ω × ℝ => Real.exp (-(τ * (Real.exp (z.2 - c / 2) * ∫ ξ, bump0 ξ * exactN β t (h z.1) ξ))) := by
    have h2 : Measurable fun z : Ω × ℝ => Real.exp (z.2 - c / 2) := (measurable_snd.sub_const _).exp
    exact ((h2.mul (hW.comp measurable_fst)).const_mul τ).neg.exp
  have hint : Integrable (fun z : Ω × ℝ => Real.exp (-(τ * (Real.exp (z.2 - c / 2) * ∫ ξ, bump0 ξ * exactN β t (h z.1) ξ))))
      (P.prod (gaussianReal 0 c)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hτ.le (mul_nonneg (Real.exp_pos _).le (hWnn _))))
  refine (ENNReal.ofReal_le_ofReal hK).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => (Real.exp_pos _).le),
    lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun g => ?_
  have hy : 0 < τ * Real.exp (g - c / 2) := mul_pos hτ (Real.exp_pos _)
  have h3 := hC t ht ht1 _ hy
  have e : ∀ ω, τ * (Real.exp (g - c / 2) * ∫ ξ, bump0 ξ * exactN β t (h ω) ξ) =
      τ * Real.exp (g - c / 2) * ∫ ξ, bump0 ξ * exactN β t (h ω) ξ := fun ω => by ring
  simp only [e]
  refine h3.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by linarith)]

/-- The identity of the exponents in (4.d). -/
lemma tau_mul_exp_eq {β θ r K K₀ v g : ℝ} {d : ℕ} (hr : 0 < r) (hv : v = Real.log (1 / r) + K₀) :
    K * r ^ (-2 * β ^ 2) * (nLow d β * (θ * r) ^ d) * Real.exp (g - β ^ 2 * v / 2) =
      nLow d β * θ ^ d * Real.exp (((d : ℝ) - 2 * β ^ 2) * K₀) * K * Real.exp (g - ((d : ℝ) - 3 * β ^ 2 / 2) * v) := by
  have hlog : Real.log r = K₀ - v := by
    rw [hv, one_div, Real.log_inv]
    ring
  have e1 : r ^ (-2 * β ^ 2) = Real.exp (Real.log r * (-2 * β ^ 2)) := Real.rpow_def_of_pos hr _
  have e2 : r ^ d = Real.exp (d * Real.log r) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr, mul_comm]
  have e3 : Real.log r * (-2 * β ^ 2) + d * Real.log r + (g - β ^ 2 * v / 2) =
      ((d : ℝ) - 2 * β ^ 2) * K₀ + (g - ((d : ℝ) - 3 * β ^ 2 / 2) * v) := by
    rw [hlog]
    ring
  calc K * r ^ (-2 * β ^ 2) * (nLow d β * (θ * r) ^ d) * Real.exp (g - β ^ 2 * v / 2)
      = K * nLow d β * θ ^ d * (Real.exp (Real.log r * (-2 * β ^ 2)) * Real.exp (d * Real.log r) * Real.exp (g - β ^ 2 * v / 2)) := by
        rw [e1, mul_pow, e2]
        ring
    _ = K * nLow d β * θ ^ d * Real.exp (((d : ℝ) - 2 * β ^ 2) * K₀ + (g - ((d : ℝ) - 3 * β ^ 2 / 2) * v)) := by
        rw [← Real.exp_add, ← Real.exp_add, e3]
    _ = _ := by
        rw [Real.exp_add]
        ring

/-- The law of `g` and of `X_v`. -/
theorem lintegral_min_eq_lapJ {β D q c₂ τ v : ℝ} {c : ℝ≥0} (hc : (c : ℝ) = β ^ 2 * v)
    (hτ : ∀ g : ℝ, τ * Real.exp (g - c / 2) = c₂ * Real.exp (g - D * v)) :
    ∫⁻ g, ENNReal.ofReal (min 1 ((τ * Real.exp (g - c / 2)) ^ (-q))) ∂(gaussianReal 0 c) = lapJ β D q c₂ v := by
  have hcn : (β ^ 2 * v).toNNReal = c := by
    rw [← hc]
    exact Real.toNNReal_coe
  have hmap : gaussianReal (-D * v) (β ^ 2 * v).toNNReal = (gaussianReal 0 c).map (fun g => g + (-D * v)) := by
    rw [gaussianReal_map_add_const, zero_add, hcn]
  unfold lapJ
  rw [hmap, lintegral_map (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun g => ?_
  rw [hτ]
  have e : g - D * v = g + -D * v := by ring
  rw [e]

/-- **(4.d) and Step 2 of Lemma 4.1.** -/
theorem laplace_ball_le (hd : 3 ≤ d) (hh : IsCovField h P) {β θ : ℝ} (hβ : β ^ 2 + 2 < d) (h2β : 2 * β ^ 2 < d) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {q : ℝ} (hq : 0 < q) :
    ∃ C c₂ K₀ : ℝ, 0 ≤ C ∧ 0 < c₂ ∧ 0 ≤ K₀ ∧ ∀ x : Rd d, ‖x‖ ≤ 1 → ∀ r, 0 < r → r ≤ 1 / 2 → ∀ K, 0 < K →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(K * r ^ (-2 * β ^ 2) * (gmc β (h ω) (ball x (θ * r))).toReal))) ∂P ≤
        ENNReal.ofReal C * lapJ β ((d : ℝ) - 3 * β ^ 2 / 2) q (nLow d β * θ ^ d * Real.exp (((d : ℝ) - 2 * β ^ 2) * K₀) * K) (Real.log (1 / r) + K₀) := by
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  obtain ⟨C, hC1, hC⟩ := exists_lintegral_exp_neg_le hd hh h2β hq
  set K₀ : ℝ := -Real.log θ + cScale d 2 with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have h1 : Real.log θ ≤ 0 := Real.log_nonpos hθ.le hθ1
    have h2 := cScale_nonneg d (R := 2) (by norm_num)
    linarith
  refine ⟨C, nLow d β * θ ^ d * Real.exp (((d : ℝ) - 2 * β ^ 2) * K₀), K₀, by linarith, by have := nLow_pos d β; positivity, hK₀0, ?_⟩
  intro x hx r hr hr2 K hK
  set a := θ * r with ha
  have ha0 : 0 < a := mul_pos hθ hr
  have ha2 : a ≤ 1 / 2 := by nlinarith
  set v := Real.log (1 / r) + K₀ with hv
  have hlog : -Real.log a + cScale d 2 = v := by
    rw [ha, Real.log_mul hθ.ne' hr.ne', hv, hK₀, one_div, Real.log_inv]
    ring
  have hv0 : 0 ≤ v := by
    have h1 : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
    linarith
  set c : ℝ≥0 := (β ^ 2 * v).toNNReal with hc
  have hcR : (c : ℝ) = β ^ 2 * v := Real.coe_toNNReal _ (by positivity)
  set Kp := K * r ^ (-2 * β ^ 2) with hKp
  have hKp0 : 0 < Kp := by positivity
  set τ := Kp * (nLow d β * a ^ d) with hτ
  have hτ0 : 0 < τ := by have := nLow_pos d β; positivity
  -- the comparison of the covariances
  have hcov : ∀ t, 0 < t → t ≤ 1 → ∀ u ∈ tsupport (bump0 (d := d)), ∀ w ∈ tsupport (bump0 (d := d)),
      β ^ 2 * covBil (mollTest (a * t) (a • u + x)) (mollTest (a * t) (a • w + x)) ≤
        β ^ 2 * covBil (mollTest t u) (mollTest t w) + c := by
    intro t ht ht1 u hu w hw
    have hnu : ‖u‖ ≤ 1 / 2 := by simpa using tsupport_bump0 hu
    have hnw : ‖w‖ ≤ 1 / 2 := by simpa using tsupport_bump0 hw
    have hb : ∀ {y : Rd d}, ‖y‖ ≤ 1 / 2 → ‖a • y + x‖ ≤ 2 := fun {y} hy => by
      have h3 : ‖a • y‖ ≤ 1 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg ha0.le]
        nlinarith [norm_nonneg y]
      linarith [norm_add_le (a • y) x]
    have h1 := covBil_scale_le hd2 ha0 ht (by nlinarith) ht1 (hb hnu) (hb hnw) (by linarith) (by linarith)
    rw [hlog] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg β)
    rw [hcR]
    linarith
  -- the identity of the exponents
  have hτg : ∀ g : ℝ, τ * Real.exp (g - c / 2) =
      nLow d β * θ ^ d * Real.exp (((d : ℝ) - 2 * β ^ 2) * K₀) * K * Real.exp (g - ((d : ℝ) - 3 * β ^ 2 / 2) * v) := by
    intro g
    rw [hcR, hτ, hKp, ha]
    exact tau_mul_exp_eq hr hv
  have hR := lintegral_min_eq_lapJ (q := q) hcR hτg
  rw [← hR]
  set Rt := ENNReal.ofReal C * ∫⁻ g, ENNReal.ofReal (min 1 ((τ * Real.exp (g - c / 2)) ^ (-q))) ∂(gaussianReal 0 c) with hRt
  -- the scales
  let tn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have htn : ∀ n, 0 < tn n := fun n => by positivity
  have htn1 : ∀ n, tn n ≤ 1 := fun n => by
    refine (div_le_one (by positivity)).2 ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have htlim : Tendsto (fun n => a * tn n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mul_pos ha0 (htn n)⟩
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a
    simpa [tn] using this
  -- the discrete bound
  have hstep : ∀ n, ENNReal.ofReal (∫ ω, Real.exp (-(Kp * gmcInt β (h ω) (a * tn n) (bumpAt a x))) ∂P) ≤ Rt := by
    intro n
    refine le_trans ?_ (ofReal_integral_exp_le hd hh hC1 hC ha0 (htn n) (htn1 n) hτ0 c (hcov _ (htn n) (htn1 n)))
    refine ENNReal.ofReal_le_ofReal (integral_mono_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos _).le) ?_ (ae_of_all _ fun ω => ?_))
    · have hU := measurable_integral_exactN hd2 hh β continuous_bump0 hasCompactSupport_bump0 (mul_pos ha0 (htn n)) a x
      refine Integrable.of_bound ((hU.const_mul τ).neg.exp).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hτ0.le ?_))
      exact integral_nonneg fun ξ => mul_nonneg (bump0_nonneg ξ) (exactN_pos _ _ _ _).le
    · refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h1 := le_gmcInt_bumpAt hd2 β (h ω) ha0 ha2 (mul_pos ha0 (htn n)) (by nlinarith [htn1 n, htn n]) hx
      calc τ * ∫ ξ, bump0 ξ * exactN β (a * tn n) (h ω) (a • ξ + x)
          = Kp * (nLow d β * (a ^ d * ∫ ξ, bump0 ξ * exactN β (a * tn n) (h ω) (a • ξ + x))) := by rw [hτ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hKp0.le
  -- the limit
  set E : Ω → ℝ := fun ω => ∫ y, bumpAt a x y ∂(gmc β (h ω)) with hE
  have hbc := continuous_bumpAt a x
  have hbs := hasCompactSupport_bumpAt ha0 x
  have hEm : Measurable E := (measurable_integral_gmc β hbc hbs).comp hh.measurable
  have hae := hh.ae_exists_isGMCLimit hd hβ
  have hlim : Tendsto (fun n => ∫ ω, Real.exp (-(Kp * gmcInt β (h ω) (a * tn n) (bumpAt a x))) ∂P) atTop (𝓝 (∫ ω, Real.exp (-(Kp * E ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · have := ((measurable_gmcInt β (mul_pos ha0 (htn n)) (bumpAt a x) hbc.measurable).comp hh.measurable).const_mul Kp
      exact this.neg.exp.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hKp0.le (gmcInt_nonneg β _ (mul_pos ha0 (htn n)) (bumpAt_nonneg a x))))
    · filter_upwards [hae] with ω hω
      have h1 := (gmc_isGMCLimit hω).2 _ hbc hbs
      rw [tendsto_gmcInt_iff] at h1
      exact Real.continuous_exp.continuousAt.tendsto.comp (((h1.comp htlim).const_mul Kp).neg)
  have hle : ENNReal.ofReal (∫ ω, Real.exp (-(Kp * E ω)) ∂P) ≤ Rt :=
    le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim) hstep
  have hEint : Integrable (fun ω => Real.exp (-(Kp * E ω))) P := by
    refine Integrable.of_bound ((hEm.const_mul Kp).neg.exp).aestronglyMeasurable (Real.exp (Kp * 0) + 1) ?_
    filter_upwards [hae] with ω _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h0 : 0 ≤ E ω := integral_nonneg fun y => bumpAt_nonneg a x y
    have : Real.exp (-(Kp * E ω)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hKp0.le h0))
    simp only [mul_zero, Real.exp_zero]
    linarith
  rw [ofReal_integral_eq_lintegral_ofReal hEint (ae_of_all _ fun ω => (Real.exp_pos _).le)] at hle
  refine le_trans (lintegral_mono fun ω => ?_) hle
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hKp0.le)))
  have := isLocallyFiniteMeasure_gmc β (h ω)
  exact integral_bumpAt_le ha0 x _

/-! ### The integral (4.2) -/

/-- **The integral (4.2).** For `λ > 0`: `∫_0^{1/2} R^{λ-1} J(cK, log(1/R) + K₀) dR ≤ C K^{-s}`, for `s` the positive root of `D s + (β²/2) s² = λ`. -/
theorem lintegral_lapJ_le {β D l q c K₀ : ℝ} (hβ : 0 < β) (hl : 0 < l) (hc : 0 < c) (hK₀ : 0 ≤ K₀) (hq : resS D (β ^ 2) l < q) :
    ∫⁻ R in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (R ^ (l - 1)) * lapJ β D q c (Real.log (1 / R) + K₀) ≤
      ENNReal.ofReal (Real.exp (l * K₀) * ((resK D (β ^ 2) l)⁻¹ * ((resS D (β ^ 2) l)⁻¹ + (q - resS D (β ^ 2) l)⁻¹) * c ^ (-resS D (β ^ 2) l))) := by
  have hσ : 0 < β ^ 2 := by positivity
  have hsub : ∀ v ∈ Ioi (Real.log 2 + K₀), HasDerivWithinAt (fun v : ℝ => Real.exp (K₀ - v)) (-Real.exp (K₀ - v)) (Ioi (Real.log 2 + K₀)) v := by
    intro v _
    have h1 : HasDerivAt (fun v : ℝ => K₀ - v) (-1) v := by simpa using (hasDerivAt_id v).const_sub K₀
    have h2 := h1.exp
    rw [mul_neg_one] at h2
    exact h2.hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ => Real.exp (K₀ - v)) (Ioi (Real.log 2 + K₀)) := by
    intro x _ y _ hxy
    have := Real.exp_injective hxy
    linarith
  have himg : (fun v : ℝ => Real.exp (K₀ - v)) '' Ioi (Real.log 2 + K₀) = Ioo 0 (1 / 2) := by
    ext R
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : Real.log 2 + K₀ < v := hv
      refine ⟨Real.exp_pos _, ?_⟩
      have : K₀ - v < -Real.log 2 := by linarith
      calc Real.exp (K₀ - v) < Real.exp (-Real.log 2) := Real.exp_lt_exp.2 this
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    · rintro ⟨hR0, hR2⟩
      refine ⟨K₀ - Real.log R, ?_, ?_⟩
      · have : Real.log R < -Real.log 2 := by
          have h3 := Real.log_lt_log hR0 hR2
          rwa [one_div, Real.log_inv] at h3
        show Real.log 2 + K₀ < K₀ - Real.log R
        linarith
      · show Real.exp (K₀ - (K₀ - Real.log R)) = R
        rw [sub_sub_cancel, Real.exp_log hR0]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hsub hinj
    (fun R => ENNReal.ofReal (R ^ (l - 1)) * lapJ β D q c (Real.log (1 / R) + K₀))
  rw [himg] at h
  rw [h]
  have hpt : ∀ v ∈ Ioi (Real.log 2 + K₀), ENNReal.ofReal |-Real.exp (K₀ - v)| *
      (ENNReal.ofReal (Real.exp (K₀ - v) ^ (l - 1)) * lapJ β D q c (Real.log (1 / Real.exp (K₀ - v)) + K₀)) =
      ENNReal.ofReal (Real.exp (l * K₀)) * (ENNReal.ofReal (Real.exp (-l * v)) * lapJ β D q c v) := by
    intro v _
    have e1 : Real.log (1 / Real.exp (K₀ - v)) + K₀ = v := by
      rw [one_div, Real.log_inv, Real.log_exp]
      ring
    rw [e1, abs_neg, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  have hsubset : Ioi (Real.log 2 + K₀) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith)
  refine (lintegral_mono_set hsubset).trans ?_
  exact lintegral_resolvent_tail_le hσ hl hc hq

end GMCTilings.Normalizer
