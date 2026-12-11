import GMCTilings.GMC.SphereEnergy
import GMCTilings.GMC.Chain

/-!
# The core of Lemma 4.C: the second moment of `μ^δ`, with weights

`integral_gmcInt_mul` computes `E[μ^s(f) μ^t(g)] = ∬ f(x) g(y) exp(aK β s t x y)`. The second difference in `(s, t)` of the exponential is bounded in `abs_kernel_second_diff_le`, which is the
discrete form of T3's bound on `E(∂_δ Λ_δ)²`. The weights `w δ x` (log-weights, deterministic) carry the insertions of Lemma 4.D and Proposition 1.I(c) without any recentring.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- A crude bound of the kernel on bounded sets, at fixed scales. -/
theorem exp_aK_le_crude (hd : 2 ≤ d) (β : ℝ) {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) {R : ℝ}
    {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    Real.exp (aK β s t x y) ≤ Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R + 2)) +
      β ^ 2 * (-Real.log t + cPotUp d)) := by
  refine Real.exp_le_exp.2 ?_
  unfold aK
  have hd1 : 1 ≤ d := by omega
  have hβ : 0 ≤ β ^ 2 := sq_nonneg β
  have h1 := abs_le.1 (abs_sphA_mollTest_le hd hs hs1 x)
  have h2 := abs_le.1 (abs_sphA_mollTest_le hd ht ht1 y)
  have h3 := logCovRd_mollTest_le_crude hd1 hs ht x y
  have hxl : Real.log (‖x‖ + 2) ≤ Real.log (R + 2) := Real.log_le_log (by positivity) (by linarith)
  have hyl : Real.log (‖y‖ + 2) ≤ Real.log (R + 2) := Real.log_le_log (by positivity) (by linarith)
  have h4 : -2 * β ^ 2 * sphA (mollTest s x) ≤ 2 * β ^ 2 * (2 ^ d + Real.log (R + 2)) := by
    have : -sphA (mollTest s x) ≤ 2 ^ d + Real.log (R + 2) := by linarith [h1.1]
    nlinarith
  have h5 : -2 * β ^ 2 * sphA (mollTest t y) ≤ 2 * β ^ 2 * (2 ^ d + Real.log (R + 2)) := by
    have : -sphA (mollTest t y) ≤ 2 ^ d + Real.log (R + 2) := by linarith [h2.1]
    nlinarith
  have h6 : β ^ 2 * logCovRd (mollTest s x) (mollTest t y) ≤ β ^ 2 * (-Real.log t + cPotUp d) :=
    mul_le_mul_of_nonneg_left h3 hβ
  linarith

/-- **`E[μ^s(f) μ^t(g)]`.** -/
theorem IsCovField.integral_gmcInt_mul (hd : 2 ≤ d) (hh : IsCovField h P) (β : ℝ) {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) {f g : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Integrable (fun ω => gmcInt β (h ω) s f * gmcInt β (h ω) t g) P ∧
      Integrable (fun p : Rd d × Rd d => f p.1 * g p.2 * Real.exp (aK β s t p.1 p.2)) ∧
      ∫ ω, gmcInt β (h ω) s f * gmcInt β (h ω) t g ∂P =
        ∫ p : Rd d × Rd d, f p.1 * g p.2 * Real.exp (aK β s t p.1 p.2) := by
  have hd1 : 1 ≤ d := by omega
  have := hh.isProb
  let F : Ω × (Rd d × Rd d) → ℝ := fun z =>
    f z.2.1 * g z.2.2 * (gmcDens β (h z.1) s z.2.1 * gmcDens β (h z.1) t z.2.2)
  have hFm : Measurable F := by
    have h1 : Measurable fun z : Ω × (Rd d × Rd d) => gmcDens β (h z.1) s z.2.1 :=
      (hh.measurable_gmcDens β hs).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun z : Ω × (Rd d × Rd d) => gmcDens β (h z.1) t z.2.2 :=
      (hh.measurable_gmcDens β ht).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact ((hf.measurable.comp (measurable_fst.comp measurable_snd)).mul
      (hg.measurable.comp (measurable_snd.comp measurable_snd))).mul (h1.mul h2)
  have hpt : ∀ ω, gmcInt β (h ω) s f * gmcInt β (h ω) t g = ∫ p : Rd d × Rd d, F (ω, p) := by
    intro ω
    unfold gmcInt
    rw [← integral_prod_mul (f := fun x => f x * gmcDens β (h ω) s x) (g := fun y => g y * gmcDens β (h ω) t y),
      Measure.volume_eq_prod]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [F]
    ring
  have hE : ∀ p : Rd d × Rd d, ∫ ω, F (ω, p) ∂P = f p.1 * g p.2 * Real.exp (aK β s t p.1 p.2) := by
    intro p
    simp only [F]
    rw [integral_const_mul, hh.integral_gmcDens_mul hd1 β hs ht]
  have hEn : ∀ p : Rd d × Rd d, ∫ ω, ‖F (ω, p)‖ ∂P = |f p.1| * |g p.2| * Real.exp (aK β s t p.1 p.2) := by
    intro p
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_pos (gmcDens_pos β _ hs _), abs_of_pos (gmcDens_pos β _ ht _)]
    rw [integral_const_mul, hh.integral_gmcDens_mul hd1 β hs ht]
  -- the bound of the kernel on the supports
  obtain ⟨R₁, hR₁⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨R₂, hR₂⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set R := max (max R₁ R₂) 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  set C := Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R + 2)) + β ^ 2 * (-Real.log t + cPotUp d)) with hC
  have hCpos : 0 < C := Real.exp_pos _
  have hbd : ∀ p : Rd d × Rd d, |f p.1| * |g p.2| * Real.exp (aK β s t p.1 p.2) ≤ C * (|f p.1| * |g p.2|) := by
    intro p
    by_cases h1 : p.1 ∈ tsupport f
    · by_cases h2 : p.2 ∈ tsupport g
      · have h3 : ‖p.1‖ ≤ R := by
          have := hR₁ h1
          rw [mem_closedBall_zero_iff] at this
          exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
        have h4 : ‖p.2‖ ≤ R := by
          have := hR₂ h2
          rw [mem_closedBall_zero_iff] at this
          exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
        have h5 := exp_aK_le_crude hd β hs hs1 ht ht1 h3 h4
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left h5 (by positivity)
      · rw [image_eq_zero_of_notMem_tsupport h2]
        simp
    · rw [image_eq_zero_of_notMem_tsupport h1]
      simp
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hprod : Integrable fun p : Rd d × Rd d => |f p.1| * |g p.2| := by
    rw [Measure.volume_eq_prod]
    exact hfi.abs.mul_prod hgi.abs
  have hkerm : StronglyMeasurable fun p : Rd d × Rd d => ∫ ω, ‖F (ω, p)‖ ∂P :=
    (hFm.norm.stronglyMeasurable).integral_prod_left
  have hint : Integrable F (P.prod (volume : Measure (Rd d × Rd d))) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun p => ?_, ?_⟩
    · simp only [F]
      exact (hh.integrable_gmcDens_mul β p.1 p.2).const_mul _
    · refine Integrable.mono' (hprod.const_mul C) hkerm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [hEn, Real.norm_of_nonneg (by positivity)]
      exact hbd p
  have hkeri : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * Real.exp (aK β s t p.1 p.2) := by
    have h1 := hint.integral_prod_right
    exact h1.congr (ae_of_all _ fun p => hE p)
  refine ⟨?_, hkeri, ?_⟩
  · have h1 := hint.integral_prod_left
    exact h1.congr (ae_of_all _ fun ω => (hpt ω).symm)
  · simp_rw [hpt]
    have := integral_integral_swap (f := fun ω p => F (ω, p)) (μ := P) (ν := (volume : Measure (Rd d × Rd d))) hint
    rw [this]
    exact integral_congr_ae (ae_of_all _ hE)

/-! ### Real inequalities -/

theorem abs_exp_sub_one_le_mul (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have h1 := Real.add_one_le_exp (-x)
    have h2 := Real.exp_pos x
    have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hx])]
    have h1 := Real.add_one_le_exp x
    have h2 := Real.one_le_exp (x := -x) (by linarith)
    nlinarith

/-- The second difference of the exponential. -/
theorem abs_exp_second_diff_le (p q e : ℝ) :
    |Real.exp (p + q + e) - Real.exp p - Real.exp q + 1| ≤ Real.exp (|p| + |q| + |e|) * (|e| + |p| * |q|) := by
  have hid : Real.exp (p + q + e) - Real.exp p - Real.exp q + 1 =
      Real.exp (p + q) * (Real.exp e - 1) + (Real.exp p - 1) * (Real.exp q - 1) := by
    rw [Real.exp_add (p + q) e, Real.exp_add p q]
    ring
  rw [hid]
  have h1 : |Real.exp (p + q) * (Real.exp e - 1)| ≤ Real.exp (|p| + |q|) * (|e| * Real.exp |e|) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul ?_ (abs_exp_sub_one_le_mul e) (abs_nonneg _) (Real.exp_pos _).le
    exact Real.exp_le_exp.2 (by linarith [le_abs_self p, le_abs_self q])
  have h2 : |(Real.exp p - 1) * (Real.exp q - 1)| ≤ (|p| * Real.exp |p|) * (|q| * Real.exp |q|) := by
    rw [abs_mul]
    exact mul_le_mul (abs_exp_sub_one_le_mul p) (abs_exp_sub_one_le_mul q) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [Real.exp_add (|p| + |q|) |e|, Real.exp_add |p| |q|]
  have hE : 1 ≤ Real.exp |e| := Real.one_le_exp (abs_nonneg _)
  have hX : 0 ≤ Real.exp |p| * Real.exp |q| * (|p| * |q|) := by positivity
  have h3 : Real.exp |p| * Real.exp |q| * (|p| * |q|) ≤ Real.exp |p| * Real.exp |q| * (|p| * |q|) * Real.exp |e| :=
    le_mul_of_one_le_right hX hE
  calc Real.exp |p| * Real.exp |q| * (|e| * Real.exp |e|) + |p| * Real.exp |p| * (|q| * Real.exp |q|)
      = Real.exp |p| * Real.exp |q| * (|e| * Real.exp |e|) + Real.exp |p| * Real.exp |q| * (|p| * |q|) := by ring
    _ ≤ Real.exp |p| * Real.exp |q| * (|e| * Real.exp |e|) + Real.exp |p| * Real.exp |q| * (|p| * |q|) * Real.exp |e| := by
        linarith
    _ = _ := by ring

/-! ### The second difference of the kernel -/

/-- Log-weights, with the bounds that the `L²` estimate needs. -/
structure IsWeight (w : ℝ → Rd d → ℝ) (R₀ δ₀ M : ℝ) (g : ℝ → Rd d → ℝ) (gbar B : Rd d → ℝ) (N : Set (Rd d)) : Prop where
  diff : ∀ t s x, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ δ₀ → ‖x‖ ≤ R₀ → |w s x - w t x| ≤ (s - t) * g t x
  g_nonneg : ∀ t x, 0 < t → t ≤ δ₀ → ‖x‖ ≤ R₀ → 0 ≤ g t x
  g_mul : ∀ t x, 0 < t → t ≤ δ₀ → ‖x‖ ≤ R₀ → t * g t x ≤ M
  g_le : ∀ t x, 0 < t → t ≤ δ₀ → ‖x‖ ≤ R₀ → x ∉ N → g t x ≤ gbar x
  exp_le : ∀ t x, 0 < t → t ≤ δ₀ → ‖x‖ ≤ R₀ → x ∉ N → Real.exp (w t x) ≤ B x

/-- The dominating function of the second difference. -/
noncomputable def phiDom (β : ℝ) (gbar B : Rd d → ℝ) (p : Rd d × Rd d) : ℝ :=
  B p.1 * B p.2 * (‖p.1 - p.2‖ ^ (-β ^ 2) * ((‖p.1 - p.2‖ ^ 2)⁻¹ + gbar p.1 ^ 2 + gbar p.2 ^ 2))

/-- The exponent `A_ij = w_i(x) + w_j(y) + aK β i j x y`. -/
noncomputable def aW (w : ℝ → Rd d → ℝ) (β s t : ℝ) (x y : Rd d) : ℝ := w s x + w t y + aK β s t x y

theorem aW_first_diff (hd : 2 ≤ d) (w : ℝ → Rd d → ℝ) (β s t : ℝ) (x y : Rd d) :
    aW w β s t x y - aW w β t t x y =
      w s x - w t x - 2 * β ^ 2 * sphA (mollDiff s t x) + β ^ 2 * logCovRd (mollTest t y) (mollDiff s t x) := by
  have hd1 : 1 ≤ d := by omega
  rw [sphA_mollDiff hd, markov_logCovRd_comm hd1, logCovRd_mollDiff_left hd1]
  unfold aW aK
  ring

theorem aW_second_diff' (hd : 2 ≤ d) (w : ℝ → Rd d → ℝ) (β s t : ℝ) (x y : Rd d) :
    aW w β t s x y - aW w β t t x y =
      w s y - w t y - 2 * β ^ 2 * sphA (mollDiff s t y) + β ^ 2 * logCovRd (mollTest t x) (mollDiff s t y) := by
  have hd1 : 1 ≤ d := by omega
  rw [sphA_mollDiff hd, logCovRd_mollDiff_right hd1]
  unfold aW aK
  ring

theorem aW_mixed_diff (hd : 2 ≤ d) (w : ℝ → Rd d → ℝ) (β s t : ℝ) (x y : Rd d) :
    aW w β s s x y - aW w β s t x y - aW w β t s x y + aW w β t t x y =
      β ^ 2 * logCovRd (mollDiff s t x) (mollDiff s t y) := by
  have hd1 : 1 ≤ d := by omega
  rw [logCovRd_mollDiff_mollDiff hd1]
  unfold aW aK
  ring

/-- The upper bound of `exp(A_tt)`. -/
theorem exp_aW_self_le (hd : 2 ≤ d) (β : ℝ) {w : ℝ → Rd d → ℝ} {R₀ δ₀ M : ℝ} {g : ℝ → Rd d → ℝ} {gbar B : Rd d → ℝ}
    {N : Set (Rd d)} (hw : IsWeight w R₀ δ₀ M g gbar B N) (hδ₀ : δ₀ ≤ 1) {t : ℝ} (ht : 0 < t) (ht0 : t ≤ δ₀) {x y : Rd d}
    (hx : ‖x‖ ≤ R₀) (hy : ‖y‖ ≤ R₀) (hxN : x ∉ N) (hyN : y ∉ N) (hxy : x ≠ y) :
    Real.exp (aW w β t t x y) ≤ Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R₀ + 2)) +
      β ^ 2 * (cPotUp d + Real.log 2)) * (B x * B y * ‖x - y‖ ^ (-β ^ 2)) := by
  have hd1 : 1 ≤ d := by omega
  have hβ : 0 ≤ β ^ 2 := sq_nonneg β
  have ht1 : t ≤ 1 := ht0.trans hδ₀
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hR₀ : 0 ≤ R₀ := (norm_nonneg _).trans hx
  have h1 := abs_le.1 (abs_sphA_mollTest_le hd ht ht1 x)
  have h2 := abs_le.1 (abs_sphA_mollTest_le hd ht ht1 y)
  have h3 := logCovRd_mollTest_le hd1 ht x y
  have hxl : Real.log (‖x‖ + 2) ≤ Real.log (R₀ + 2) := Real.log_le_log (by positivity) (by linarith)
  have hyl : Real.log (‖y‖ + 2) ≤ Real.log (R₀ + 2) := Real.log_le_log (by positivity) (by linarith)
  have hm : 0 < max ‖x - y‖ t := lt_max_of_lt_right ht
  have hBx := hw.exp_le t x ht ht0 hx hxN
  have hBy := hw.exp_le t y ht ht0 hy hyN
  have hBx0 : 0 < B x := (Real.exp_pos _).trans_le hBx
  have hBy0 : 0 < B y := (Real.exp_pos _).trans_le hBy
  have hrpow : Real.exp (-β ^ 2 * Real.log (max ‖x - y‖ t)) ≤ ‖x - y‖ ^ (-β ^ 2) := by
    have h4 : (max ‖x - y‖ t) ^ (-β ^ 2) ≤ ‖x - y‖ ^ (-β ^ 2) :=
      Real.rpow_le_rpow_of_nonpos hr (le_max_left _ _) (by linarith)
    rw [Real.rpow_def_of_pos hm, mul_comm] at h4
    exact h4
  have hk : aK β t t x y ≤ (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R₀ + 2)) +
      β ^ 2 * (cPotUp d + Real.log 2)) + (-β ^ 2 * Real.log (max ‖x - y‖ t)) := by
    unfold aK
    have h4 : -2 * β ^ 2 * sphA (mollTest t x) ≤ 2 * β ^ 2 * (2 ^ d + Real.log (R₀ + 2)) := by
      have : -sphA (mollTest t x) ≤ 2 ^ d + Real.log (R₀ + 2) := by linarith [h1.1]
      nlinarith
    have h5 : -2 * β ^ 2 * sphA (mollTest t y) ≤ 2 * β ^ 2 * (2 ^ d + Real.log (R₀ + 2)) := by
      have : -sphA (mollTest t y) ≤ 2 ^ d + Real.log (R₀ + 2) := by linarith [h2.1]
      nlinarith
    have h6 := mul_le_mul_of_nonneg_left h3 hβ
    linarith
  unfold aW
  rw [Real.exp_add, Real.exp_add]
  have h7 := Real.exp_le_exp.2 hk
  rw [Real.exp_add] at h7
  calc Real.exp (w t x) * Real.exp (w t y) * Real.exp (aK β t t x y)
      ≤ (B x * B y) * (Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R₀ + 2)) +
          β ^ 2 * (cPotUp d + Real.log 2)) * ‖x - y‖ ^ (-β ^ 2)) := by
        refine mul_le_mul (mul_le_mul hBx hBy (Real.exp_pos _).le hBx0.le) ?_ (Real.exp_pos _).le (by positivity)
        exact h7.trans (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)
    _ = _ := by ring

theorem sq_add_three_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

/-- The numerical step of the second difference. -/
theorem core_real_bound {u r t gx gy Gx Gy M L m₁ m₂ R p q e : ℝ} (hu0 : 0 ≤ u) (hr : 0 < r) (ht : 0 < t) (hut : u ≤ t)
    (ht1 : t ≤ 1) (hgx : 0 ≤ gx) (hgy : 0 ≤ gy) (hGx : gx ≤ Gx) (hGy : gy ≤ Gy) (hMx : t * gx ≤ M) (hMy : t * gy ≤ M)
    (hL : 0 ≤ L) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hrR : r ≤ 2 * R) (hp : |p| ≤ u * (gx + L + m₁ / (r + t)))
    (hq : |q| ≤ u * (gy + L + m₁ / (r + t))) (he : |e| ≤ m₂ * u ^ 2 / (r + t) ^ 2) :
    |p| ≤ M + L + m₁ ∧ |q| ≤ M + L + m₁ ∧ |e| ≤ m₂ ∧
      |e| + |p| * |q| ≤ u ^ 2 * ((3 * (1 + L ^ 2 * (2 * R) ^ 2 + m₁ ^ 2) + m₂) * ((r ^ 2)⁻¹ + Gx ^ 2 + Gy ^ 2)) := by
  have hrt : 0 < r + t := by positivity
  have hc0 : 0 ≤ m₁ / (r + t) := by positivity
  have hur : u ≤ r + t := by linarith
  have hu1 : u ≤ 1 := hut.trans ht1
  have huc : u * (m₁ / (r + t)) ≤ m₁ := by
    rw [mul_div_assoc', div_le_iff₀ hrt]
    nlinarith
  have hug : ∀ g : ℝ, 0 ≤ g → t * g ≤ M → u * g ≤ M := fun g hg h => (mul_le_mul_of_nonneg_right hut hg).trans h
  have huL : u * L ≤ L := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hp.trans ?_
    have := hug gx hgx hMx
    rw [mul_add, mul_add]
    linarith
  · refine hq.trans ?_
    have := hug gy hgy hMy
    rw [mul_add, mul_add]
    linarith
  · refine he.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : u ^ 2 ≤ (r + t) ^ 2 := pow_le_pow_left₀ hu0 hur 2
    exact mul_le_mul_of_nonneg_left this hm₂
  · set c := m₁ / (r + t) with hc
    have hr2 : 0 < r ^ 2 := by positivity
    have hinv : 0 < (r ^ 2)⁻¹ := by positivity
    have hc2 : c ^ 2 ≤ m₁ ^ 2 * (r ^ 2)⁻¹ := by
      rw [hc, div_pow, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact inv_anti₀ hr2 (pow_le_pow_left₀ hr.le (by linarith) 2)
    have hL2 : L ^ 2 ≤ L ^ 2 * (2 * R) ^ 2 * (r ^ 2)⁻¹ := by
      have h1 : 1 ≤ (2 * R) ^ 2 * (r ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hr2]
        exact pow_le_pow_left₀ hr.le hrR 2
      calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * ((2 * R) ^ 2 * (r ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hgx2 : gx ^ 2 ≤ Gx ^ 2 := pow_le_pow_left₀ hgx hGx 2
    have hgy2 : gy ^ 2 ≤ Gy ^ 2 := pow_le_pow_left₀ hgy hGy 2
    set a := gx + L + c with ha
    set b := gy + L + c with hb
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have ha2 : a ^ 2 ≤ 3 * (gx ^ 2 + L ^ 2 + c ^ 2) := sq_add_three_le _ _ _
    have hb2 : b ^ 2 ≤ 3 * (gy ^ 2 + L ^ 2 + c ^ 2) := sq_add_three_le _ _ _
    have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
      have := sq_nonneg (a - b)
      have e : (a - b) ^ 2 = a ^ 2 - 2 * (a * b) + b ^ 2 := by ring
      rw [e] at this
      linarith
    set C₆ := 3 * (1 + L ^ 2 * (2 * R) ^ 2 + m₁ ^ 2) with hC₆
    have hC₆3 : 3 ≤ C₆ := by
      have : 0 ≤ L ^ 2 * (2 * R) ^ 2 + m₁ ^ 2 := by positivity
      rw [hC₆]
      linarith
    have hS0 : 0 ≤ (r ^ 2)⁻¹ + Gx ^ 2 + Gy ^ 2 := by positivity
    have hab2 : a * b ≤ C₆ * ((r ^ 2)⁻¹ + Gx ^ 2 + Gy ^ 2) := by
      have h1 : a * b ≤ (3 / 2) * (Gx ^ 2 + Gy ^ 2) + 3 * (L ^ 2 * (2 * R) ^ 2 + m₁ ^ 2) * (r ^ 2)⁻¹ := by
        have e : 3 * (L ^ 2 * (2 * R) ^ 2 + m₁ ^ 2) * (r ^ 2)⁻¹ = 3 * (L ^ 2 * (2 * R) ^ 2 * (r ^ 2)⁻¹) + 3 * (m₁ ^ 2 * (r ^ 2)⁻¹) := by ring
        rw [e]
        linarith
      refine h1.trans ?_
      have hK : 0 ≤ L ^ 2 * (2 * R) ^ 2 + m₁ ^ 2 := by positivity
      have e : C₆ * ((r ^ 2)⁻¹ + Gx ^ 2 + Gy ^ 2) =
          3 * (L ^ 2 * (2 * R) ^ 2 + m₁ ^ 2) * (r ^ 2)⁻¹ + 3 * (r ^ 2)⁻¹ + C₆ * (Gx ^ 2 + Gy ^ 2) := by
        rw [hC₆]
        ring
      rw [e]
      have h2 : (3 / 2) * (Gx ^ 2 + Gy ^ 2) ≤ C₆ * (Gx ^ 2 + Gy ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hpq : |p| * |q| ≤ u ^ 2 * (a * b) := by
      calc |p| * |q| ≤ (u * a) * (u * b) := mul_le_mul hp hq (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have he2 : |e| ≤ u ^ 2 * (m₂ * (r ^ 2)⁻¹) := by
      refine he.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h1 : r ^ 2 ≤ (r + t) ^ 2 := pow_le_pow_left₀ hr.le (by linarith) 2
      have h2 : 1 ≤ (r ^ 2)⁻¹ * (r + t) ^ 2 := by
        rw [← div_eq_inv_mul, one_le_div hr2]
        exact h1
      have h3 : 0 ≤ m₂ * u ^ 2 := by positivity
      calc m₂ * u ^ 2 = m₂ * u ^ 2 * 1 := (mul_one _).symm
        _ ≤ m₂ * u ^ 2 * ((r ^ 2)⁻¹ * (r + t) ^ 2) := mul_le_mul_of_nonneg_left h2 h3
        _ = _ := by ring
    have hu2 : 0 ≤ u ^ 2 := by positivity
    calc |e| + |p| * |q| ≤ u ^ 2 * (m₂ * (r ^ 2)⁻¹) + u ^ 2 * (a * b) := add_le_add he2 hpq
      _ = u ^ 2 * (m₂ * (r ^ 2)⁻¹ + a * b) := by ring
      _ ≤ u ^ 2 * ((C₆ + m₂) * ((r ^ 2)⁻¹ + Gx ^ 2 + Gy ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hu2
          have h1 : m₂ * (r ^ 2)⁻¹ ≤ m₂ * ((r ^ 2)⁻¹ + Gx ^ 2 + Gy ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hm₂
            have : 0 ≤ Gx ^ 2 + Gy ^ 2 := by positivity
            linarith
          have e : (C₆ + m₂) * ((r ^ 2)⁻¹ + Gx ^ 2 + Gy ^ 2) =
              m₂ * ((r ^ 2)⁻¹ + Gx ^ 2 + Gy ^ 2) + C₆ * ((r ^ 2)⁻¹ + Gx ^ 2 + Gy ^ 2) := by ring
          rw [e]
          linarith

/-- **The second difference of the kernel.** `|e^{A_ss} - e^{A_st} - e^{A_ts} + e^{A_tt}| ≤ K (s-t)² Φ(x,y)`. -/
theorem exists_abs_kernel_second_diff_le (hd : 3 ≤ d) (β : ℝ) {w : ℝ → Rd d → ℝ} {R₀ δ₀ M : ℝ} {g : ℝ → Rd d → ℝ}
    {gbar B : Rd d → ℝ} {N : Set (Rd d)} (hw : IsWeight w R₀ δ₀ M g gbar B N) (hδ₀ : δ₀ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t s, 0 < t → t ≤ s → s ≤ 2 * t → s ≤ δ₀ → ∀ x y : Rd d, ‖x‖ ≤ R₀ → ‖y‖ ≤ R₀ → x ∉ N → y ∉ N → x ≠ y →
      |Real.exp (aW w β s s x y) - Real.exp (aW w β s t x y) - Real.exp (aW w β t s x y) + Real.exp (aW w β t t x y)| ≤
        K * (s - t) ^ 2 * phiDom β gbar B (x, y) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hβ : 0 ≤ β ^ 2 := sq_nonneg β
  have hcP := cPotDiff_nonneg d
  have hG := (Gd_pos d).le
  have hcM := cMix_nonneg d
  have hcS := cSec_nonneg d
  set L := 2 * β ^ 2 * (cPotDiff d * Gd d) with hL
  set m₁ := β ^ 2 * cMix d with hm₁
  set m₂ := β ^ 2 * cSec d with hm₂
  have hL0 : 0 ≤ L := by positivity
  have hm₁0 : 0 ≤ m₁ := by positivity
  have hm₂0 : 0 ≤ m₂ := by positivity
  set C₅ := Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R₀ + 2)) + β ^ 2 * (cPotUp d + Real.log 2)) with hC₅
  set C₆ := 3 * (1 + L ^ 2 * (2 * R₀) ^ 2 + m₁ ^ 2) + m₂ with hC₆
  have hC₆0 : 0 ≤ C₆ := by positivity
  refine ⟨C₅ * (Real.exp (2 * (M + L + m₁) + m₂) * C₆), by positivity, fun t s ht hts hst hs0 x y hx hy hxN hyN hxy => ?_⟩
  have ht0 : t ≤ δ₀ := hts.trans hs0
  have ht1 : t ≤ 1 := ht0.trans hδ₀
  have hu0 : 0 ≤ s - t := by linarith
  have hut : s - t ≤ t := by linarith
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set p := aW w β s t x y - aW w β t t x y with hp
  set q := aW w β t s x y - aW w β t t x y with hq
  set e := aW w β s s x y - aW w β s t x y - aW w β t s x y + aW w β t t x y with he
  have hpb : |p| ≤ (s - t) * (g t x + L + m₁ / (‖x - y‖ + t)) := by
    rw [hp, aW_first_diff hd2]
    have h1 := hw.diff t s x ht hts hst hs0 hx
    have h2 := abs_sphA_mollDiff_le hd ht hts hst x
    have h3 := abs_logCovRd_moll_mollDiff_le hd1 ht hts hst ht (by linarith) x y
    have e1 : w s x - w t x - 2 * β ^ 2 * sphA (mollDiff s t x) + β ^ 2 * logCovRd (mollTest t y) (mollDiff s t x) =
        (w s x - w t x) + (-(2 * β ^ 2) * sphA (mollDiff s t x)) + β ^ 2 * logCovRd (mollTest t y) (mollDiff s t x) := by ring
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    have h4 : |(-(2 * β ^ 2)) * sphA (mollDiff s t x)| ≤ (s - t) * L := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * β ^ 2)]
      calc 2 * β ^ 2 * |sphA (mollDiff s t x)| ≤ 2 * β ^ 2 * (cPotDiff d * Gd d * (s - t)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [hL]; ring
    have h5 : |β ^ 2 * logCovRd (mollTest t y) (mollDiff s t x)| ≤ (s - t) * (m₁ / (‖x - y‖ + t)) := by
      rw [abs_mul, abs_of_nonneg hβ]
      calc β ^ 2 * |logCovRd (mollTest t y) (mollDiff s t x)| ≤ β ^ 2 * (cMix d * (s - t) / (‖x - y‖ + t)) :=
            mul_le_mul_of_nonneg_left h3 hβ
        _ = _ := by rw [hm₁]; ring
    calc _ ≤ (s - t) * g t x + (s - t) * L + (s - t) * (m₁ / (‖x - y‖ + t)) := add_le_add (add_le_add h1 h4) h5
      _ = _ := by ring
  have hqb : |q| ≤ (s - t) * (g t y + L + m₁ / (‖x - y‖ + t)) := by
    rw [hq, aW_second_diff' hd2]
    have h1 := hw.diff t s y ht hts hst hs0 hy
    have h2 := abs_sphA_mollDiff_le hd ht hts hst y
    have h3 := abs_logCovRd_moll_mollDiff_le hd1 ht hts hst ht (by linarith) y x
    rw [norm_sub_rev y x] at h3
    have e1 : w s y - w t y - 2 * β ^ 2 * sphA (mollDiff s t y) + β ^ 2 * logCovRd (mollTest t x) (mollDiff s t y) =
        (w s y - w t y) + (-(2 * β ^ 2) * sphA (mollDiff s t y)) + β ^ 2 * logCovRd (mollTest t x) (mollDiff s t y) := by ring
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    have h4 : |(-(2 * β ^ 2)) * sphA (mollDiff s t y)| ≤ (s - t) * L := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * β ^ 2)]
      calc 2 * β ^ 2 * |sphA (mollDiff s t y)| ≤ 2 * β ^ 2 * (cPotDiff d * Gd d * (s - t)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [hL]; ring
    have h5 : |β ^ 2 * logCovRd (mollTest t x) (mollDiff s t y)| ≤ (s - t) * (m₁ / (‖x - y‖ + t)) := by
      rw [abs_mul, abs_of_nonneg hβ]
      calc β ^ 2 * |logCovRd (mollTest t x) (mollDiff s t y)| ≤ β ^ 2 * (cMix d * (s - t) / (‖x - y‖ + t)) :=
            mul_le_mul_of_nonneg_left h3 hβ
        _ = _ := by rw [hm₁]; ring
    calc _ ≤ (s - t) * g t y + (s - t) * L + (s - t) * (m₁ / (‖x - y‖ + t)) := add_le_add (add_le_add h1 h4) h5
      _ = _ := by ring
  have heb : |e| ≤ m₂ * (s - t) ^ 2 / (‖x - y‖ + t) ^ 2 := by
    rw [he, aW_mixed_diff hd2, abs_mul, abs_of_nonneg hβ]
    have h3 := abs_logCovRd_mollDiff_le hd1 ht hts hst x y
    calc β ^ 2 * |logCovRd (mollDiff s t x) (mollDiff s t y)| ≤ β ^ 2 * (cSec d * (s - t) ^ 2 / (‖x - y‖ + t) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hβ
      _ = _ := by rw [hm₂]; ring
  have hrR : ‖x - y‖ ≤ 2 * R₀ := by
    have := norm_sub_le x y
    linarith
  obtain ⟨hp1, hq1, he1, hmain⟩ := core_real_bound hu0 hr ht hut ht1 (hw.g_nonneg t x ht ht0 hx) (hw.g_nonneg t y ht ht0 hy)
    (hw.g_le t x ht ht0 hx hxN) (hw.g_le t y ht ht0 hy hyN) (hw.g_mul t x ht ht0 hx) (hw.g_mul t y ht ht0 hy) hL0 hm₁0 hm₂0 hrR hpb hqb heb
  -- the exponential identity
  have hid : Real.exp (aW w β s s x y) - Real.exp (aW w β s t x y) - Real.exp (aW w β t s x y) + Real.exp (aW w β t t x y) =
      Real.exp (aW w β t t x y) * (Real.exp (p + q + e) - Real.exp p - Real.exp q + 1) := by
    have e1 : aW w β s s x y = aW w β t t x y + (p + q + e) := by rw [hp, hq, he]; ring
    have e2 : aW w β s t x y = aW w β t t x y + p := by rw [hp]; ring
    have e3 : aW w β t s x y = aW w β t t x y + q := by rw [hq]; ring
    rw [e1, e2, e3, Real.exp_add (aW w β t t x y) (p + q + e), Real.exp_add (aW w β t t x y) p,
      Real.exp_add (aW w β t t x y) q]
    ring
  rw [hid, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h6 := exp_aW_self_le hd2 β hw hδ₀ ht ht0 hx hy hxN hyN hxy
  have h7 := abs_exp_second_diff_le p q e
  have h8 : Real.exp (|p| + |q| + |e|) ≤ Real.exp (2 * (M + L + m₁) + m₂) := Real.exp_le_exp.2 (by linarith)
  have hBx0 : 0 < B x := (Real.exp_pos _).trans_le (hw.exp_le t x ht ht0 hx hxN)
  have hBy0 : 0 < B y := (Real.exp_pos _).trans_le (hw.exp_le t y ht ht0 hy hyN)
  have hrp : 0 ≤ ‖x - y‖ ^ (-β ^ 2) := Real.rpow_nonneg hr.le _
  have hS0 : 0 ≤ (‖x - y‖ ^ 2)⁻¹ + gbar x ^ 2 + gbar y ^ 2 := by positivity
  have h9 : |Real.exp (p + q + e) - Real.exp p - Real.exp q + 1| ≤
      Real.exp (2 * (M + L + m₁) + m₂) * ((s - t) ^ 2 * (C₆ * ((‖x - y‖ ^ 2)⁻¹ + gbar x ^ 2 + gbar y ^ 2))) :=
    h7.trans (mul_le_mul h8 hmain (by positivity) (Real.exp_pos _).le)
  calc Real.exp (aW w β t t x y) * |Real.exp (p + q + e) - Real.exp p - Real.exp q + 1|
      ≤ (C₅ * (B x * B y * ‖x - y‖ ^ (-β ^ 2))) *
          (Real.exp (2 * (M + L + m₁) + m₂) * ((s - t) ^ 2 * (C₆ * ((‖x - y‖ ^ 2)⁻¹ + gbar x ^ 2 + gbar y ^ 2)))) :=
        mul_le_mul h6 h9 (abs_nonneg _) (by positivity)
    _ = _ := by
        unfold phiDom
        ring

end GMCTilings
