import ConformalDimension.BallMass.GridBound
import HigherDimLQGMetric.Sharp.W3Multiscale

/-!
# Chaining: the `D`-distance across a Euclidean ball versus its mass (packet PC3; blueprint C §C.6.2.3)

Deterministic. Let `D` be a length metric and `µ` a locally finite measure with `GridBound D µ R ϑ η C m₁`.

* `seg_dist_le` (one segment): if `‖b − a‖ ≤ 8 · 2^{-m}`, `m ≥ m₁`, `‖a‖ + ‖b − a‖ ≤ R` and the ball
  `B(a, ‖b − a‖ + 3 · 2^{-m})` lies in a set `𝓑` of finite mass, then
  `D(a, b) ≤ 2055 C µ(𝓑)^ϑ 2^{-mη}/(1 − 2^{-η})`. Proof: HigherDimLQGMetric's multiscale chaining lemma
  `internalDiam_le_of_multiscale` with `K = [a, b]`, `U = B(a, ‖b − a‖ + 3 · 2^{-m})`, scales `ρ_n = 2^{-(m+n)}`,
  grids `G_n` = the `1024 · 2^n + 1` equally spaced samples of `[a, b]` rounded to the level-`(m+n)` grid (so
  `#G_0 ≤ 1025`), budgets `β_n = C µ(𝓑)^ϑ 2^{-(m+n)η}` (every mass ball `B(w, ρ_n)` lies in `U ⊆ 𝓑`).
* `dist_le_of_gridBound` (the cone, blueprint "interpolation"): for `‖c‖ + 2 ≤ R`, `0 < ρ ≤ min(1, 8 · 2^{-m₁})` and
  `x ∈ B(c, ρ)`: `D(c, x) ≤ 2055 C µ(B(c, ρ))^ϑ/(1 − 2^{-η})²`. Proof: `y_j = x + 2^{-j}(c − x)` (`y_0 = c`, `y_j → x`);
  `B(y_j, 2^{-j}ρ) ⊆ B(c, ρ)` by convexity; with `m₀` such that `ρ/16 ≤ 2^{-m₀} < ρ/8`, the segment `[y_j, y_{j+1}]` has
  length `2^{-j-1}‖c − x‖ ≤ 8 · 2^{-(m₀+j)}` and `seg_dist_le` at level `m₀ + j` bounds `D(y_j, y_{j+1})` by
  `2055 C µ(B(c,ρ))^ϑ 2^{-jη}/(1 − 2^{-η})`; sum the geometric series, telescope, and pass to the limit (`D` is
  continuous).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace ConformalDimension.BallMass

variable {d : ℕ}

theorem two_rpow_neg_lt_one {η : ℝ} (hη : 0 < η) : (2 : ℝ) ^ (-η) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hη)

/-- **One segment** (see the module docstring). -/
theorem seg_dist_le (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) {μ : Measure (Rd d)}
    {R ϑ η C : ℝ} {m₁ : ℕ} (hϑ : 0 < ϑ) (hη : 0 < η) (hC : 0 ≤ C) (hG : GridBound D μ R ϑ η C m₁)
    {𝓑 : Set (Rd d)} (h𝓑 : μ 𝓑 ≠ ⊤) {a b : Rd d} {m : ℕ} (hm : m₁ ≤ m)
    (hab : ‖b - a‖ ≤ 8 * sc m) (hR : ‖a‖ + ‖b - a‖ ≤ R)
    (hU : ball a (‖b - a‖ + 3 * sc m) ⊆ 𝓑) :
    D.1 (a, b) ≤ 2055 * (C * (μ 𝓑).toReal ^ ϑ * sc m ^ η / (1 - (2 : ℝ) ^ (-η))) := by
  have : NeZero d := ⟨by omega⟩
  set M : ℝ := (μ 𝓑).toReal with hM
  set g : ℝ := (2 : ℝ) ^ (-η) with hg
  have hg0 : 0 ≤ g := (Real.rpow_pos_of_pos two_pos _).le
  have hg1 : g < 1 := two_rpow_neg_lt_one hη
  set ρ : ℕ → ℝ := fun n => sc (m + n) with hρdef
  have hρ0 : 0 < ρ 0 := sc_pos _
  have hρ : ∀ n, ρ n = ρ 0 / 2 ^ n := fun n => by simp only [hρdef, sc_add, pow_zero, div_one]
  set G : ℕ → Finset (Rd d) := fun n => segGrid d R (m + n) a b (1024 * 2 ^ n) with hGdef
  have hGK : ∀ n, ∀ z ∈ seg a b, ∃ w ∈ G n, ‖z - w‖ ≤ ρ n / 64 := by
    intro n z hz
    obtain ⟨w, hw, hzw⟩ := exists_segGrid_near (m + n) hR (show 0 < 1024 * 2 ^ n by positivity) hz
    refine ⟨w, hw, hzw.trans ?_⟩
    have hNn : (((1024 * 2 ^ n : ℕ)) : ℝ) = 1024 * 2 ^ n := by push_cast; ring
    rw [hNn]
    simp only [hρdef, sc_add]
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have h1 : ‖b - a‖ / (1024 * 2 ^ n) ≤ sc m / 2 ^ n / 128 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have e : sc m / 2 ^ n * (1024 * 2 ^ n) = 1024 * sc m := by field_simp
      rw [e]
      linarith
    linarith
  have hGU : ∀ n, ∀ w ∈ G n, closedBall w (2 * ρ n) ⊆ ball a (‖b - a‖ + 3 * sc m) := by
    intro n w hw y hy
    have h1 := norm_sub_of_mem_segGrid hR hw
    have h2 : ‖y - w‖ ≤ 2 * sc (m + n) := by rw [← dist_eq_norm]; exact hy
    have h3 : sc (m + n) ≤ sc m := sc_anti (Nat.le_add_right m n)
    have h4 := sc_pos (m + n)
    rw [mem_ball, dist_eq_norm]
    calc ‖y - a‖ ≤ ‖y - w‖ + ‖w - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ‖b - a‖ + 3 * sc m := by linarith
  set β : ℕ → ℝ := fun n => C * M ^ ϑ * ρ n ^ η with hβdef
  have hβeq : ∀ n, β n = C * M ^ ϑ * sc m ^ η * g ^ n := by
    intro n
    simp only [hβdef, hρdef, sc_add_rpow, hg]
    ring
  have hβ0 : ∀ n, 0 ≤ β n := fun n => by
    rw [hβeq]
    have := sc_pos m
    positivity
  have hβs : Summable β := by
    rw [show β = fun n => C * M ^ ϑ * sc m ^ η * g ^ n from funext hβeq]
    exact (summable_geometric_of_lt_one hg0 hg1).mul_left _
  have hβt : ∑' n, β n = C * M ^ ϑ * sc m ^ η / (1 - g) := by
    simp only [hβeq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hg0 hg1, div_eq_mul_inv]
  have hcost : ∀ n, ∀ w ∈ G n, C * (μ (ball w (sc (m + n)))).toReal ^ ϑ * sc (m + n) ^ η ≤ β n := by
    intro n w hw
    have hball : ball w (sc (m + n)) ⊆ 𝓑 := fun y hy =>
      hU (hGU n w hw (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (show sc (m + n) ≤ 2 * ρ n by
          simp only [hρdef]; linarith [sc_pos (m + n)])) hy))
    have hmono : (μ (ball w (sc (m + n)))).toReal ≤ M := ENNReal.toReal_mono h𝓑 (measure_mono hball)
    have := Real.rpow_le_rpow ENNReal.toReal_nonneg hmono hϑ.le
    simp only [hβdef, hρdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC) (Real.rpow_nonneg (sc_pos _).le _)
  have hmem : ∀ n, ∀ w ∈ G n, w ∈ bmGrid d R (m + n) := fun n w hw =>
    segGrid_subset_bmGrid hR _ hw
  have hcross : ∀ n, ∀ w ∈ G n, setDistIn D (ann w (ρ n / 16) (2 * ρ n)) (Metric.sphere w (ρ n / 8))
      (Metric.sphere w (ρ n)) ≤ ENNReal.ofReal (β n) := fun n w hw =>
    ((hG (m + n) (by omega) w (hmem n w hw)).1).trans (ENNReal.ofReal_le_ofReal (hcost n w hw))
  have haround : ∀ n, ∀ w ∈ G n, aroundDist D w (3 * ρ n / 16) (3 * ρ n / 8) ≤ ENNReal.ofReal (β n) :=
    fun n w hw =>
    ((hG (m + n) (by omega) w (hmem n w hw)).2).trans (ENNReal.ofReal_le_ofReal (hcost n w hw))
  have key := internalDiam_le_of_multiscale hd D hL isOpen_ball (isCompact_seg a b) (isConnected_seg a b) ρ hρ0
    hρ G hGK hGU β hβ0 hβs hcross haround
  have h1 : D.internal (ball a (‖b - a‖ + 3 * sc m)) a b ≤
      ⨆ y ∈ seg a b, D.internal (ball a (‖b - a‖ + 3 * sc m)) a y :=
    le_iSup₂ (f := fun y (_ : y ∈ seg a b) => D.internal (ball a (‖b - a‖ + 3 * sc m)) a y) b
      (right_mem_seg a b)
  have h2 : (⨆ y ∈ seg a b, D.internal (ball a (‖b - a‖ + 3 * sc m)) a y) ≤
      ⨆ x ∈ seg a b, ⨆ y ∈ seg a b, D.internal (ball a (‖b - a‖ + 3 * sc m)) x y :=
    le_iSup₂ (f := fun x (_ : x ∈ seg a b) => ⨆ y ∈ seg a b, D.internal (ball a (‖b - a‖ + 3 * sc m)) x y) a
      (left_mem_seg a b)
  have hab' := (D.ofReal_le_internal _ a b).trans ((h1.trans h2).trans key)
  have hcard : ((G 0).card : ℝ) ≤ 1025 := by
    have h0 : (G 0).card ≤ 1024 * 2 ^ 0 + 1 := card_segGrid_le (d := d) R (m + 0) a b (1024 * 2 ^ 0)
    have h1 : (G 0).card ≤ 1025 := by norm_num at h0; exact h0
    exact_mod_cast h1
  have hsum0 : 0 ≤ ∑' n, β n := tsum_nonneg hβ0
  have hfin : (5 + 2 * ((G 0).card : ℝ)) * ∑' n, β n ≤ 2055 * ∑' n, β n :=
    mul_le_mul_of_nonneg_right (by linarith) hsum0
  have hRHS : 0 ≤ (5 + 2 * ((G 0).card : ℝ)) * ∑' n, β n :=
    mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) (G 0).card; linarith) hsum0
  have hab'' := (ENNReal.ofReal_le_ofReal_iff hRHS).1 hab'
  rw [← hβt]
  exact hab''.trans hfin

/-- **The cone** (blueprint C §C.6.2.3, Euclidean balls; see the module docstring): under `GridBound`, for
`‖c‖ + 2 ≤ R`, `0 < ρ ≤ min(1, 8 · 2^{-m₁})` and `x ∈ B(c, ρ)`, `D(c, x) ≤ 2055 C µ(B(c,ρ))^ϑ/(1 − 2^{-η})²`. -/
theorem dist_le_of_gridBound (hd : 2 ≤ d) {D : ContMetric d} (hL : D.IsLength) {μ : Measure (Rd d)}
    [IsLocallyFiniteMeasure μ] {R ϑ η C : ℝ} {m₁ : ℕ} (hϑ : 0 < ϑ) (hη : 0 < η) (hC : 0 ≤ C)
    (hG : GridBound D μ R ϑ η C m₁) {c : Rd d} (hc : ‖c‖ + 2 ≤ R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρm : ρ ≤ 8 * sc m₁) {x : Rd d} (hx : x ∈ ball c ρ) :
    D.1 (c, x) ≤ 2055 * C * (μ (ball c ρ)).toReal ^ ϑ / (1 - (2 : ℝ) ^ (-η)) ^ 2 := by
  set g : ℝ := (2 : ℝ) ^ (-η) with hg
  have hg0 : 0 ≤ g := (Real.rpow_pos_of_pos two_pos _).le
  have hg1 : g < 1 := two_rpow_neg_lt_one hη
  have h1g : 0 < 1 - g := by linarith
  have h𝓑 : μ (ball c ρ) ≠ ⊤ := measure_ball_lt_top.ne
  set M : ℝ := (μ (ball c ρ)).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨m₀, hm₀1, hm₀2⟩ := exists_sc_near hρ (by linarith)
  have hm₁ : m₁ ≤ m₀ := by
    by_contra hlt
    have := sc_strictAnti (not_le.1 hlt)
    linarith
  have hcx : ‖c - x‖ < ρ := by
    rw [mem_ball, dist_eq_norm] at hx
    rwa [norm_sub_rev]
  set y : ℕ → Rd d := fun j => x + ((2 : ℝ)⁻¹) ^ j • (c - x) with hy
  have hlam : ∀ j : ℕ, 0 < ((2 : ℝ)⁻¹) ^ j ∧ ((2 : ℝ)⁻¹) ^ j ≤ 1 := fun j =>
    ⟨by positivity, pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)⟩
  have hstep : ∀ j, ‖y (j + 1) - y j‖ = ((2 : ℝ)⁻¹) ^ (j + 1) * ‖c - x‖ := by
    intro j
    have e : y (j + 1) - y j = (-((2 : ℝ)⁻¹) ^ (j + 1)) • (c - x) := by
      simp only [hy]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      rw [pow_succ]
      ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hyc : ∀ j, y j - c = (1 - ((2 : ℝ)⁻¹) ^ j) • (x - c) := by
    intro j
    simp only [hy]
    module
  have hycn : ∀ j, ‖y j - c‖ = (1 - ((2 : ℝ)⁻¹) ^ j) * ‖c - x‖ := by
    intro j
    rw [hyc, norm_smul, Real.norm_of_nonneg (by linarith [(hlam j).2]), norm_sub_rev]
  have hcone : ∀ j, ball (y j) (((2 : ℝ)⁻¹) ^ j * ρ) ⊆ ball c ρ := by
    intro j v hv
    rw [mem_ball, dist_eq_norm] at hv ⊢
    have hl := hlam j
    have e : v - c = (v - y j) + (y j - c) := by abel
    have h1 : (1 - ((2 : ℝ)⁻¹) ^ j) * ‖c - x‖ ≤ (1 - ((2 : ℝ)⁻¹) ^ j) * ρ :=
      mul_le_mul_of_nonneg_left hcx.le (by linarith)
    rw [e]
    calc ‖(v - y j) + (y j - c)‖ ≤ ‖v - y j‖ + ‖y j - c‖ := norm_add_le _ _
      _ < ((2 : ℝ)⁻¹) ^ j * ρ + (1 - ((2 : ℝ)⁻¹) ^ j) * ρ := by rw [hycn]; linarith
      _ = ρ := by ring
  have hsc : ∀ j, sc (m₀ + j) = sc m₀ * ((2 : ℝ)⁻¹) ^ j := by
    intro j
    rw [sc_add, div_eq_mul_inv, inv_pow]
  have hK : ∀ j : ℕ, 0 ≤ 2055 * C * M ^ ϑ / (1 - g) * g ^ j := fun j =>
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg hM0 _)) h1g.le)
      (pow_nonneg hg0 _)
  have hseg : ∀ j, D.1 (y j, y (j + 1)) ≤ 2055 * C * M ^ ϑ / (1 - g) * g ^ j := by
    intro j
    have hlamj := hlam j
    have hscm := sc_pos m₀
    have hab : ‖y (j + 1) - y j‖ ≤ 8 * sc (m₀ + j) := by
      rw [hstep, hsc, pow_succ]
      have h1 : ‖c - x‖ * 2⁻¹ ≤ 8 * sc m₀ := by linarith
      nlinarith
    have hR' : ‖y j‖ + ‖y (j + 1) - y j‖ ≤ R := by
      have h1 : ‖y j - c‖ ≤ ‖c - x‖ := by
        rw [hycn]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have h2 : ‖y j‖ ≤ ‖c‖ + ‖y j - c‖ := by
        calc ‖y j‖ = ‖c + (y j - c)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h3 : ‖y (j + 1) - y j‖ ≤ ‖c - x‖ := by
        rw [hstep]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1))
      linarith
    have hU : ball (y j) (‖y (j + 1) - y j‖ + 3 * sc (m₀ + j)) ⊆ ball c ρ := by
      refine (ball_subset_ball ?_).trans (hcone j)
      rw [hstep, hsc, pow_succ]
      nlinarith
    have h := seg_dist_le hd hL hϑ hη hC hG h𝓑 (by omega : m₁ ≤ m₀ + j) hab hR' hU
    refine h.trans ?_
    rw [sc_add_rpow, ← hg, ← hM]
    have hsc1 : sc m₀ ^ η ≤ 1 := Real.rpow_le_one (sc_pos _).le (sc_le_one _) hη.le
    calc 2055 * (C * M ^ ϑ * (sc m₀ ^ η * g ^ j) / (1 - g))
        = (2055 * C * M ^ ϑ / (1 - g) * g ^ j) * sc m₀ ^ η := by ring
      _ ≤ (2055 * C * M ^ ϑ / (1 - g) * g ^ j) * 1 := mul_le_mul_of_nonneg_left hsc1 (hK j)
      _ = _ := mul_one _
  have htel : ∀ J : ℕ, D.1 (y 0, y J) ≤ ∑ j ∈ Finset.range J, 2055 * C * M ^ ϑ / (1 - g) * g ^ j := by
    intro J
    induction J with
    | zero => simp [D.apply_self]
    | succ J ih =>
      rw [Finset.sum_range_succ]
      exact (D.apply_triangle (y 0) (y J) (y (J + 1))).trans (add_le_add ih (hseg J))
  have hgeo : ∀ J : ℕ, ∑ j ∈ Finset.range J, 2055 * C * M ^ ϑ / (1 - g) * g ^ j ≤
      2055 * C * M ^ ϑ / (1 - g) ^ 2 := by
    intro J
    rw [← Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range J, g ^ j ≤ (1 - g)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hg0 hg1]
      exact (summable_geometric_of_lt_one hg0 hg1).sum_le_tsum _ (fun j _ => pow_nonneg hg0 j)
    have h2 : 0 ≤ 2055 * C * M ^ ϑ / (1 - g) := by simpa using hK 0
    calc 2055 * C * M ^ ϑ / (1 - g) * ∑ j ∈ Finset.range J, g ^ j ≤ 2055 * C * M ^ ϑ / (1 - g) * (1 - g)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = 2055 * C * M ^ ϑ / (1 - g) ^ 2 := by field_simp
  have hy0 : y 0 = c := by simp [hy]
  have hylim : Tendsto y atTop (𝓝 x) := by
    have h1 : Tendsto (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 := (h1.smul_const (c - x)).const_add x
    simpa [hy] using h2
  have hlim : Tendsto (fun J => D.1 (y 0, y J)) atTop (𝓝 (D.1 (c, x))) := by
    have := (D.continuous_apply.tendsto (c, x)).comp (tendsto_const_nhds.prodMk_nhds hylim)
    simp only [hy0]
    exact this
  exact le_of_tendsto' hlim fun J => (htel J).trans (hgeo J)

end ConformalDimension.BallMass
