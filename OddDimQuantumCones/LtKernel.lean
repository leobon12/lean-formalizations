import OddDimQuantumCones.LtTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The two kernel estimates for the noise part

For a chain `g` with `g i 0 = 0` for `i < p`, put `G x = g 0 (x⁺)` and `comb j r s = ∑_i (-1)^{j-i} (j choose i) G (i r - s)`.
* `p = l + 1`, `g (l+1) 0 ≠ 0`: `∫_0^∞ comb (l+2) r s ^ 2 ds ≥ c r^{2l+3}` for small `r > 0`.
* `p = m`: `∫_0^∞ comb m r s ^ 2 ds ≤ C r^{2m+1}` for `0 < r < 1`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace OddDimQuantumCones.Lt

/-- The coefficient of the `i`-th value in the `j`-th difference. -/
def co (j i : ℕ) : ℝ := (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ)

/-- The kernel of the `j`-th difference with step `r` at `0`. -/
def comb (f : ℝ → ℝ) (j : ℕ) (r s : ℝ) : ℝ := ∑ i ∈ Finset.range (j + 1), co j i * f (max (i * r - s) 0)

lemma continuous_comb {f : ℝ → ℝ} (hf : Continuous f) (j : ℕ) (r : ℝ) : Continuous (comb f j r) := by
  unfold comb
  fun_prop

lemma integral_comb_sq {f : ℝ → ℝ} (h0 : f 0 = 0) (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ s in Ioi (0 : ℝ), comb f j r s ^ 2 = ∫ s in (0 : ℝ)..(j * r), comb f j r s ^ 2 := by
  rw [intervalIntegral.integral_of_le (by positivity)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun s hs => hs.1) fun s hs => ?_
  have hs' : j * r < s := by
    by_contra h
    exact hs.2 ⟨hs.1, not_lt.1 h⟩
  have : comb f j r s = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have h1 : (i : ℝ) * r ≤ j * r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range_succ_iff.1 hi) hr
    rw [max_eq_right (by linarith), h0, mul_zero]
  rw [this]
  norm_num

/-- On the last interval only the last value counts. -/
lemma comb_last {f : ℝ → ℝ} (h0 : f 0 = 0) (j : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hs : j * r ≤ s) (hs' : s ≤ (j + 1) * r) :
    comb f (j + 1) r s = f ((j + 1) * r - s) := by
  unfold comb
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp only [co, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul, Nat.cast_add]
    rw [max_eq_left (by linarith)]
  · intro i hi
    have h1 : (i : ℝ) * r ≤ j * r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range_succ_iff.1 hi) hr
    rw [max_eq_right (by linarith), h0, mul_zero]

theorem IsChain.comb_lower {g : ℕ → ℝ → ℝ} (hg : IsChain g) {l : ℕ} (h0 : ∀ i < l + 1, g i 0 = 0)
    (hne : g (l + 1) 0 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ (2 * l + 3) ≤ ∫ s in Ioi (0 : ℝ), comb (g 0) (l + 2) r s ^ 2 := by
  set a := g (l + 1) 0 with ha
  have ha2 : 0 < a ^ 2 := by positivity
  set K : ℝ := a ^ 2 / 2 / (l + 1).factorial with hK
  have hKpos : 0 < K := by positivity
  -- near `0` the function `a * g (l+1)` is at least `a^2 / 2`
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), a ^ 2 / 2 < a * g (l + 1) t := by
    have h : a ^ 2 / 2 < a * g (l + 1) 0 := by rw [← ha]; nlinarith
    exact ((hg.continuous (l + 1)).const_mul a).continuousAt.eventually_const_lt h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨K ^ 2 / a ^ 2 / (2 * l + 3), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hr0 : 0 < r := hr.1
  have hlow : ∀ t ∈ Icc 0 r, K ^ 2 / a ^ 2 * t ^ (2 * l + 2) ≤ g 0 t ^ 2 := by
    intro t ht
    have h := (hg.const_mul a).lower (p := l + 1) (C := a ^ 2 / 2) (δ := r)
      (fun i hi => by simp [h0 i hi])
      (fun s hs => (hball (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith [hs.2, hr.2])).le)
      t ht
    have h1 : K * t ^ (l + 1) ≤ a * g 0 t := by
      calc _ = a ^ 2 / 2 * (t ^ (l + 1) / (l + 1).factorial) := by rw [hK]; ring
        _ ≤ _ := h
    have h2 : (K * t ^ (l + 1)) ^ 2 ≤ (a * g 0 t) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hKpos.le (pow_nonneg ht.1 _)) h1 2
    rw [div_mul_eq_mul_div, div_le_iff₀ ha2]
    calc _ = (K * t ^ (l + 1)) ^ 2 := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have hc : Continuous fun s => comb (g 0) (l + 2) r s ^ 2 := (continuous_comb (hg.continuous 0) _ _).pow 2
  rw [integral_comb_sq (h0 0 (Nat.succ_pos l)) _ hr0.le]
  have hcast : ((l + 2 : ℕ) : ℝ) * r = ((l + 1 : ℕ) + 1) * r := by push_cast; ring
  rw [hcast]
  have h1 : ∫ s in ((l + 1 : ℕ) * r)..(((l + 1 : ℕ) + 1) * r), comb (g 0) (l + 2) r s ^ 2 ≤
      ∫ s in (0 : ℝ)..(((l + 1 : ℕ) + 1) * r), comb (g 0) (l + 2) r s ^ 2 := by
    refine intervalIntegral.integral_mono_interval (by positivity) (by nlinarith) le_rfl
      (Eventually.of_forall fun s => sq_nonneg _) (hc.intervalIntegrable _ _)
  have h2 : ∫ s in ((l + 1 : ℕ) * r)..(((l + 1 : ℕ) + 1) * r), comb (g 0) (l + 2) r s ^ 2 =
      ∫ t in (0 : ℝ)..r, g 0 t ^ 2 := by
    have h3 : ∫ s in ((l + 1 : ℕ) * r)..(((l + 1 : ℕ) + 1) * r), comb (g 0) (l + 2) r s ^ 2 =
        ∫ s in ((l + 1 : ℕ) * r)..(((l + 1 : ℕ) + 1) * r), g 0 (((l + 1 : ℕ) + 1) * r - s) ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (by nlinarith)] at hs
      rw [comb_last (h0 0 (Nat.succ_pos l)) (l + 1) hr0.le hs.1 hs.2]
    rw [h3, intervalIntegral.integral_comp_sub_left (fun s => g 0 s ^ 2)]
    congr 1 <;> ring
  refine le_trans ?_ h1
  rw [h2]
  calc K ^ 2 / a ^ 2 / (2 * l + 3) * r ^ (2 * l + 3) = ∫ t in (0 : ℝ)..r, K ^ 2 / a ^ 2 * t ^ (2 * l + 2) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
        push_cast
        have : (2 * (l : ℝ) + 2 + 1) = 2 * l + 3 := by ring
        rw [this]
        ring
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hr0.le ?_ ?_ hlow
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        · exact ((hg.continuous 0).pow 2).intervalIntegrable _ _

theorem IsChain.comb_upper {g : ℕ → ℝ → ℝ} (hg : IsChain g) {m : ℕ} (hm : 1 ≤ m) (h0 : ∀ i < m, g i 0 = 0) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ s in Ioi (0 : ℝ), comb (g 0) m r s ^ 2 ≤ C * r ^ (2 * m + 1) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := m)).exists_bound_of_continuousOn (hg.continuous m).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, Nat.cast_nonneg m⟩)
  set S : ℝ := ∑ i ∈ Finset.range (m + 1), |co m i| * (M * ((m : ℝ) ^ m / m.factorial)) with hS
  refine ⟨S ^ 2 * m, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  have hr0 : 0 < r := hr.1
  have hmr : (m : ℝ) * r ≤ m := by nlinarith [hr.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [integral_comb_sq (h0 0 hm) _ hr0.le]
  have hb : ∀ s ∈ Icc (0 : ℝ) (m * r), comb (g 0) m r s ^ 2 ≤ (S * r ^ m) ^ 2 := by
    intro s hs
    have h : |comb (g 0) m r s| ≤ S * r ^ m := by
      unfold comb
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hi' : (i : ℝ) * r ≤ m * r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range_succ_iff.1 hi) hr0.le
      have hx : max (i * r - s) 0 ≤ m * r := max_le (by linarith [hs.1]) (by positivity)
      have hu := hg.upper (δ := m) h0 hM (max (i * r - s) 0) ⟨le_max_right _ _, hx.trans hmr⟩
      refine hu.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hM0
      rw [div_mul_eq_mul_div, ← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hx m) (by positivity)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hc : Continuous fun s => comb (g 0) m r s ^ 2 := (continuous_comb (hg.continuous 0) _ _).pow 2
  calc _ ≤ ∫ _ in (0 : ℝ)..(m * r), (S * r ^ m) ^ 2 :=
        intervalIntegral.integral_mono_on (by positivity) (hc.intervalIntegrable _ _)
          intervalIntegrable_const hb
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end OddDimQuantumCones.Lt
