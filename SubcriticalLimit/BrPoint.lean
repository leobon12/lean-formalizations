import SubcriticalLimit.BrWitness

/-!
# The deterministic part of the proof of Proposition 4.2

A point with more than `(log N) ^ 4` counted times gives a witness at the grid point next to it, at the last counted time.
-/

open Finset Filter
open Real hiding exp

namespace SubcriticalLimit.Br

theorem exists_rpow_le {p : ℝ} (hp1 : p < 1) (hp0 : 0 < p) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → t ^ p ≤ ε * t + K := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (sub_pos.2 hp1)).eventually_ge_atTop (1 / ε))
  refine ⟨max T 1 ^ p, by positivity, fun t ht => ?_⟩
  rcases le_total (max T 1) t with h1 | h1
  · have h2 := hT t ((le_max_left _ _).trans h1)
    have ht1 : 0 < t := lt_of_lt_of_le (by positivity) h1
    have h3 : t ^ p * t ^ (1 - p) = t := by rw [← Real.rpow_add ht1]; simp
    have h4 : t ^ p * (1 / ε) ≤ t := (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3.le
    have h5 : t ^ p ≤ ε * t := by
      calc t ^ p = ε * (t ^ p * (1 / ε)) := by field_simp
        _ ≤ ε * t := mul_le_mul_of_nonneg_left h4 hε.le
    have : 0 ≤ max T 1 ^ p := by positivity
    linarith
  · have := Real.rpow_le_rpow ht h1 hp0.le
    have : 0 ≤ ε * t := by positivity
    linarith

theorem eventually_le_log (K : ℝ) : ∀ᶠ N : ℕ in atTop, K ≤ log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

/-- The error in (3.6) is `o(log N)` at a point which is counted at the last time. -/
theorem eventually_error_le {p a B : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ v : ℝ, |v| ≤ B * log N + |v| ^ p → |v| ^ p ≤ a / 2 * log N := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_rpow_le hp1 hp0 (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨K₂, hK₂, h2⟩ := exists_rpow_le hp1 hp0 (show 0 < a / (8 * B) by positivity)
  filter_upwards [eventually_le_log ((a / (8 * B) * (2 * K₁) + K₂) / (a / 4))] with N hN v hv
  rw [div_le_iff₀ (by positivity)] at hN
  have h3 := h1 |v| (abs_nonneg v)
  have h4 : |v| ≤ 2 * (B * log N) + 2 * K₁ := by linarith
  have h5 := h2 |v| (abs_nonneg v)
  have h6 : a / (8 * B) * |v| ≤ a / (8 * B) * (2 * (B * log N) + 2 * K₁) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : a / (8 * B) * (2 * (B * log N)) = a / 4 * log N := by field_simp; ring
  rw [mul_add, h7] at h6
  linarith

/-- Few counted times, if no grid point is a witness. `H` is the path at the point, `h` the path at the grid point next to it at level `n`. -/
theorem count_le_of_no_witness {q p a B : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ → ℝ, (∀ k ∈ Icc N (2 * N), a * log k ≤ q * k - H k) →
      (∀ n ∈ Icc N (2 * N), ∃ h : ℕ → ℝ, (∀ k ≤ n, |H k - h k| ≤ (q * n - h n) ^ p) ∧
        ¬ Witness q (a / 2) (B + a / 2) (log N ^ 4) N n h) →
      (#{k ∈ Icc N (2 * N) | q * k - H k ≤ B * log N} : ℝ) ≤ log N ^ 4 := by
  filter_upwards [eventually_error_le hp0 hp1 ha hB, eventually_ge_atTop 1] with N herr hN1 H hlow hgrid
  by_contra hcon
  rw [not_le] at hcon
  have hl0 : 0 ≤ log N := Real.log_natCast_nonneg N
  have hne : ({k ∈ Icc N (2 * N) | q * k - H k ≤ B * log N}).Nonempty := by
    rw [← card_pos]
    exact_mod_cast lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ log N ^ 4) hcon
  set F := {k ∈ Icc N (2 * N) | q * k - H k ≤ B * log N} with hF
  obtain ⟨hnI, hnB⟩ := mem_filter.1 (F.max'_mem hne)
  set n := F.max' hne
  obtain ⟨h, hh, hw⟩ := hgrid n hnI
  have hlogk : ∀ k ∈ Icc N n, a * log N ≤ q * k - H k := fun k hk => by
    rw [mem_Icc] at hk hnI
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hN1) (by exact_mod_cast hk.1)) ha.le)
      (hlow k (mem_Icc.2 ⟨hk.1, hk.2.trans hnI.2⟩))
  set v := q * n - h n with hv
  have hnn : n ∈ Icc N n := mem_Icc.2 ⟨(mem_Icc.1 hnI).1, le_rfl⟩
  have hvp : v ^ p ≤ |v| ^ p := (le_abs_self _).trans (Real.abs_rpow_le_abs_rpow v p)
  have hy0 : 0 ≤ q * n - H n := le_trans (by positivity) (hlogk n hnn)
  have hsmall : |v| ^ p ≤ a / 2 * log N := by
    refine herr v ?_
    have h1 := (hh n le_rfl).trans hvp
    have h2 : |v| ≤ |q * n - H n| + |H n - h n| := by
      have : v = (q * n - H n) + (H n - h n) := by rw [hv]; ring
      rw [this]; exact abs_add_le _ _
    rw [abs_of_nonneg hy0] at h2
    linarith
  have hclose : ∀ k ≤ n, |H k - h k| ≤ a / 2 * log N := fun k hk => ((hh k hk).trans hvp).trans hsmall
  refine hw ⟨fun k hk => ?_, ?_, hcon.le.trans ?_⟩
  · have h1 := (abs_le.1 (hclose k (mem_Icc.1 hk).2)).1
    have h2 := hlogk k hk
    linarith
  · have h1 := (abs_le.1 (hclose n le_rfl)).2
    linarith
  · have : F ⊆ {k ∈ Icc N n | q * k - h k ≤ (B + a / 2) * log N} := fun k hk => by
      have hkn : k ≤ n := F.le_max' k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
      refine mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 hk1).1, hkn⟩, ?_⟩
      have h1 := (abs_le.1 (hclose k hkn)).2
      linarith
    exact_mod_cast card_le_card this

/-- **(3.7) from (2.5) and (3.6)**, for one point: a grid value `v ≥ a₀ log n` and an error `v ^ p` leave `a log n`, if `a < a₀` and `n` is large. -/
theorem eventually_lower {p a a₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (haa : a < a₀) :
    ∀ᶠ n : ℕ in atTop, ∀ v y : ℝ, a₀ * log n ≤ v → |y - v| ≤ v ^ p → a * log n ≤ y := by
  have ha₀ : 0 < a₀ := ha.trans haa
  obtain ⟨K, hK, h1⟩ := exists_rpow_le hp1 hp0 (show 0 < (a₀ - a) / (2 * a₀) by have := sub_pos.2 haa; positivity)
  filter_upwards [eventually_le_log (K / ((a₀ - a) / 2))] with n hn v y hv hy
  rw [div_le_iff₀ (by linarith)] at hn
  have hl0 : 0 ≤ log n := Real.log_natCast_nonneg n
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  have h2 := h1 v hv0
  have h3 := (abs_le.1 hy).1
  have h4 : 0 ≤ 1 - (a₀ - a) / (2 * a₀) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have h5 := mul_le_mul_of_nonneg_left hv h4
  have h6 : (1 - (a₀ - a) / (2 * a₀)) * (a₀ * log n) = (a₀ - (a₀ - a) / 2) * log n := by field_simp
  rw [h6] at h5
  linarith

end SubcriticalLimit.Br
