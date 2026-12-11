import PositiveQMetric.S21.UnitRange

/-!
# SV-21.9: the dyadic unit bins as SV-21.18 data

The dyadic unit bins of `s21_visited_bin` — `n < ⌊B₀ log₂ ε⁻¹⌋₊ + 2` with
`q = 2^{-n} ≤ ε^{θ₀}` — form a family of `≤ C_B log ε⁻¹` bins with `0 < q ≤ 1`,
`q ≤ ε^{θ₀}`: the dyadic factor of `hbins`/`hq` of SV-21.18's data
(`s21B_transferCountData_of_steps_ae`), and `v₀/(log ε⁻¹)² ≤ 1` for small `ε` (`hv1`).
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric

/-- The dyadic unit bins at scale `ε`. -/
def s21DyadicBins (B₀ θ₀ ε : ℝ) : Finset ℕ :=
  (Finset.range (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2)).filter (fun n => (2 : ℝ)⁻¹ ^ n ≤ ε ^ θ₀)

/-- **The dyadic bin fields** (`hbins` with exponent `1`, `hq`). -/
theorem s21_dyadic_bin_fields {B₀ θ₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ εMax CB : ℝ, 0 < εMax ∧ 0 ≤ CB ∧ ∀ ε ∈ Ioo 0 εMax,
      ((s21DyadicBins B₀ θ₀ ε).card : ℝ) ≤ CB * (Real.log ε⁻¹) ^ (1 : ℕ) ∧
      ∀ n ∈ s21DyadicBins B₀ θ₀ ε, 0 < (2 : ℝ)⁻¹ ^ n ∧ (2 : ℝ)⁻¹ ^ n ≤ 1 ∧
        (2 : ℝ)⁻¹ ^ n ≤ ε ^ θ₀ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.exp (-1), B₀ / Real.log 2 + 2, Real.exp_pos _, by positivity, fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hL1 : 1 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv, le_neg]
    have := Real.log_lt_log hε0 hε.2
    rw [Real.log_exp] at this
    linarith
  refine ⟨?_, fun n hn => ?_⟩
  · have hcard : ((s21DyadicBins B₀ θ₀ ε).card : ℝ) ≤ ((⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    have hlogb : Real.logb 2 ε⁻¹ = Real.log ε⁻¹ / Real.log 2 := rfl
    have hfl : (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ : ℝ) ≤ B₀ * Real.logb 2 ε⁻¹ :=
      Nat.floor_le (mul_nonneg hB₀ (by rw [hlogb]; positivity))
    push_cast at hcard
    rw [pow_one]
    calc ((s21DyadicBins B₀ θ₀ ε).card : ℝ) ≤ B₀ * (Real.log ε⁻¹ / Real.log 2) + 2 := by
          rw [← hlogb]; linarith
      _ ≤ (B₀ / Real.log 2 + 2) * Real.log ε⁻¹ := by
          have : B₀ * (Real.log ε⁻¹ / Real.log 2) = B₀ / Real.log 2 * Real.log ε⁻¹ := by ring
          rw [this, add_mul]
          linarith
  · have hn' := (Finset.mem_filter.mp hn).2
    exact ⟨pow_pos (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num), hn'⟩

/-- The visited bin of `s21_visited_bin` is one of the dyadic bins. -/
theorem s21_visited_bin_mem {B₀ θ₀ ε : ℝ} {n : ℕ}
    (hn : n ∈ Finset.range (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2)) (hq : (2 : ℝ)⁻¹ ^ n ≤ ε ^ θ₀) :
    n ∈ s21DyadicBins B₀ θ₀ ε :=
  Finset.mem_filter.mpr ⟨hn, hq⟩

/-- `hv1`: `v₀/(log ε⁻¹)² ≤ 1` for small `ε`. -/
theorem s21_v_le_one {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ εMax : ℝ, 0 < εMax ∧ εMax ≤ 1 ∧ ∀ ε ∈ Ioo 0 εMax, v₀ / (Real.log ε⁻¹) ^ 2 ≤ 1 := by
  refine ⟨min 1 (Real.exp (-(v₀ + 1))), lt_min one_pos (Real.exp_pos _), min_le_left _ _,
    fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hlt : ε < Real.exp (-(v₀ + 1)) := hε.2.trans_le (min_le_right _ _)
  have hL : v₀ + 1 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv, le_neg]
    have := Real.log_lt_log hε0 hlt
    rw [Real.log_exp] at this
    linarith
  have hL1 : 1 ≤ Real.log ε⁻¹ := by linarith
  rw [div_le_one (by positivity)]
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_dyadic_bin_fields
#print axioms PositiveQMetric.s21_visited_bin_mem
#print axioms PositiveQMetric.s21_v_le_one

namespace PositiveQMetric

/-- **`hU` form of the label universe** of one radius class: the grid sites of mesh
`64^j/4` in `{ρ ≤ 4}` number `≤ 37^d ε^{-2d}` (`s21_label_universe_card`). -/
theorem s21_label_universe_hU {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {j : ℤ}
    (hj : j ∈ HigherDimLQGMetric.scaleWin ε 1) :
    ((((gridIndex d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image (gridPoint ((64 : ℝ) ^ j / 4))).card : ℕ)
      : ℝ) ≤ 37 ^ d * ε ^ (-2 * (d : ℝ)) := by
  have h := s21_label_universe_card (d := d) hε hε1 hj
  rw [show -2 * (d : ℝ) = -(2 * (d : ℝ)) by ring]
  exact le_trans (by exact_mod_cast Finset.card_image_le) h

end PositiveQMetric

#print axioms PositiveQMetric.s21_label_universe_hU

namespace PositiveQMetric

/-- **Monotonicity of S18's attachment input in the contact predicate**: a producer for
a larger contact class (e.g. a canonical-only one) gives the instance for the
competitor's good contacts. -/
theorem s21_attachment_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (A : Ω → ExtMetric (Space d)) (U : Set (Space d)) (s : Ω → ℝ)
    {Contact Contact' : Ω → Space d → Prop} (hsub : ∀ ω x, Contact ω x → Contact' ω x)
    (h : S18LocalCoreAttachmentInput P A U s Contact') :
    S18LocalCoreAttachmentInput P A U s Contact := by
  intro ζ hζ
  obtain ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hC, hc', hOcc, hV, hacc, hAtt⟩ :=
    h ζ hζ
  exact ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hC, hc', hOcc, hV,
    fun δ z m ω hO hA x hx hxz => hacc δ z m ω hO hA x (hsub ω x hx) hxz, hAtt⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_attachment_mono

namespace PositiveQMetric

/-- **The visited dyadic bin with the `v_ε` mass bound**: labels with unit ratios in
`[ε^{B₀}, ε^{θ₀}]` and unit mass `≥ T = c·S` (`c > 0`) have a dyadic bin
`n ∈ s21DyadicBins B₀ θ₀ ε` with `v₀ (log ε⁻¹)^{-2} ≤ N_n q_n`,
`v₀ = c/(2(B₀/log 2 + 2))`, for `ε ≤ e^{-1}`. -/
theorem s21_visited_bin_v {ι : Type*} (F : Finset ι) (sLoc : ι → ℝ) {S c ε B₀ θ₀ : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hB₀ : 0 ≤ B₀)
    (hθ₀ : 0 ≤ θ₀)
    (hrange : ∀ i ∈ F, ε ^ B₀ * S ≤ sLoc i ∧ sLoc i ≤ ε ^ θ₀ * S)
    (hmass : c * S ≤ ∑ i ∈ F, sLoc i) :
    ∃ n ∈ s21DyadicBins B₀ θ₀ ε,
      c / (2 * (B₀ / Real.log 2 + 2)) / (Real.log ε⁻¹) ^ 2 ≤
        ((F.filter (fun i => ⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊ = n)).card : ℝ) * (2 : ℝ)⁻¹ ^ n ∧
      ∀ i ∈ F, ⌈Real.logb 2 (sLoc i / S)⁻¹⌉₊ = n →
        (2 : ℝ)⁻¹ ^ n * S ≤ sLoc i ∧ sLoc i ≤ 2 * (2 : ℝ)⁻¹ ^ n * S := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt hεe (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this)
  have hL1 : 1 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv, le_neg]
    have := Real.log_le_log hε hεe
    rw [Real.log_exp] at this
    linarith
  obtain ⟨n, hn, h1, h2, h3, h4⟩ := s21_visited_bin F sLoc hS (by positivity : 0 < c * S) hε hε1
    hB₀ hθ₀ hrange hmass
  refine ⟨n, s21_visited_bin_mem hn h2, le_trans ?_ h3, h4⟩
  -- `c/(2(aL+2)) ≥ c/(2(a+2)L²)`
  set L := Real.log ε⁻¹ with hL
  set Nn := ((⌊B₀ * Real.logb 2 ε⁻¹⌋₊ + 2 : ℕ) : ℝ) with hNn
  have hlogb : Real.logb 2 ε⁻¹ = L / Real.log 2 := rfl
  have hNn_le : Nn ≤ (B₀ / Real.log 2 + 2) * L ^ 2 := by
    have hfl : (⌊B₀ * Real.logb 2 ε⁻¹⌋₊ : ℝ) ≤ B₀ * Real.logb 2 ε⁻¹ :=
      Nat.floor_le (mul_nonneg hB₀ (by rw [hlogb]; positivity))
    have hNn' : Nn ≤ B₀ / Real.log 2 * L + 2 := by
      have hb2 : B₀ * Real.logb 2 ε⁻¹ = B₀ / Real.log 2 * L := by rw [hlogb]; ring
      rw [hNn]; push_cast
      linarith
    have hLL : L ≤ L ^ 2 := by nlinarith
    have hB : 0 ≤ B₀ / Real.log 2 := by positivity
    nlinarith
  have hNn0 : 0 < Nn := by rw [hNn]; positivity
  rw [show c * S / (2 * S * Nn) = c / (2 * Nn) by field_simp]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : c * (2 * Nn) ≤ c * (2 * (B₀ / Real.log 2 + 2) * L ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hc.le; nlinarith
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_visited_bin_v

namespace PositiveQMetric

open Filter Topology

/-- **The `hout` count conjuncts on a visited bin**: for `v₀, θ₀ > 0` and `k`, for all small
`ε`, a bin with `v₀ (log ε⁻¹)^{-2} ≤ N q` and `q = 2^{-n} ≤ ε^{θ₀}` has `N ≥ 2k`. -/
theorem s21_bin_two_k {v₀ θ₀ : ℝ} (hv₀ : 0 < v₀) (hθ₀ : 0 < θ₀) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (N n : ℕ),
      v₀ / (Real.log ε⁻¹) ^ 2 ≤ (N : ℝ) * (2 : ℝ)⁻¹ ^ n → (2 : ℝ)⁻¹ ^ n ≤ ε ^ θ₀ → 2 * k ≤ N := by
  have h := s21_eventually_two_k_le k hv₀ hθ₀
  rw [Filter.Eventually, mem_nhdsWithin] at h
  obtain ⟨U, hU, h0U, hUsub⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  refine ⟨r, hr, fun ε hε hεr N n hv hq => ?_⟩
  have hεU : ε ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    exact hεr
  have h2k := hUsub ⟨hεU, hε⟩
  exact s21_visited_card_large hε hv hq h2k

end PositiveQMetric

#print axioms PositiveQMetric.s21_bin_two_k

namespace PositiveQMetric

/-- **Visited labels in the deterministic universe**: if the working predicate is supported on the
grid of mesh `64^j/4` in `‖·‖_∞ ≤ 4`, every working label `(j, z)` has `z` in the grid image whose
cardinality is bounded by `s21_label_universe_hU`. -/
theorem s21_labels_in_universe {d : ℕ} (Work : Space d → ℤ → Prop)
    (hW : ∀ z j, Work z j → z ∈ (gridIndex d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)))
    (F : Finset (ℤ × Space d)) (J : Set ℤ) (hF : ∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) :
    ∀ i ∈ F, i.2 ∈ (gridIndex d (⌈4 / ((64 : ℝ) ^ i.1 / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ i.1 / 4)) :=
  fun i hi => hW i.2 i.1 (hF i hi).2

end PositiveQMetric

#print axioms PositiveQMetric.s21_labels_in_universe
