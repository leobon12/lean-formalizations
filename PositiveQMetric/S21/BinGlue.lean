import PositiveQMetric.S21.UnitLowerAll
import PositiveQMetric.S21.BinFields

/-!
# SV-21.9: visited labels to a dyadic bin (radius `1`)

On the lower-range event of `s21_unit_lower_range_small`, labels `(j, z)` at window
levels (`ε² ≤ 64^j ≤ ε`) and sites of `K_{0,1}` whose units are at most `ε^{θ₀} s_1(0)`
and whose unit mass is `≥ c s_1(0)` lie in one dyadic bin of `s21DyadicBins` with
`v₀ (log ε⁻¹)^{-2} ≤ N q`.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **SV-21.9's visited bin from the events** (radius `1`). -/
theorem s21_visited_bin_of_events (p : Parameters) (hQ : 0 ≤ Q p) {ε θ₀ c : ℝ} (hε : 0 < ε)
    (hεe : ε ≤ Real.exp (-1)) (hθ₀ : 0 ≤ θ₀) (hc : 0 < c) {g : Distribution p.d}
    (hg : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 4 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    (F : Finset (ℤ × Space p.d)) (hj : ∀ i ∈ F, i.1 ∈ HigherDimLQGMetric.scaleWin ε 1)
    (hz : ∀ i ∈ F, cubicalRadius i.2 ≤ 4)
    (hup : ∀ i ∈ F, s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g)
    (hmass : c * s21Unit p 1 0 g ≤ ∑ i ∈ F, s21Unit p ((64 : ℝ) ^ i.1) i.2 g) :
    ∃ n ∈ s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε,
      c / (2 * ((2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) / Real.log 2 + 2)) /
          (Real.log ε⁻¹) ^ 2 ≤
        ((F.filter (fun i => ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
          s21Unit p 1 0 g)⁻¹⌉₊ = n)).card : ℝ) * (2 : ℝ)⁻¹ ^ n ∧
      ∀ i ∈ F, ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g / s21Unit p 1 0 g)⁻¹⌉₊ = n →
        (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g ≤ s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
        s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ 2 * (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hd0 : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _
  have hB₀ : 0 ≤ 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) := by positivity
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hrange : ∀ i ∈ F, ε ^ (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g ≤
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g := by
    intro i hi
    have hw := hj i hi
    have hlow : ε ^ 2 ≤ (64 : ℝ) ^ i.1 := by simpa using hw.1
    have hupp : (64 : ℝ) ^ i.1 ≤ ε * 1 := hw.2
    have hε1 : ε ≤ 1 := hεe.trans (by
      have := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this)
    exact ⟨s21_lower_ratio_of_event p hQ hε hg hlow (by linarith) (hz i hi), hup i hi⟩
  obtain ⟨n, hn, hv, hbin⟩ := s21_visited_bin_v F (fun i => s21Unit p ((64 : ℝ) ^ i.1) i.2 g) hS hc
    hε hεe hB₀ hθ₀ hrange hmass
  exact ⟨n, hn, hv, hbin⟩

/-- `s21_visited_bin_of_events` for label sites in `‖z‖_∞ ≤ B`. -/
theorem s21_visited_bin_of_events_B (p : Parameters) (hQ : 0 ≤ Q p) {ε θ₀ c B : ℝ} (hε : 0 < ε)
    (hεe : ε ≤ Real.exp (-1)) (hθ₀ : 0 ≤ θ₀) (hc : 0 < c) {g : Distribution p.d}
    (hg : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ B ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    (F : Finset (ℤ × Space p.d)) (hj : ∀ i ∈ F, i.1 ∈ HigherDimLQGMetric.scaleWin ε 1)
    (hz : ∀ i ∈ F, cubicalRadius i.2 ≤ B)
    (hup : ∀ i ∈ F, s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g)
    (hmass : c * s21Unit p 1 0 g ≤ ∑ i ∈ F, s21Unit p ((64 : ℝ) ^ i.1) i.2 g) :
    ∃ n ∈ s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε,
      c / (2 * ((2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) / Real.log 2 + 2)) /
          (Real.log ε⁻¹) ^ 2 ≤
        ((F.filter (fun i => ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
          s21Unit p 1 0 g)⁻¹⌉₊ = n)).card : ℝ) * (2 : ℝ)⁻¹ ^ n ∧
      ∀ i ∈ F, ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g / s21Unit p 1 0 g)⁻¹⌉₊ = n →
        (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g ≤ s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
        s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ 2 * (2 : ℝ)⁻¹ ^ n * s21Unit p 1 0 g := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hd0 : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _
  have hB₀ : 0 ≤ 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) := by positivity
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hrange : ∀ i ∈ F, ε ^ (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g ≤
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g := by
    intro i hi
    have hw := hj i hi
    have hlow : ε ^ 2 ≤ (64 : ℝ) ^ i.1 := by simpa using hw.1
    have hupp : (64 : ℝ) ^ i.1 ≤ ε * 1 := hw.2
    have hε1 : ε ≤ 1 := hεe.trans (by
      have := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this)
    exact ⟨s21_lower_ratio_of_event_B p hQ hε hg hlow (by linarith) (hz i hi), hup i hi⟩
  obtain ⟨n, hn, hv, hbin⟩ := s21_visited_bin_v F (fun i => s21Unit p ((64 : ℝ) ^ i.1) i.2 g) hS hc
    hε hεe hB₀ hθ₀ hrange hmass
  exact ⟨n, hn, hv, hbin⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_visited_bin_of_events
#print axioms PositiveQMetric.s21_visited_bin_of_events_B
