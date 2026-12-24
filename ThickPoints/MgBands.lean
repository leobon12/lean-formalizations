import ThickPoints.SkelRT7
import ThickPoints.MeField
import ThickPoints.StatementCheckField
import ThickPoints.StatementCheckCont
import PositiveQMetric.Interfaces.I02FieldError
import PositiveQMetric.Field.Source
import Mathlib

/-!
# Step H11: Lemma 2.2 for the smooth compactly supported kernels

`main_H11 : StH11`. The field is the pinned field of `PositiveQMetric.exists_source_field`; for one radial density `ρ'` and `ε = 2^{-n}` the comparison with `H_n` is
`PositiveQMetric.Interfaces.i02_field_error` and Borel–Cantelli (`ae_eventually_bands`); every other density, scale and nearby point by `Me.ae_close` (step H11a).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open ThickPoints.RT7
open scoped NNReal ENNReal

namespace ThickPoints.Mg

variable {d : ℕ}

theorem dyadicScale_nat (n : ℕ) : (dyadicScale (n : ℝ≥0)).1 = (2 : ℝ)⁻¹ ^ n := by
  change (2 : ℝ) ^ (-(((n : ℝ≥0) : ℝ))) = _
  rw [NNReal.coe_natCast, Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]

/-- The tail `K₀ e^{l(n+1)} e^{-c s²}` at `s = A √(n+1)` is summable for a large `A`. -/
theorem exists_summable_tail (K₀ l : ℝ) (hl : 0 ≤ l) {c : ℝ} (hc : 0 < c) : ∃ A : ℝ, 0 ≤ A ∧
    ∑' n : ℕ, ENNReal.ofReal (K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * (A * √((n : ℝ) + 1)) ^ 2)) ≠ ∞ := by
  refine ⟨√((l + 1) / c), Real.sqrt_nonneg _, Summable.tsum_ofReal_ne_top ?_⟩
  have h1 : Summable fun n : ℕ => K₀ * (Real.exp (-1) * Real.exp (-1) ^ n) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; norm_num)).mul_left _).mul_left _
  refine h1.congr fun n => ?_
  have h2 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h2, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Two-sided tails give an almost sure bound `D √(n+1)` for all large `n`, uniformly on the box. -/
theorem ae_eventually_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Set (Space d)} {f : ℕ → Space d → Ω → ℝ} {B K₀ l c : ℝ} (hl : 0 ≤ l) (hc : 0 < c)
    (h : ∀ (n : ℕ) (s : ℝ), 0 ≤ s → P {ω | ∃ z ∈ S, B * √((n : ℝ) + 1) + 5 * s < |f n z ω|} ≤ ENNReal.ofReal (K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * s ^ 2))) :
    ∃ D : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ S, |f n z ω| ≤ D * √((n : ℝ) + 1) := by
  obtain ⟨A, hA, hsum⟩ := exists_summable_tail K₀ l hl hc
  refine ⟨B + 5 * A, ?_⟩
  have h1 := ae_eventually_notMem (μ := P) (s := fun n : ℕ => {ω | ∃ z ∈ S, B * √((n : ℝ) + 1) + 5 * (A * √((n : ℝ) + 1)) < |f n z ω|})
    (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun n => h n _ (by positivity)))
  filter_upwards [h1] with ω hω
  filter_upwards [hω] with n hn z hz
  by_contra hlt
  exact hn ⟨z, hz, by linarith [not_le.1 hlt]⟩

/-- **The bands and one mollified field on dyadic scales**: there is a log field `h` on the space of `W` with `|h ∗ ρ'_{2^{-n}} - H_n| ≤ D √(n+1)` on each box, for all large `n`. -/
theorem ae_eventually_bands (hd : 2 ≤ d) {K : Space d → ℝ} (hK : HigherDimLFPP.IsLFPPKernel K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H) (ρ' : Mollifier d) :
    ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ R : ℕ, ∃ D : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
      |mollify ρ' (dyadicScale n) (h ω) z - H n z ω| ≤ D * √((n : ℝ) + 1) := by
  have : NeZero d := ⟨by omega⟩
  let K' : NoiseKernel d := ⟨K, hK⟩
  obtain ⟨F, g, hF, _, hg, hp, _⟩ := exists_source_field (by omega) hW K'
  refine ⟨spherePinnedField F g, (HigherDimLQGMetric.IsWholeSpaceLGF.wns_normalize hd (hp.isWholeSpaceLGF hW)).1.1, fun R => ?_⟩
  have hex : ∀ t : ℝ≥0, ∃ G : Space d → Ω → ℝ, IsSharpVersion P W K' t G := fun t => HigherDimLFPP.exists_isBandVersion hK hW (dyadicScale t).2 _
  choose G hG using hex
  obtain ⟨B, K₀, l, c, -, -, hl, hc, h1, h2⟩ := Interfaces.i02_field_error hd hW K' ρ' hF hg hp G hG (R := R) (Nat.cast_nonneg R)
  obtain ⟨D₁, hD₁⟩ := ae_eventually_of_tail (f := fun n z ω => mollify ρ' (dyadicScale n) (spherePinnedField F g ω) z - G ((n : ℝ≥0) + 1) z ω) hl hc
    fun n s hs => h1 n n (by simp) (by simp) s hs
  obtain ⟨D₂, hD₂⟩ := ae_eventually_of_tail (f := fun n z ω => G n z ω - G ((n : ℝ≥0) + 1) z ω) hl hc
    fun n s hs => h2 n n (by simp) (by simp) s hs
  have h3 : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ z, H n z ω = G n z ω := ae_all_iff.2 fun n => by
    have h4 : HigherDimLFPP.IsBandVersion P W K (dyadicScale n).1 1 (H n) := by
      have h5 := hH n
      unfold IsBand at h5
      rwa [neg_zero, Real.rpow_zero] at h5
    exact h4.ae_eq_forall (hG n)
  refine ⟨D₁ + D₂, ?_⟩
  filter_upwards [hD₁, hD₂, h3] with ω h4 h5 h6
  filter_upwards [h4, h5] with n h7 h8 z hz
  rw [h6 n z]
  have h9 := abs_le.1 (h7 z hz)
  have h10 := abs_le.1 (h8 z hz)
  rw [abs_le, add_mul]
  constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]

theorem tendsto_sqrt_div (D : ℝ) : Tendsto (fun n : ℕ => D * √((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => √((n : ℝ)⁻¹ * (1 + (n : ℝ)⁻¹))) atTop (𝓝 0) := by
    have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul (tendsto_const_nhds (x := (1 : ℝ)).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [zero_mul] at h2
    have h5 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h5
    exact h5
  have h3 := h1.const_mul D
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : (n : ℝ)⁻¹ * (1 + (n : ℝ)⁻¹) = ((n : ℝ) + 1) / n ^ 2 := by field_simp
  rw [h4, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn0.le, mul_div_assoc]

/-- **H11, Lemma 2.2 for a smooth compactly supported kernel.** -/
theorem main_H11 : StH11 := by
  intro d hd K hK Ω _ P W hW H hH
  obtain ⟨ρ'⟩ := AlmostSureLFPP.ST.nonempty_mollifier (d := d) (by omega)
  obtain ⟨h, hh, hev⟩ := ae_eventually_bands hd hK hW hH ρ'
  choose D hD using hev
  refine ⟨h, hh, fun ρ => ?_⟩
  filter_upwards [Me.ae_close hd ρ (ST.ofMollifier ρ') hh, ae_all_iff.2 hD] with ω h1 h2 r C
  obtain ⟨e, he, h3⟩ := h1 r 2⁻¹ (max C 1) (by norm_num)
  obtain ⟨R, hR⟩ := exists_nat_ge (r + max C 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2 R)
  have hbd : ∀ n : ℕ, ∃ M : ℝ, ∀ z ∈ Metric.closedBall (0 : Space d) R, ‖smoothed (ST.ofMollifier ρ') (dyadicScale n) (h ω) z - H n z ω‖ ≤ M := fun n =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn ((((ST.continuous_smoothed _ (h ω)).comp (Continuous.prodMk_right (dyadicScale n))).sub ((hH n).continuous ω)).continuousOn)
  choose M hM using hbd
  refine ⟨fun n => e n + if n < N then M n else D R * √((n : ℝ) + 1), ?_, fun n ε x y hx hxy hε => ?_⟩
  · have h4 : Tendsto (fun n : ℕ => e n / n + D R * √((n : ℝ) + 1) / n) atTop (𝓝 0) := by simpa using he.add (tendsto_sqrt_div (D R))
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [ite_eq_right (not_lt.2 hn), add_div]
  · have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hp1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    have hle : (2 : ℝ)⁻¹ ^ n ≤ max C 1 * (2 : ℝ)⁻¹ ^ n := le_mul_of_one_le_left hp.le hC1
    have hxy' : ‖x - y‖ ≤ max C 1 * (2 : ℝ)⁻¹ ^ n := hxy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
    have h5 := h3 n ε (dyadicScale n) x y hx hxy' ⟨by rw [← pow_succ']; exact hε.1, hε.2.trans hle⟩
      (by rw [dyadicScale_nat]; exact ⟨by linarith, hle⟩)
    have hy : ‖y‖ ≤ R := by
      have h6 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa using norm_sub_le x (x - y)
      have h7 : max C 1 * (2 : ℝ)⁻¹ ^ n ≤ max C 1 := mul_le_of_le_one_right (by linarith) hp1
      linarith
    have h8 : |smoothed (ST.ofMollifier ρ') (dyadicScale n) (h ω) y - H n y ω| ≤ if n < N then M n else D R * √((n : ℝ) + 1) := by
      split_ifs with hn
      · exact hM n y (mem_closedBall_zero_iff.2 hy)
      · refine hN n (not_lt.1 hn) y fun i => ?_
        rw [PiLp.zero_apply, sub_zero, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le y i).trans hy
    calc |smoothed ρ ε (h ω) x - H n y ω| ≤ |smoothed ρ ε (h ω) x - smoothed (ST.ofMollifier ρ') (dyadicScale n) (h ω) y| +
          |smoothed (ST.ofMollifier ρ') (dyadicScale n) (h ω) y - H n y ω| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h5 h8

end ThickPoints.Mg
