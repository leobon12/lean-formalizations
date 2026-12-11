import PositiveQMetric.S08.ClipT131MBand

/-!
# T13-1M's buffered core away from near-hole clip faces, white-noise model (PR-SV-08, round 5)

Which clips does the template-band theorem `s08_t131mBufCore_clip_moments` cover? Write `r = |z|_∞`.
A clip `(z, R)` contains a template band `s08BandK k (k + 1/2) (1/4)` (`2 ≤ k ≤ 62`) unless

* its **outer** cube face passes near the hole: `r + 11/4 > 4R`; or
* its **inner** cube face passes near the hole while the inner cube reaches past the last band:
  `r < R/4 + 11/4` and `r + R/4 > 247/4`.

* `s08_clip_band_of_offFace`: the arithmetic: off these two near-face sets a template `k` exists;
* **`s08_t131mBufCore_offFace_moments`**: one measurable `Ŷ_N`, all moments bounded uniformly in `N`,
  with `t131mBufCore(D_N) ≤ B_N Ŷ_N` for every clip with `8R ≥ 63` off the two near-face sets, every
  buffer level and every cutoff (white-noise model, bounded record ratio).

The near-face clips are §8's remaining geometric case of round 5's target: near the hole such a clip is
a shifted (not centre-apex) orthant or its complement, and the landed Proposition 8.2 forms have
centre-apex orthants only.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-- **Off the near-face sets, a template band fits** (real arithmetic). -/
theorem s08_clip_band_of_offFace {r R : ℝ} (hR : 63 ≤ 8 * R) (hr : 0 ≤ r)
    (hout : r + 11 / 4 ≤ 4 * R) (hin : r < R / 4 + 11 / 4 → r + R / 4 ≤ 247 / 4) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 62 ∧ (r + R / 4 ≤ (k : ℝ) - 1 / 4 ∨ (k : ℝ) + 3 / 4 + R / 4 ≤ r) ∧
      (k : ℝ) + 3 / 4 + r ≤ 4 * R := by
  by_cases hfar : R / 4 + 11 / 4 ≤ r
  · refine ⟨2, le_rfl, by norm_num, Or.inr ?_, ?_⟩ <;> push_cast <;> linarith
  · replace hfar : r < R / 4 + 11 / 4 := not_le.mp hfar
    have hsum := hin hfar
    set x : ℝ := r + R / 4 + 1 / 4 with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith
    refine ⟨max 2 ⌈x⌉₊, le_max_left _ _, max_le (by norm_num) ?_, Or.inl ?_, ?_⟩
    · exact Nat.ceil_le.mpr (by push_cast; linarith)
    · have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have h2 : ((⌈x⌉₊ : ℕ) : ℝ) ≤ ((max 2 ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      linarith
    · rcases le_total ⌈x⌉₊ 2 with h | h
      · rw [max_eq_left h]
        push_cast
        linarith
      · rw [max_eq_right h]
        have h3 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
        linarith

/-- **T13-1M's buffered core off the near-face clips: uniform moments, white-noise model.** -/
theorem s08_t131mBufCore_offFace_moments [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {ε : ℝ} (hε : 0 < ε) {KR : ℝ}
    (hRR : ∀ N, recordRatio (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N ≤ KR) :
    ∃ Yh : ℕ → Ω → ℝ≥0∞, (∀ N, Measurable (Yh N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Yh N ω ^ q ∂P ≤ Mq) ∧
      ∀ (z : Space d) (Rc : ℝ), 63 ≤ 8 * Rc → cubicalRadius z + 11 / 4 ≤ 4 * Rc →
        (cubicalRadius z < Rc / 4 + 11 / 4 → cubicalRadius z + Rc / 4 ≤ 247 / 4) →
        ∀ (j N : ℕ) (ω : Ω),
          t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
              (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
            ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
              (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Yh N ω := by
  obtain ⟨Yh, hYm, hmom, hY⟩ :=
    s08_t131mBufCore_clip_moments hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁
      hθ1 hθ hpSmall hsmall hε hRR
  refine ⟨Yh, hYm, hmom, fun z Rc h8 hout hin => ?_⟩
  have hr : 0 ≤ cubicalRadius z := norm_nonneg _
  obtain ⟨k, hk2, hk62, hcf, hko⟩ := s08_clip_band_of_offFace h8 hr hout hin
  exact hY z Rc k hk2 hk62 hcf hko

end PositiveQMetric

#print axioms PositiveQMetric.s08_clip_band_of_offFace
#print axioms PositiveQMetric.s08_t131mBufCore_offFace_moments
