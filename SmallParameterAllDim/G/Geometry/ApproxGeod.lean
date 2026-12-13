import HigherDimLFPP.Lower.Frames
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Segment

/-!
# Δ-Euclidean geodesics in `ℝ^d` (packet PG-AG of `planning/PLAN-G.md`; G1-P20 geometry + G2-P7b)

Source: G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, Lemma 4.2 ((4.3), p. 12), the proof of
Proposition 7.2 ((7.4) and the sentence before it, p. 19) and (8.2) (p. 25). Port of `SmallGammaGeodesics.ApproxGeod`
(`SmallGammaGeodesics/Variance/Clock.lean:44`, the planar clock geometry) from `ℂ` to `Rd d`, `d ≥ 1`.

Standing hypotheses (`ApproxGeodRd d D η Δ`): `D : Rd d × Rd d → ℝ` is **any** function (no metric axiom is used) with
`|D(z,w) - |z-w|| ≤ Δ` on `B̄₃(0)`, `0 ≤ Δ ≤ 1/100`, and `η : [0,1] → ℝ^d` is continuous with `η 0 = 0`, `η 1 = e₁`
and the constant-speed identity `D(η s, η t) = |t - s| D(0, e₁)`.

Coordinates: `horiz z = ⟪e₁, z⟫` and `transv z = z - horiz z • e₁` (HigherDimLFPP `Lower/Frames.lean`).

* `ApproxGeodRd.norm_lt_two`: `|η t| < 2` (G p. 12: a first exit from `B₂` would cost more than `D(0,e₁)`).
* `ApproxGeodRd.abs_norm_sub_le`, `abs_norm_sub_e₁_sub_le`: `||η t| - t| ≤ 2Δ`, `||η t - e₁| - (1-t)| ≤ 2Δ`.
* `ApproxGeodRd.norm_add_norm_sub_le`: `|η t| + |η t - e₁| - 1 ≤ 3Δ` — G (4.3).
* `ApproxGeodRd.abs_inner_sub_le` / `abs_horiz_sub_le`: `|⟪η t, e₁⟫ - t| ≤ 2Δ` — G (8.2) with `2Δ` for G's `5Δ`
  (Cauchy–Schwarz on both legs; the planar file had `3Δ` by an algebraic route).
* `infDist_segment_le_sqrt` (deterministic ellipse bound) and `ApproxGeodRd.infDist_le_sqrt_three`, `infDist_le_sqrt`:
  `dist(η t, [0,e₁]) ≤ √(3Δ) ≤ 2√Δ` (G p. 12, "the corresponding Euclidean ellipse has distance at most C√Δ");
  `ApproxGeodRd.iSup_infDist_le_sqrt`: the same for `M(η) = ⨆ t, dist(η t, [0,e₁])` (definitionally the frozen
  `SmallParameterAllDim.STG.maxDev d η`).
* `ApproxGeodRd.norm_transv_sub_le`: `|η⊥(t) - η⊥(s)| ≤ 5√(|t-s|Δ) + 8Δ` (planar `ApproxGeod.abs_im_sub_le`).
* `ApproxGeodRd.iSup_infDist_le_iSup_transv`: `M ≤ sup_t |η⊥(t)| + 2Δ`.
* `ApproxGeodRd.norm_sub_smul_le_two_mul`: `|η t - t e₁| ≤ 2(M + Δ)`.
* `excess_ge_of_le_norm_transv`, `lt_horiz_of_excess_lt`, `lt_one_sub_horiz_of_excess_lt`: the sentence before (7.4)
  (G p. 19): if `t ≤ |v|` (or `t ≥ 1 - |v|`) the Euclidean excess `|z| + |z-e₁| - 1` is at least `(√2 - 1)|v|`.
* `detour_lower`, `detour_lower_tv`: G (7.4) with `c = 1/3`: if `z = t e₁ + v`, `v ⊥ e₁`, `R ≤ |v| ≤ min(t, 1-t)` and
  `min(t, 1-t) ≤ τ`, then `|z| + |z - e₁| - 1 ≥ R²/(3τ)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace SmallParameterAllDim.G

open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)

variable {d : ℕ}

/-- The standing hypotheses of G's Lemma 4.2 geometry, (4.3), (7.4) and (8.2): `D` is any function with additive
Euclidean error at most `Δ ∈ [0, 1/100]` on `B̄₃(0)`, and `η` is a constant-speed `D`-geodesic from `0` to `e₁`.
Port of `SmallGammaGeodesics.ApproxGeod` (`SGG/Variance/Clock.lean:44`) to `Rd d`. -/
structure ApproxGeodRd (d : ℕ) (D : Rd d × Rd d → ℝ) (η : C(unitInterval, Rd d)) (Δ : ℝ) : Prop where
  nonneg : 0 ≤ Δ
  le : Δ ≤ 1 / 100
  err : ∀ z w : Rd d, ‖z‖ ≤ 3 → ‖w‖ ≤ 3 → |D (z, w) - ‖z - w‖| ≤ Δ
  zero : η 0 = 0
  one : η 1 = e₁ d
  geod : ∀ s t : unitInterval, D (η s, η t) = |(t : ℝ) - s| * D (0, e₁ d)

/-! ## Euclidean facts about `e₁`, `horiz` and `transv` -/

theorem norm_e₁_eq (hd : 1 ≤ d) : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd

theorem horiz_eq_inner (z : Rd d) : horiz z = ⟪z, e₁ d⟫ := real_inner_comm _ _

theorem horiz_le_norm (hd : 1 ≤ d) (z : Rd d) : horiz z ≤ ‖z‖ :=
  (le_abs_self _).trans (HigherDimLFPP.Lower.abs_horiz_le z hd)

theorem horiz_sub_e₁ (hd : 1 ≤ d) (z : Rd d) : horiz (z - e₁ d) = horiz z - 1 := by
  rw [HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.horiz_e₁ hd]

/-- `1 - ⟪z, e₁⟫ ≤ |z - e₁|`. -/
theorem one_sub_horiz_le_norm (hd : 1 ≤ d) (z : Rd d) : 1 - horiz z ≤ ‖z - e₁ d‖ := by
  have h := HigherDimLFPP.Lower.abs_horiz_le (z - e₁ d) hd
  rw [horiz_sub_e₁ hd] at h
  have := neg_abs_le (horiz z - 1)
  linarith

theorem transv_sub_e₁ (hd : 1 ≤ d) (z : Rd d) : transv (z - e₁ d) = transv z := by
  rw [HigherDimLFPP.Lower.transv_sub]
  have h := HigherDimLFPP.Lower.transv_smul_e₁ hd 1
  rw [one_smul] at h
  rw [h, sub_zero]

/-- Pythagoras at `0`: `|z|² = z₁² + |z⊥|²`. -/
theorem norm_sq_eq (hd : 1 ≤ d) (z : Rd d) : ‖z‖ ^ 2 = horiz z ^ 2 + ‖transv z‖ ^ 2 :=
  HigherDimLFPP.Lower.norm_sq_eq_horiz_sq_add hd z

/-- Pythagoras at `e₁`: `|z - e₁|² = (z₁ - 1)² + |z⊥|²`. -/
theorem norm_sub_e₁_sq_eq (hd : 1 ≤ d) (z : Rd d) :
    ‖z - e₁ d‖ ^ 2 = (horiz z - 1) ^ 2 + ‖transv z‖ ^ 2 := by
  rw [norm_sq_eq hd, horiz_sub_e₁ hd, transv_sub_e₁ hd]

theorem smul_e₁_mem_segment {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : a • e₁ d ∈ segment ℝ (0 : Rd d) (e₁ d) := by
  rw [segment_eq_image]
  exact ⟨a, ha, by simp⟩

theorem dist_smul_horiz (z : Rd d) : dist z (horiz z • e₁ d) = ‖transv z‖ := by
  rw [dist_eq_norm]
  rfl

/-- `(|z| + |z - e₁|)² ≥ 1 + 4|z⊥|²` when `0 ≤ z₁ ≤ 1`. -/
theorem one_add_four_mul_sq_le (hd : 1 ≤ d) {z : Rd d} (h0 : 0 ≤ horiz z) (h1 : horiz z ≤ 1) :
    1 + 4 * ‖transv z‖ ^ 2 ≤ (‖z‖ + ‖z - e₁ d‖) ^ 2 := by
  set x := horiz z
  set r := ‖transv z‖
  set a := ‖z‖
  set b := ‖z - e₁ d‖
  have ha : a ^ 2 = x ^ 2 + r ^ 2 := norm_sq_eq hd z
  have hb : b ^ 2 = (x - 1) ^ 2 + r ^ 2 := norm_sub_e₁_sq_eq hd z
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ x * (1 - x) + r ^ 2 := by nlinarith [sq_nonneg r]
  have hab2 : (x * (1 - x) + r ^ 2) ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, ha, hb]
    nlinarith [sq_nonneg (r * (2 * x - 1))]
  have hab : x * (1 - x) + r ^ 2 ≤ a * b :=
    (pow_le_pow_iff_left₀ hc0 (mul_nonneg ha0 hb0) two_ne_zero).1 hab2
  nlinarith

/-- A point `z` of the ellipse `|z| + |z - e₁| ≤ 1 + ε` (`0 ≤ ε ≤ 1`) is within `√ε` of `[0, e₁]` (G p. 12; port of
`SmallGammaGeodesics.infDist_segment_le_sqrt`). -/
theorem infDist_segment_le_sqrt (hd : 1 ≤ d) {z : Rd d} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hz : ‖z‖ + ‖z - e₁ d‖ ≤ 1 + ε) : infDist z (segment ℝ (0 : Rd d) (e₁ d)) ≤ Real.sqrt ε := by
  have hεs : ε ≤ Real.sqrt ε := by
    rw [Real.le_sqrt hε hε]
    nlinarith
  rcases lt_or_ge (horiz z) 0 with hre | hre
  · have h1 := one_sub_horiz_le_norm hd z
    calc infDist z (segment ℝ (0 : Rd d) (e₁ d)) ≤ dist z 0 :=
          infDist_le_dist_of_mem (left_mem_segment ℝ _ _)
      _ = ‖z‖ := dist_zero_right z
      _ ≤ ε := by linarith
      _ ≤ Real.sqrt ε := hεs
  rcases le_or_gt (horiz z) 1 with hre1 | hre1
  · have hmem := smul_e₁_mem_segment (d := d) (a := horiz z) ⟨hre, hre1⟩
    have hsq : ‖transv z‖ ^ 2 ≤ ε := by
      have h1 := one_add_four_mul_sq_le hd hre hre1
      have h2 : (‖z‖ + ‖z - e₁ d‖) ^ 2 ≤ (1 + ε) ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
      nlinarith
    calc infDist z (segment ℝ (0 : Rd d) (e₁ d)) ≤ dist z (horiz z • e₁ d) := infDist_le_dist_of_mem hmem
      _ = ‖transv z‖ := dist_smul_horiz z
      _ = Real.sqrt (‖transv z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt hsq
  · have h1 : 1 < ‖z‖ := lt_of_lt_of_le hre1 (horiz_le_norm hd z)
    calc infDist z (segment ℝ (0 : Rd d) (e₁ d)) ≤ dist z (e₁ d) :=
          infDist_le_dist_of_mem (right_mem_segment ℝ _ _)
      _ = ‖z - e₁ d‖ := dist_eq_norm z (e₁ d)
      _ ≤ ε := by linarith
      _ ≤ Real.sqrt ε := hεs

/-! ## The Euclidean excess near the endpoints (G p. 19, the sentence before (7.4)) -/

/-- If `z₁ ≤ |z⊥|`, the Euclidean excess is at least `(√2 - 1)|z⊥|` (G p. 19: "a projection outside the segment gives
Euclidean excess at least M; if 0 ≤ t ≤ |v|, the first leg alone gives excess at least (√2 − 1)|v|"). -/
theorem excess_ge_of_le_norm_transv (hd : 1 ≤ d) {z : Rd d} (h : horiz z ≤ ‖transv z‖) :
    (Real.sqrt 2 - 1) * ‖transv z‖ ≤ ‖z‖ + ‖z - e₁ d‖ - 1 := by
  set x := horiz z
  set r := ‖transv z‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have h1 := one_sub_horiz_le_norm hd z
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  -- `|z| ≥ x + (√2 - 1) r`
  have key : x + (Real.sqrt 2 - 1) * r ≤ ‖z‖ := by
    have ha : ‖z‖ ^ 2 = x ^ 2 + r ^ 2 := norm_sq_eq hd z
    rcases le_or_gt (x + (Real.sqrt 2 - 1) * r) 0 with hneg | hpos
    · exact hneg.trans (norm_nonneg _)
    · refine (pow_le_pow_iff_left₀ hpos.le (norm_nonneg _) two_ne_zero).1 ?_
      rw [ha]
      -- `(x + c r)² ≤ x² + r²` with `c = √2 - 1`, `c² = 3 - 2√2`, `2c = 2√2 - 2`, for `x ≤ r`
      have hc : (Real.sqrt 2 - 1) ^ 2 = 1 - 2 * (Real.sqrt 2 - 1) := by nlinarith
      have hcn : 0 ≤ Real.sqrt 2 - 1 := by
        have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      have : (x + (Real.sqrt 2 - 1) * r) ^ 2 = x ^ 2 + 2 * (Real.sqrt 2 - 1) * r * x
          + (1 - 2 * (Real.sqrt 2 - 1)) * r ^ 2 := by rw [← hc]; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hcn hr0)]
  linarith

/-- The sentence before (7.4), contrapositive form at `0`: an excess `< (√2 - 1)|z⊥|` forces `|z⊥| < z₁`. -/
theorem lt_horiz_of_excess_lt (hd : 1 ≤ d) {z : Rd d}
    (h : ‖z‖ + ‖z - e₁ d‖ - 1 < (Real.sqrt 2 - 1) * ‖transv z‖) : ‖transv z‖ < horiz z := by
  by_contra hc
  exact absurd (excess_ge_of_le_norm_transv hd (le_of_not_gt hc)) (not_le.2 h)

/-- Reflection `z ↦ e₁ - z` (fixes the excess, swaps the endpoints, preserves `|z⊥|`). -/
theorem excess_reflect (z : Rd d) :
    ‖e₁ d - z‖ + ‖e₁ d - z - e₁ d‖ - 1 = ‖z‖ + ‖z - e₁ d‖ - 1 := by
  rw [show e₁ d - z - e₁ d = -z by abel, norm_neg, norm_sub_rev]
  ring

theorem horiz_reflect (hd : 1 ≤ d) (z : Rd d) : horiz (e₁ d - z) = 1 - horiz z := by
  rw [HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.horiz_e₁ hd]

theorem norm_transv_reflect (hd : 1 ≤ d) (z : Rd d) : ‖transv (e₁ d - z)‖ = ‖transv z‖ := by
  rw [HigherDimLFPP.Lower.transv_sub]
  have h := HigherDimLFPP.Lower.transv_smul_e₁ hd 1
  rw [one_smul] at h
  rw [h, zero_sub, norm_neg]

/-- The sentence before (7.4), contrapositive form at `e₁`: an excess `< (√2 - 1)|z⊥|` forces `|z⊥| < 1 - z₁`. -/
theorem lt_one_sub_horiz_of_excess_lt (hd : 1 ≤ d) {z : Rd d}
    (h : ‖z‖ + ‖z - e₁ d‖ - 1 < (Real.sqrt 2 - 1) * ‖transv z‖) : ‖transv z‖ < 1 - horiz z := by
  have h' : ‖e₁ d - z‖ + ‖e₁ d - z - e₁ d‖ - 1 < (Real.sqrt 2 - 1) * ‖transv (e₁ d - z)‖ := by
    rw [excess_reflect, norm_transv_reflect hd]; exact h
  have := lt_horiz_of_excess_lt hd h'
  rwa [norm_transv_reflect hd, horiz_reflect hd] at this

/-! ## G (7.4): the Euclidean detour on a cylinder -/

/-- **G (7.4)**, near zero: if `R ≤ |z⊥| ≤ z₁ ≤ τ` then `|z| + |z - e₁| - 1 ≥ R²/(3τ)` (G p. 19: "Near zero, for example,
`|z| − t = |v|²/(|z| + t) ≥ cR²/τ`"). -/
theorem detour_lower_left (hd : 1 ≤ d) {τ R : ℝ} {z : Rd d} (hR : 0 ≤ R) (hRv : R ≤ ‖transv z‖)
    (hvt : ‖transv z‖ ≤ horiz z) (ht : horiz z ≤ τ) :
    R ^ 2 / (3 * τ) ≤ ‖z‖ + ‖z - e₁ d‖ - 1 := by
  set x := horiz z
  set r := ‖transv z‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hx0 : 0 ≤ x := hr0.trans hvt
  have h1 := one_sub_horiz_le_norm hd z
  have ha : ‖z‖ ^ 2 = x ^ 2 + r ^ 2 := norm_sq_eq hd z
  have ha0 : 0 ≤ ‖z‖ := norm_nonneg _
  -- `|z| ≤ x + r ≤ 2x`
  have hzle : ‖z‖ ≤ 2 * x := by
    refine (pow_le_pow_iff_left₀ ha0 (by linarith) two_ne_zero).1 ?_
    rw [ha]; nlinarith
  have hxz : x ≤ ‖z‖ := horiz_le_norm hd z
  -- `|z| - x = r²/(|z| + x) ≥ r²/(3τ)`
  rcases eq_or_lt_of_le hR with hR0 | hRpos
  · rw [← hR0]
    have : (0 : ℝ) ^ 2 / (3 * τ) = 0 := by simp
    rw [this]; linarith
  have hrpos : 0 < r := hRpos.trans_le hRv
  have hτpos : 0 < τ := (hrpos.trans_le hvt).trans_le ht
  have hsum : (‖z‖ - x) * (‖z‖ + x) = r ^ 2 := by nlinarith
  have hsum_le : ‖z‖ + x ≤ 3 * τ := by linarith
  have hR2 : R ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hR hRv 2
  have hdiff : 0 ≤ ‖z‖ - x := by linarith
  rw [div_le_iff₀ (by positivity)]
  have : (‖z‖ - x) * (‖z‖ + x) ≤ (‖z‖ - x) * (3 * τ) := mul_le_mul_of_nonneg_left hsum_le hdiff
  nlinarith

/-- **G (7.4)** (`c = 1/3`): for a point `z` with `R ≤ |z⊥| ≤ min(z₁, 1 - z₁)` whose interval scale satisfies
`min(z₁, 1 - z₁) ≤ τ`, the Euclidean detour is `|z| + |z - e₁| - 1 ≥ R²/(3τ)`. For G's intervals (6.1): `J₀ = [1/4, 3/4]`
has `τ₀ = 1 ≥ 1/2 ≥ min(t, 1-t)`, `J_k = [2^{-k-1}, 2^{-k}]` has `t ≤ τ_k`, and the reflections `1 - J_k` have
`1 - t ≤ τ_k`; the hypothesis `|v| ≤ min(t, 1-t)` is what G's (4.3) forces (`lt_horiz_of_excess_lt`,
`lt_one_sub_horiz_of_excess_lt`). The upper bound `|v| ≤ 2R` of the cylinder `C(J, R)` is not needed. -/
theorem detour_lower (hd : 1 ≤ d) {τ R : ℝ} {z : Rd d} (hR : 0 ≤ R) (hRv : R ≤ ‖transv z‖)
    (hvt : ‖transv z‖ ≤ horiz z) (hvt' : ‖transv z‖ ≤ 1 - horiz z) (hτ : min (horiz z) (1 - horiz z) ≤ τ) :
    R ^ 2 / (3 * τ) ≤ ‖z‖ + ‖z - e₁ d‖ - 1 := by
  rcases min_choice (horiz z) (1 - horiz z) with hm | hm
  · rw [hm] at hτ
    exact detour_lower_left hd hR hRv hvt hτ
  · rw [hm] at hτ
    have a1 : R ≤ ‖transv (e₁ d - z)‖ := by rw [norm_transv_reflect hd]; exact hRv
    have a2 : ‖transv (e₁ d - z)‖ ≤ horiz (e₁ d - z) := by
      rw [norm_transv_reflect hd, horiz_reflect hd]; exact hvt'
    have a3 : horiz (e₁ d - z) ≤ τ := by rw [horiz_reflect hd]; exact hτ
    have := detour_lower_left hd (τ := τ) (z := e₁ d - z) hR a1 a2 a3
    rwa [excess_reflect] at this

/-- **G (7.4)** in the coordinates of G (`z = (t, v) = t e₁ + v`, `v ⊥ e₁`): if `R ≤ |v| ≤ min(t, 1 - t)` and
`min(t, 1 - t) ≤ τ`, then `|z| + |z - e₁| - 1 ≥ R²/(3τ)`. -/
theorem detour_lower_tv (hd : 1 ≤ d) {τ R t : ℝ} {v : Rd d} (hv : ⟪v, e₁ d⟫ = 0) (hR : 0 ≤ R) (hRv : R ≤ ‖v‖)
    (hvt : ‖v‖ ≤ t) (hvt' : ‖v‖ ≤ 1 - t) (hτ : min t (1 - t) ≤ τ) :
    R ^ 2 / (3 * τ) ≤ ‖t • e₁ d + v‖ + ‖t • e₁ d + v - e₁ d‖ - 1 := by
  have hh : horiz v = 0 := by rw [horiz_eq_inner]; exact hv
  have hx : horiz (t • e₁ d + v) = t := by
    rw [HigherDimLFPP.Lower.horiz_add, HigherDimLFPP.Lower.horiz_smul_e₁ hd, hh, add_zero]
  have hv' : transv (t • e₁ d + v) = v := HigherDimLFPP.Lower.transv_smul_e₁_add hd t hh
  exact detour_lower hd hR (by rwa [hv']) (by rwa [hv', hx]) (by rwa [hv', hx]) (by rwa [hx])

namespace ApproxGeodRd

variable {D : Rd d × Rd d → ℝ} {η : C(unitInterval, Rd d)} {Δ : ℝ}

/-! ## The clock (G p. 12) -/

theorem norm_e₁_le_three (hd : 1 ≤ d) : ‖e₁ d‖ ≤ 3 := by rw [norm_e₁_eq hd]; norm_num

/-- `|D(0,e₁) - 1| ≤ Δ`. -/
theorem abs_d01_sub_one_le (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) : |D (0, e₁ d) - 1| ≤ Δ := by
  have h1 := h.err 0 (e₁ d) (by simp) (norm_e₁_le_three hd)
  rwa [zero_sub, norm_neg, norm_e₁_eq hd] at h1

theorem d01_le (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) : D (0, e₁ d) ≤ 1 + Δ := by
  have := (abs_le.1 (h.abs_d01_sub_one_le hd)).2
  linarith

theorem le_d01 (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) : 1 - Δ ≤ D (0, e₁ d) := by
  have := (abs_le.1 (h.abs_d01_sub_one_le hd)).1
  linarith

/-- `D(0, η t) = t D(0,e₁)`. -/
theorem d_zero_eq (h : ApproxGeodRd d D η Δ) (t : unitInterval) : D (0, η t) = t * D (0, e₁ d) := by
  have h1 := h.geod 0 t
  rwa [h.zero, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1] at h1

/-- `D(η t, e₁) = (1 - t) D(0,e₁)`. -/
theorem d_one_eq (h : ApproxGeodRd d D η Δ) (t : unitInterval) :
    D (η t, e₁ d) = (1 - t) * D (0, e₁ d) := by
  have h1 := h.geod t 1
  rwa [h.one, Set.Icc.coe_one, abs_of_nonneg (sub_nonneg.2 t.2.2)] at h1

/-- **G p. 12**: `|η t| < 2`. If `|η τ| = 2` for some `τ` (intermediate value theorem), then
`D(0,e₁) = D(0, η τ) + D(η τ, e₁) ≥ (2 - Δ) + (1 - Δ) > 1 + Δ`. -/
theorem norm_lt_two (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) : ‖η t‖ < 2 := by
  by_contra hcon
  have hcon : 2 ≤ ‖η t‖ := le_of_not_gt hcon
  have hcont : Continuous fun s : unitInterval => ‖η s‖ := continuous_norm.comp η.continuous
  have h2mem : (2 : ℝ) ∈ Icc ‖η 0‖ ‖η t‖ := ⟨by rw [h.zero, norm_zero]; norm_num, hcon⟩
  obtain ⟨τ, hτ⟩ := intermediate_value_univ 0 t hcont h2mem
  simp only at hτ
  have hτ3 : ‖η τ‖ ≤ 3 := by rw [hτ]; norm_num
  have e1 := h.err 0 (η τ) (by simp) hτ3
  have e2 := h.err (η τ) (e₁ d) hτ3 (norm_e₁_le_three hd)
  have n1 : ‖(0 : Rd d) - η τ‖ = 2 := by rw [zero_sub, norm_neg, hτ]
  have n2 : 1 ≤ ‖η τ - e₁ d‖ := by
    have := norm_sub_norm_le (η τ) (e₁ d)
    rw [hτ, norm_e₁_eq hd] at this
    linarith
  rw [n1] at e1
  have hsum : D (0, η τ) + D (η τ, e₁ d) = D (0, e₁ d) := by
    rw [h.d_zero_eq τ, h.d_one_eq τ]
    ring
  linarith [(abs_le.1 e1).1, (abs_le.1 e2).1, h.d01_le hd, h.le]

theorem norm_le_three (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) : ‖η t‖ ≤ 3 :=
  (h.norm_lt_two hd t).le.trans (by norm_num)

/-- `|t D(0,e₁) - t| ≤ Δ` for `t ∈ [0,1]`. -/
theorem abs_mul_d01_sub_le (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |t * D (0, e₁ d) - t| ≤ Δ := by
  rw [show t * D (0, e₁ d) - t = t * (D (0, e₁ d) - 1) by ring, abs_mul, abs_of_nonneg ht0]
  calc t * |D (0, e₁ d) - 1| ≤ 1 * Δ :=
        mul_le_mul ht1 (h.abs_d01_sub_one_le hd) (abs_nonneg _) zero_le_one
    _ = Δ := one_mul Δ

/-- `||η t| - t| ≤ 2Δ`. -/
theorem abs_norm_sub_le (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) :
    |‖η t‖ - t| ≤ 2 * Δ := by
  have e := h.err 0 (η t) (by simp) (h.norm_le_three hd t)
  rw [zero_sub, norm_neg, h.d_zero_eq t] at e
  have e2 := h.abs_mul_d01_sub_le hd t.2.1 t.2.2
  calc |‖η t‖ - t| = |(‖η t‖ - t * D (0, e₁ d)) + (t * D (0, e₁ d) - t)| := by ring_nf
    _ ≤ |‖η t‖ - t * D (0, e₁ d)| + |t * D (0, e₁ d) - t| := abs_add_le _ _
    _ ≤ Δ + Δ := by rw [abs_sub_comm]; exact add_le_add e e2
    _ = 2 * Δ := by ring

/-- `||η t - e₁| - (1 - t)| ≤ 2Δ`. -/
theorem abs_norm_sub_e₁_sub_le (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) :
    |‖η t - e₁ d‖ - (1 - t)| ≤ 2 * Δ := by
  have e := h.err (η t) (e₁ d) (h.norm_le_three hd t) (norm_e₁_le_three hd)
  rw [h.d_one_eq t] at e
  have e2 := h.abs_mul_d01_sub_le hd (sub_nonneg.2 t.2.2) (by linarith [t.2.1] : 1 - (t : ℝ) ≤ 1)
  calc |‖η t - e₁ d‖ - (1 - t)|
      = |(‖η t - e₁ d‖ - (1 - t) * D (0, e₁ d)) + ((1 - t) * D (0, e₁ d) - (1 - t))| := by ring_nf
    _ ≤ |‖η t - e₁ d‖ - (1 - t) * D (0, e₁ d)| + |(1 - t) * D (0, e₁ d) - (1 - t)| := abs_add_le _ _
    _ ≤ Δ + Δ := by rw [abs_sub_comm]; exact add_le_add e e2
    _ = 2 * Δ := by ring

/-- **G (4.3)**: `|η t| + |η t - e₁| - 1 ≤ D(0,e₁) + 2Δ - 1 ≤ 3Δ`. -/
theorem norm_add_norm_sub_le (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) :
    ‖η t‖ + ‖η t - e₁ d‖ - 1 ≤ 3 * Δ := by
  have e1 := h.err 0 (η t) (by simp) (h.norm_le_three hd t)
  have e2 := h.err (η t) (e₁ d) (h.norm_le_three hd t) (norm_e₁_le_three hd)
  rw [zero_sub, norm_neg, h.d_zero_eq t] at e1
  rw [h.d_one_eq t] at e2
  linarith [(abs_le.1 e1).1, (abs_le.1 e2).1, h.d01_le hd]

/-- **G (8.2)** with `2Δ` (G: `5Δ`): `|⟪η t, e₁⟫ - t| ≤ 2Δ`, by Cauchy–Schwarz on both legs:
`⟪η t, e₁⟫ ≤ |η t| ≤ t + 2Δ` and `1 - ⟪η t, e₁⟫ ≤ |η t - e₁| ≤ 1 - t + 2Δ`. -/
theorem abs_horiz_sub_le (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) :
    |horiz (η t) - t| ≤ 2 * Δ := by
  have a1 := (abs_le.1 (h.abs_norm_sub_le hd t)).2
  have a2 := (abs_le.1 (h.abs_norm_sub_e₁_sub_le hd t)).2
  have b1 := horiz_le_norm hd (η t)
  have b2 := one_sub_horiz_le_norm hd (η t)
  rw [abs_le]
  constructor <;> linarith

/-- **G (8.2)** in the inner-product form of PLAN-G: `|⟪η t, e₁⟫ - t| ≤ 2Δ`. -/
theorem abs_inner_sub_le (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) :
    |inner ℝ (η t) (e₁ d) - t| ≤ 2 * Δ := by
  have := h.abs_horiz_sub_le hd t
  rwa [horiz_eq_inner] at this

/-- **G p. 12**: `dist(η t, [0, e₁]) ≤ √(3Δ)`. -/
theorem infDist_le_sqrt_three (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) :
    infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) ≤ Real.sqrt (3 * Δ) :=
  infDist_segment_le_sqrt hd (by linarith [h.nonneg]) (by linarith [h.le])
    (by linarith [h.norm_add_norm_sub_le hd t])

theorem sqrt_three_mul_le (Δ : ℝ) : Real.sqrt (3 * Δ) ≤ 2 * Real.sqrt Δ := by
  rw [Real.sqrt_mul (by norm_num)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- **G p. 12** (`M ≤ C√Δ`, pointwise): `dist(η t, [0, e₁]) ≤ 2√Δ`. -/
theorem infDist_le_sqrt (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) :
    infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) ≤ 2 * Real.sqrt Δ :=
  (h.infDist_le_sqrt_three hd t).trans (sqrt_three_mul_le Δ)

/-- **G p. 12** (`M ≤ C√Δ`): `M(η) = ⨆ t, dist(η t, [0, e₁]) ≤ √(3Δ)`. The left side is definitionally the frozen
`SmallParameterAllDim.STG.maxDev d η` (`Frozen/G/Defs/MaxDev.lean`). -/
theorem iSup_infDist_le_sqrt_three (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) :
    (⨆ t : unitInterval, infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))) ≤ Real.sqrt (3 * Δ) :=
  ciSup_le fun t => h.infDist_le_sqrt_three hd t

theorem iSup_infDist_le_sqrt (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) :
    (⨆ t : unitInterval, infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))) ≤ 2 * Real.sqrt Δ :=
  (h.iSup_infDist_le_sqrt_three hd).trans (sqrt_three_mul_le Δ)

/-- `dist(η t, [0, e₁]) ≤ M(η)` (the supremum is bounded: `infDist ≤ |η t| < 2`). -/
theorem infDist_le_iSup (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) :
    infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) ≤
      ⨆ s : unitInterval, infDist (η s) (segment ℝ (0 : Rd d) (e₁ d)) := by
  refine le_ciSup (f := fun s : unitInterval => infDist (η s) (segment ℝ (0 : Rd d) (e₁ d))) ⟨2, ?_⟩ t
  rintro _ ⟨s, rfl⟩
  calc infDist (η s) (segment ℝ (0 : Rd d) (e₁ d)) ≤ dist (η s) 0 :=
        infDist_le_dist_of_mem (left_mem_segment ℝ _ _)
    _ = ‖η s‖ := dist_zero_right _
    _ ≤ 2 := (h.norm_lt_two hd s).le

/-! ## Transverse oscillation (planar `ApproxGeod.abs_im_sub_le`, `maxDev_le_iSup_abs_im`, `norm_sub_le_two_mul`) -/

/-- `|η t - η s| ≤ |t - s| (1 + Δ) + Δ`. -/
theorem norm_sub_le (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (s t : unitInterval) :
    ‖η t - η s‖ ≤ |(t : ℝ) - s| * (1 + Δ) + Δ := by
  have e := h.err (η s) (η t) (h.norm_le_three hd s) (h.norm_le_three hd t)
  rw [h.geod s t, norm_sub_rev] at e
  have h1 := (abs_le.1 e).1
  have h2 : |(t : ℝ) - s| * D (0, e₁ d) ≤ |(t : ℝ) - s| * (1 + Δ) :=
    mul_le_mul_of_nonneg_left (h.d01_le hd) (abs_nonneg _)
  linarith

/-- `|η⊥(t) - η⊥(s)| ≤ 5 √(|t-s| Δ) + 8Δ` (port of the planar `ApproxGeod.abs_im_sub_le`). -/
theorem norm_transv_sub_le (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (s t : unitInterval) :
    ‖transv (η t) - transv (η s)‖ ≤ 5 * Real.sqrt (|(t : ℝ) - s| * Δ) + 8 * Δ := by
  have hΔ0 := h.nonneg
  have hΔ1 := h.le
  set Dt := |(t : ℝ) - s| with hDt
  have hD0 : 0 ≤ Dt := abs_nonneg _
  set X := |horiz (η t) - horiz (η s)|
  set Y := ‖transv (η t) - transv (η s)‖
  have hX0 : 0 ≤ X := abs_nonneg _
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hXY : X ^ 2 + Y ^ 2 = ‖η t - η s‖ ^ 2 := by
    rw [norm_sq_eq hd (η t - η s), HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.transv_sub, sq_abs]
  have hN := h.norm_sub_le hd s t
  have hN0 : 0 ≤ ‖η t - η s‖ := norm_nonneg _
  have hsq : ‖η t - η s‖ ^ 2 ≤ (Dt * (1 + Δ) + Δ) ^ 2 := pow_le_pow_left₀ hN0 hN 2
  have hX : Dt - 4 * Δ ≤ X := by
    have r1 := h.abs_horiz_sub_le hd t
    have r2 := h.abs_horiz_sub_le hd s
    have tri : |(t : ℝ) - s| ≤ |horiz (η t) - t| + |horiz (η t) - horiz (η s)| + |horiz (η s) - s| := by
      calc |(t : ℝ) - s| = |-(horiz (η t) - t) + (horiz (η t) - horiz (η s)) + (horiz (η s) - s)| := by
            ring_nf
        _ ≤ |-(horiz (η t) - t) + (horiz (η t) - horiz (η s))| + |horiz (η s) - s| := abs_add_le _ _
        _ ≤ |-(horiz (η t) - t)| + |horiz (η t) - horiz (η s)| + |horiz (η s) - s| := by
            gcongr; exact abs_add_le _ _
        _ = |horiz (η t) - t| + |horiz (η t) - horiz (η s)| + |horiz (η s) - s| := by rw [abs_neg]
    linarith
  have hDt1 : Dt ≤ 1 := by
    rw [hDt, abs_le]
    constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  rcases le_or_gt (4 * Δ) Dt with hcase | hcase
  · have hb0 : 0 ≤ Dt - 4 * Δ := by linarith
    have hXb : (Dt - 4 * Δ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hb0 hX 2
    have hab : (Dt * (1 + Δ) + Δ) ^ 2 - (Dt - 4 * Δ) ^ 2 =
        Δ * (Dt + 5) * (Dt * (2 + Δ) - 3 * Δ) := by ring
    have hpos : 0 ≤ Dt * (2 + Δ) - 3 * Δ := by nlinarith
    have hle2 : Dt * (2 + Δ) - 3 * Δ ≤ 3 * Dt := by nlinarith
    have hprod : Δ * (Dt + 5) * (Dt * (2 + Δ) - 3 * Δ) ≤ Δ * 6 * (3 * Dt) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hΔ0) hle2 hpos (by positivity)
    have hDΔ : 0 ≤ Dt * Δ := mul_nonneg hD0 hΔ0
    have hY2 : Y ^ 2 ≤ 25 * (Dt * Δ) := by nlinarith
    have hYs : Y ≤ Real.sqrt (25 * (Dt * Δ)) := (Real.le_sqrt hY0 (by positivity)).2 hY2
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25),
      show Real.sqrt 25 = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hYs
    have : 0 ≤ Real.sqrt (Dt * Δ) := Real.sqrt_nonneg _
    linarith
  · have hY_le_N : Y ≤ ‖η t - η s‖ := by nlinarith
    have : Dt * (1 + Δ) ≤ 4 * Δ * (1 + Δ) := mul_le_mul_of_nonneg_right hcase.le (by linarith)
    have : 0 ≤ Real.sqrt (Dt * Δ) := Real.sqrt_nonneg _
    nlinarith

/-- `M(η) ≤ sup_t |η⊥(t)| + 2Δ` (planar `ApproxGeod.maxDev_le_iSup_abs_im`, with `2Δ` for `3Δ`). -/
theorem iSup_infDist_le_iSup_transv (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) :
    (⨆ t : unitInterval, infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))) ≤
      (⨆ t : unitInterval, ‖transv (η t)‖) + 2 * Δ := by
  have hbdd : BddAbove (range fun t : unitInterval => ‖transv (η t)‖) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (HigherDimLFPP.Lower.norm_transv_le hd (η s)).trans (h.norm_lt_two hd s).le
  refine ciSup_le fun t => ?_
  have hmem := smul_e₁_mem_segment (d := d) (a := (t : ℝ)) ⟨t.2.1, t.2.2⟩
  have hsplit : η t - (t : ℝ) • e₁ d = (horiz (η t) - t) • e₁ d + transv (η t) := by
    rw [show transv (η t) = η t - horiz (η t) • e₁ d from rfl, sub_smul]
    abel
  calc infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) ≤ dist (η t) ((t : ℝ) • e₁ d) := infDist_le_dist_of_mem hmem
    _ = ‖η t - (t : ℝ) • e₁ d‖ := dist_eq_norm _ _
    _ ≤ ‖(horiz (η t) - t) • e₁ d‖ + ‖transv (η t)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = |horiz (η t) - t| + ‖transv (η t)‖ := by rw [norm_smul, norm_e₁_eq hd, mul_one, Real.norm_eq_abs]
    _ ≤ 2 * Δ + ⨆ t : unitInterval, ‖transv (η t)‖ :=
        add_le_add (h.abs_horiz_sub_le hd t) (le_ciSup hbdd t)
    _ = (⨆ t : unitInterval, ‖transv (η t)‖) + 2 * Δ := add_comm _ _

/-- `|η t - t e₁| ≤ 2(M + Δ)` (planar `ApproxGeod.norm_sub_le_two_mul`): for `w ∈ [0, e₁]`,
`|η t - t e₁| ≤ |η t - w| + ||w| - |η t|| + ||η t| - t| ≤ 2|η t - w| + 2Δ`; take `w` almost nearest. -/
theorem norm_sub_smul_le_two_mul (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval) :
    ‖η t - (t : ℝ) • e₁ d‖ ≤
      2 * ((⨆ s : unitInterval, infDist (η s) (segment ℝ (0 : Rd d) (e₁ d))) + Δ) := by
  have key : ∀ w ∈ segment ℝ (0 : Rd d) (e₁ d), ‖η t - (t : ℝ) • e₁ d‖ ≤ 2 * dist (η t) w + 2 * Δ := by
    intro w hw
    rw [segment_eq_image] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    simp only [smul_zero, zero_add]
    have hna : ‖a • e₁ d‖ = a := by rw [norm_smul, norm_e₁_eq hd, mul_one, Real.norm_eq_abs, abs_of_nonneg ha.1]
    have h1 : ‖η t - (t : ℝ) • e₁ d‖ ≤ ‖η t - a • e₁ d‖ + |a - t| := by
      calc ‖η t - (t : ℝ) • e₁ d‖ = ‖(η t - a • e₁ d) + (a - t) • e₁ d‖ := by
            rw [sub_smul]; congr 1; abel
        _ ≤ ‖η t - a • e₁ d‖ + ‖(a - t) • e₁ d‖ := norm_add_le _ _
        _ = ‖η t - a • e₁ d‖ + |a - t| := by rw [norm_smul, norm_e₁_eq hd, mul_one, Real.norm_eq_abs]
    have h2 : |a - t| ≤ ‖η t - a • e₁ d‖ + 2 * Δ := by
      have e1 : |a - ‖η t‖| ≤ ‖η t - a • e₁ d‖ := by
        have := abs_norm_sub_norm_le (a • e₁ d) (η t)
        rwa [hna, norm_sub_rev] at this
      have e2 := h.abs_norm_sub_le hd t
      calc |a - t| = |(a - ‖η t‖) + (‖η t‖ - t)| := by ring_nf
        _ ≤ |a - ‖η t‖| + |‖η t‖ - t| := abs_add_le _ _
        _ ≤ ‖η t - a • e₁ d‖ + 2 * Δ := add_le_add e1 e2
    rw [dist_eq_norm]
    linarith
  by_contra hcon
  have hcon := lt_of_not_ge hcon
  have hlt : infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) < (‖η t - (t : ℝ) • e₁ d‖ - 2 * Δ) / 2 := by
    have := h.infDist_le_iSup hd t
    linarith
  obtain ⟨w, hw, hwd⟩ := (infDist_lt_iff ⟨0, left_mem_segment ℝ _ _⟩).1 hlt
  have := key w hw
  linarith

/-- **The (4.3)-consequence used in the proof of Proposition 7.2** (G p. 19): if `3Δ < (√2 - 1)|η⊥(t)|`, then
`|η⊥(t)| < ⟪η t, e₁⟫` and `|η⊥(t)| < 1 - ⟪η t, e₁⟫` (so `0 < t < 1` and `t, 1 - t ≥ |v|` in G's coordinates). -/
theorem norm_transv_lt (hd : 1 ≤ d) (h : ApproxGeodRd d D η Δ) (t : unitInterval)
    (hM : 3 * Δ < (Real.sqrt 2 - 1) * ‖transv (η t)‖) :
    ‖transv (η t)‖ < horiz (η t) ∧ ‖transv (η t)‖ < 1 - horiz (η t) := by
  have hex : ‖η t‖ + ‖η t - e₁ d‖ - 1 < (Real.sqrt 2 - 1) * ‖transv (η t)‖ :=
    (h.norm_add_norm_sub_le hd t).trans_lt hM
  exact ⟨lt_horiz_of_excess_lt hd hex, lt_one_sub_horiz_of_excess_lt hd hex⟩

end ApproxGeodRd

end SmallParameterAllDim.G
