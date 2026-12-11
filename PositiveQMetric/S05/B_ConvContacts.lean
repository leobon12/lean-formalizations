import PositiveQMetric.S05.B_SharpContacts
import PositiveQMetric.S05.FieldSplit
import PositiveQMetric.S04.StationaryQuantiles
import PositiveQMetric.Prelim.E21StationaryCoupling

/-!
# Lemma 5.1 (SV-05.3) for the actual convolution field (second prover, round 2)

The four numerical inputs of PR-SV-05's `exists_joint_contact_subsequence` for the stationary
convolution field `X_n = H_{0,∞} * ρ_(2^-n)` (`convField`): its point quantiles
`b_n = pointQuantile P X ξ q n` and low wide-shell quantiles `c_n = lowCrossingQuantile P X ξ p₀ R n`.

The tool is a transfer from the sharp field. E-21's landed (2.15)
(`stationary_sharp_coupling`) is S04's `E21RegularizationCouplingInput`, so S04's committed
`stationary_bounded_shift_approximation` and `approximated_functional_quantile_comparison`
(Lemma 2.7's mechanism, `functional_quantile_of_field_error`) compare every fixed-level
quantile of a positive log-Lipschitz functional of `X_n` with that of `H_(n+1)`, within
`O(√(n+1))` in log. SV-04.4's sharp short shift (`sharp_functional_quantile_short_shift`) moves
`H_(n+1)` to `H_n`. So (`B_conv_quantile_near_sharp`):
`|log q(Φ(X_n)) − log q(Φ(H_n))| ≤ C√(n+1)`. Then

* `annularQuantileRate_conv` (Proposition 4.4 for the convolution field) from
  `annularQuantileRate_sharp`, with the same exponent `Q_a = annularQ K ξ`;
* `upperPointRate_conv` (Lemma 4.1) from `upperPointRate_sharp`;
* `pointQuantileSlowChange_conv` (Lemma 4.2, (4.6)) from `pointQuantileSlowChange_sharp`;
* `pointMomentGrowth_of` (Lemma 4.5) from `SV04PointMomentsInput` — (4.10) for the
  convolution field, which stays NAMED (§4 has not landed it);
* `exists_joint_contact_subsequence_conv` (SV-05.3).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- E-21's (2.15) is S04's `E21RegularizationCouplingInput` for the actual fields. -/
theorem B_regularizationCoupling_conv [NeZero d] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) :
    E21RegularizationCouplingInput P ρ Fd (fun n : ℕ => Hs (n : ℝ≥0)) :=
  stationary_sharp_coupling K ρ hW hF (fun n => hH (n : ℝ≥0))

/-- **Convolution versus sharp quantiles** of any positive functional whose logarithm is
`|ξ|`-Lipschitz for the sup norm on a compact set: within `C√(n+1)` in log, every `n`. -/
theorem B_conv_quantile_near_sharp [NeZero d] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {V : Set (Space d)} (hV : IsCompact V) {ξ : ℝ} (hξ : 0 < ξ) (Φ : (Space d → ℝ) → ℝ)
    (hΦ : HigherDimLQGMetric.DGZ.IsSupLipschitzOn V |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ, Continuous φ → 0 < Φ φ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ (convField ρ Fd n ω))
          (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => Hs (n : ℝ≥0) z ω)
          (ENNReal.ofReal q))| ≤ C * Real.sqrt ((n : ℝ) + 1) := by
  obtain ⟨R, hR⟩ := hV.isBounded.subset_closedBall (0 : Space d)
  set R' := max R 0 with hR'
  have hVR : V ⊆ HigherDimLFPP.Osc.box (0 : Space d) R' := by
    intro z hz i
    have h1 := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at h2
    simp only [PiLp.zero_apply, sub_zero]
    exact h2.trans (h1.trans (le_max_left _ _))
  have hHn : ∀ n : ℕ, IsSharpVersion P W K (n : ℝ≥0) ((fun n : ℕ => Hs (n : ℝ≥0)) n) :=
    fun n => hH (n : ℝ≥0)
  have happrox := stationary_bounded_shift_approximation hW K ρ hHn
    (B_regularizationCoupling_conv hW K hH hF ρ) (le_max_right R 0)
  obtain ⟨C₁, hC₁, h1⟩ := approximated_functional_quantile_comparison hW K hHn
    (fun u : Icc (0 : ℝ≥0) 1 => fun n z ω => stationaryField ρ ((n : ℝ≥0) + u) (Fd ω) z)
    (fun _ _ ω => continuous_stationaryField ρ _ _)
    (fun _ _ z => (ContinuousMap.measurable_eval z).comp
      ((measurable_mollifiedField ρ _).comp hF.measurable))
    happrox hV hVR hξ Φ hΦ hpos hq0 hq1
  obtain ⟨C₂, hC₂, h2⟩ := sharp_functional_quantile_short_shift K hV hξ Φ hΦ hpos hq0 hq1
  refine ⟨C₁ + C₂ * Real.sqrt 2, by positivity, fun n => ?_⟩
  set tag : Icc (0 : ℝ≥0) 1 := ⟨0, le_refl 0, zero_le_one⟩ with htag
  have e1 := h1 tag n
  have e2 := h2 hW (fun n : ℕ => Hs (n : ℝ≥0)) hHn n (n + 1) (Nat.lt_succ_self n)
  have hfun : (fun ω => Φ fun z => stationaryField ρ ((n : ℝ≥0) + (tag : ℝ≥0)) (Fd ω) z) =
      fun ω => Φ (convField ρ Fd n ω) := by
    funext ω
    simp only [htag, add_zero]
    rfl
  rw [hfun] at e1
  have hs : Real.sqrt (((n + 1 - n : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) ≤
      Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) := by
    have he : n + 1 - n = 1 := by omega
    rw [he]
    simp only [Nat.cast_one, one_mul, Nat.cast_add]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
  have e2' := e2.trans (mul_le_mul_of_nonneg_left hs hC₂.le)
  have htri := abs_sub_le
    (Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ (convField ρ Fd n ω))
      (ENNReal.ofReal q)))
    (Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z =>
      (fun n : ℕ => Hs (n : ℝ≥0)) (n + 1) z ω) (ENNReal.ofReal q)))
    (Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => Hs (n : ℝ≥0) z ω)
      (ENNReal.ofReal q)))
  have hsq : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
  calc _ ≤ _ := htri
    _ ≤ C₁ * Real.sqrt ((n : ℝ) + 1) + C₂ * (Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1)) :=
        add_le_add e1 e2'
    _ = (C₁ + C₂ * Real.sqrt 2) * Real.sqrt ((n : ℝ) + 1) := by ring

/-- **`AnnularQuantileRateInput` for the convolution field** (Proposition 4.4), with the same
annular exponent `Q_a = annularQ K ξ` as the sharp field. -/
theorem annularQuantileRate_conv [NeZero d] (hd : 3 ≤ d) {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    AnnularQuantileRateInput (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
      (1 - xi * annularQ K xi) := by
  have hd0 : 0 < d := by omega
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hRR : (R : ℝ) < 2 * R := by linarith
  obtain ⟨C, hC, hcmp⟩ := B_conv_quantile_near_sharp hW K hH hF ρ
    (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space d) (2 * R)) hxi
    (fun φ => HigherDimLQGMetric.DGZ.acrossDist xi φ 0 (2 * R) R)
    (HigherDimLQGMetric.DGZ.isSupLipschitzOn_log_acrossDist xi 0 hRR)
    (fun φ hφ => HigherDimLQGMetric.DGZ.acrossDist_pos hd0 hφ hR0.le hRR) hp₀ hp₁
  have hsharp := annularQuantileRate_sharp hd hW K hH hxi hR hp₀ hp₁
  have ha : Tendsto (fun n : ℕ => Real.log (lowCrossingQuantile P (sharpX hH) xi p₀ R n) /
      Real.log 2 / n) atTop (𝓝 (-(1 - xi * annularQ K xi))) := by
    refine hsharp.congr fun n => ?_
    rw [div_div, mul_comm]
  have h := normalized_limit_of_sqrt_log_error
    (a := fun n => Real.log (lowCrossingQuantile P (sharpX hH) xi p₀ R n))
    (b := fun n => Real.log (lowCrossingQuantile P (convField ρ Fd) xi p₀ R n))
    (C := C) (fun n => hcmp n) ha
  refine h.congr fun n => ?_
  rw [div_div, mul_comm]

/-- **`UpperPointRateInput` for the convolution field** (Lemma 4.1 and (4.3)), with
`χ_p = -γ_p`, `γ_p = upperPointExponent` of the convolution field. -/
theorem upperPointRate_conv [NeZero d] (hd : 3 ≤ d) {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {xi : ℝ} (hxi : 0 < xi) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    UpperPointRateInput (pointQuantile P (convField ρ Fd) xi q)
      (-upperPointExponent P (convField ρ Fd) xi q) := by
  have hcube : HigherDimLFPP.cube d ⊆ cbox (0 : Space d) 2 := by
    rw [HigherDimLFPP.DGZ.cube_eq_obox]
    exact HigherDimLFPP.DGZ.obox_subset_cbox 0 2
  have hjoin := HigherDimLFPP.pcwJoined_cube d
  have hxy : (0 : Space d) ≠ HigherDimLFPP.e₁ d := Ne.symm (HigherDimLFPP.e₁_ne_zero (by omega))
  obtain ⟨C, hC, hcmp⟩ := B_conv_quantile_near_sharp hW K hH hF ρ
    (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space d) 2) hxi
    (fun φ => HigherDimLFPP.lfppDistOn xi φ (HigherDimLFPP.cube d) 0 (HigherDimLFPP.e₁ d))
    (HigherDimLQGMetric.DGZ.isSupLipschitzOn_log_lfppDistOn xi hjoin.mem_left _ hcube)
    (fun _ hφ => HigherDimLFPP.lfppDistOn_pos hφ hxy hjoin) hq0 hq1
  obtain ⟨⟨D, hD⟩, -⟩ := upperPointRate_sharp hd hW K hH hxi hq0 hq1
  have hL0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨⟨D + C * Real.sqrt 2 / Real.log 2, fun n => ?_⟩, ?_⟩
  · have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_mul, div_zero, abs_zero]
      positivity
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnL : 0 < (n : ℝ) * Real.log 2 := by positivity
      set a := Real.log (pointQuantile P (sharpX hH) xi q n) with ha
      set b := Real.log (pointQuantile P (convField ρ Fd) xi q n) with hb
      have hd' : |a / ((n : ℝ) * Real.log 2)| ≤ D := hD n
      have hca : |b - a| ≤ C * Real.sqrt ((n : ℝ) + 1) := hcmp n
      have hsq : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * n := by
        have h : (n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
        calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (2 * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt h
          _ = Real.sqrt 2 * n := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have h1 : |b / (n * Real.log 2)| ≤ |a / (n * Real.log 2)| + |b - a| / (n * Real.log 2) := by
        rw [← abs_of_pos hnL, ← abs_div, abs_of_pos hnL]
        calc |b / (n * Real.log 2)| = |a / (n * Real.log 2) + (b - a) / (n * Real.log 2)| := by
              congr 1; field_simp; ring
          _ ≤ _ := abs_add_le _ _
      have h2 : |b - a| / (n * Real.log 2) ≤ C * Real.sqrt 2 / Real.log 2 := by
        rw [div_le_div_iff₀ hnL hL0]
        calc |b - a| * Real.log 2 ≤ C * Real.sqrt ((n : ℝ) + 1) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hca hL0.le
          _ ≤ C * (Real.sqrt 2 * n) * Real.log 2 := by gcongr
          _ = C * Real.sqrt 2 * (n * Real.log 2) := by ring
      linarith
  · rw [neg_neg, upperPointExponent]
    congr 1
    funext n
    rw [div_div, mul_comm]

/-- **`PointQuantileSlowChangeInput` for the convolution field** (Lemma 4.2, (4.6)). -/
theorem pointQuantileSlowChange_conv [NeZero d] (hd : 3 ≤ d) {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {xi : ℝ} (hxi : 0 < xi) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    PointQuantileSlowChangeInput (pointQuantile P (convField ρ Fd) xi q) := by
  have hcube : HigherDimLFPP.cube d ⊆ cbox (0 : Space d) 2 := by
    rw [HigherDimLFPP.DGZ.cube_eq_obox]
    exact HigherDimLFPP.DGZ.obox_subset_cbox 0 2
  have hjoin := HigherDimLFPP.pcwJoined_cube d
  have hxy : (0 : Space d) ≠ HigherDimLFPP.e₁ d := Ne.symm (HigherDimLFPP.e₁_ne_zero (by omega))
  obtain ⟨C, hC, hcmp⟩ := B_conv_quantile_near_sharp hW K hH hF ρ
    (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space d) 2) hxi
    (fun φ => HigherDimLFPP.lfppDistOn xi φ (HigherDimLFPP.cube d) 0 (HigherDimLFPP.e₁ d))
    (HigherDimLQGMetric.DGZ.isSupLipschitzOn_log_lfppDistOn xi hjoin.mem_left _ hcube)
    (fun _ hφ => HigherDimLFPP.lfppDistOn_pos hφ hxy hjoin) hq0 hq1
  obtain ⟨Cs, hCs, hslow⟩ := pointQuantileSlowChange_sharp hd hW K hH hxi hq0 hq1
  refine ⟨2 * C + Cs, by positivity, fun j n hjn => ?_⟩
  have hn := hcmp n
  have hj := hcmp j
  have hs := hslow j n hjn
  set bn := Real.log (pointQuantile P (convField ρ Fd) xi q n)
  set bj := Real.log (pointQuantile P (convField ρ Fd) xi q j)
  set an := Real.log (pointQuantile P (sharpX hH) xi q n)
  set aj := Real.log (pointQuantile P (sharpX hH) xi q j)
  have hn' : |bn - an| ≤ C * Real.sqrt ((n : ℝ) + 1) := hn
  have hj' : |bj - aj| ≤ C * Real.sqrt ((j : ℝ) + 1) := hj
  set S := Real.sqrt (((n - j : ℕ) : ℝ) * ((n : ℝ) + 1))
  have hk : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - j by omega)
  have hSn : Real.sqrt ((n : ℝ) + 1) ≤ S :=
    Real.sqrt_le_sqrt (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
  have hjn' : ((j : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have : (j : ℝ) ≤ n := by exact_mod_cast hjn.le
    linarith
  have hSj : Real.sqrt ((j : ℝ) + 1) ≤ S := (Real.sqrt_le_sqrt hjn').trans hSn
  have e1 : |bn - bj| ≤ |bn - an| + |an - aj| + |aj - bj| := by
    have := abs_sub_le bn an bj
    have := abs_sub_le an aj bj
    linarith
  rw [abs_sub_comm aj bj] at e1
  calc |bn - bj| ≤ C * Real.sqrt ((n : ℝ) + 1) + Cs * S + C * Real.sqrt ((j : ℝ) + 1) := by
        linarith
    _ ≤ C * S + Cs * S + C * S := by gcongr
    _ = (2 * C + Cs) * S := by ring

/-- **`PointMomentGrowthInput` from (4.10)** for any measurable cutoff field `Y`. -/
theorem pointMomentGrowth_of (hd : 3 ≤ d) {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → C(Space d, ℝ)) (hY : ∀ n, Measurable (Y n))
    {xi Q : ℝ} (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hmom : SV04PointMomentsInput P xi Q Y G)
    {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * Q / xi) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    PointMomentGrowthInput (pointQuantile P Y xi q)
      (s04PointMomentMaximum P xi Y p G hG) (1 - xi * Q) p q := by
  refine ⟨fun n => ?_, fun δ hδ => ?_⟩
  · have h := s04_pointQuantile_le_momentMaximum hd P xi Q Y hY G hG href hmom hp hpQ hq0 hq1 n
    have hpos : 0 < (1 - q) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
    calc (1 - q) ^ (1 / p) * pointQuantile P Y xi q n
        ≤ (1 - q) ^ (1 / p) * (((1 - q) ^ (1 / p))⁻¹ * s04PointMomentMaximum P xi Y p G hG n) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = s04PointMomentMaximum P xi Y p G hG n := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  · obtain ⟨C, hC, hbound⟩ := hmom p hp hpQ δ hδ
    refine ⟨C, hC, fun n => ?_⟩
    unfold s04PointMomentMaximum
    refine Finset.sup'_le hG _ fun g hg => ?_
    refine (hbound n g hg).2.trans (le_of_eq ?_)
    congr 2
    ring

/-- **SV-05.3 (Lemma 5.1, (5.4)) for the actual convolution field.** One strictly increasing
contact sequence along which `C_N = c_N` for the convolution crossing envelope, and both point
envelopes of the convolution field have exponent `γ_p = -χ_p`. Only input:
`SV04PointMomentsInput` ((4.10)) for the convolution field at `Q_p = (1 + γ_p)/ξ` (by S03's
landed `point_exponent_eq_unconditional`, this `Q_p` is the paper's `Q(ξ)`). -/
theorem exists_joint_contact_subsequence_conv [NeZero d] (hd : 3 ≤ d) {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hmom : SV04PointMomentsInput P xi
      ((1 + upperPointExponent P (convField ρ Fd) xi q) / xi) (convField ρ Fd) G)
    {p : ℝ} (hp : 0 < p)
    (hpQ : p < 2 * ((1 + upperPointExponent P (convField ρ Fd) xi q) / xi) / xi)
    {eta etaP : ℝ} (heta : 0 < eta) (hetaP : 0 < etaP) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      (∀ a, crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) xi p₀ R)
          ((1 - xi * annularQ K xi) - eta) (N a) =
        lowCrossingQuantile P (convField ρ Fd) xi p₀ R (N a)) ∧
      Tendsto (fun a => Real.log (pointQuantile P (convField ρ Fd) xi q (N a)) /
          ((N a : ℝ) * Real.log 2)) atTop
        (𝓝 (upperPointExponent P (convField ρ Fd) xi q)) ∧
      Tendsto (fun a => Real.log (pointMomentEnvelope
          (s04PointMomentMaximum P xi (convField ρ Fd) p G hG)
          (-upperPointExponent P (convField ρ Fd) xi q) etaP (N a)) /
          ((N a : ℝ) * Real.log 2)) atTop
        (𝓝 (upperPointExponent P (convField ρ Fd) xi q)) := by
  have hd0 : 0 < d := by omega
  have hXm : ∀ n, Measurable (convField ρ Fd n) := fun n =>
    (measurable_mollifiedField ρ _).comp hF.measurable
  set γ := upperPointExponent P (convField ρ Fd) xi q with hγ
  have hχ : 1 - xi * ((1 + γ) / xi) = -γ := by field_simp; ring
  have hc : ∀ n, 0 < lowCrossingQuantile P (convField ρ Fd) xi p₀ R n :=
    fun n => lowCrossingQuantile_pos hd0 P (convField ρ Fd) hXm xi hp₀ hp₁ hR n
  have hb : ∀ n, 0 < pointQuantile P (convField ρ Fd) xi q n :=
    point_quantile_pos hd P (convField ρ Fd) hXm xi q hq0 hq1
  have hmg := pointMomentGrowth_of hd (convField ρ Fd) hXm G hG href hmom hp hpQ hq0 hq1
  rw [hχ] at hmg
  have hA : ∀ n, 0 < s04PointMomentMaximum P xi (convField ρ Fd) p G hG n := by
    intro n
    have h1 := hmg.1 n
    have hpos : 0 < (1 - q) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
    have := mul_pos hpos (hb n)
    linarith
  have h := exists_joint_contact_subsequence hc hb hA heta hetaP hp hq1
    (annularQuantileRate_conv hd hW K hH hF ρ hxi hR hp₀ hp₁)
    (upperPointRate_conv hd hW K hH hF ρ hxi hq0 hq1)
    (pointQuantileSlowChange_conv hd hW K hH hF ρ hxi hq0 hq1) hmg
  simpa only [neg_neg] using h

end PositiveQMetric

#print axioms PositiveQMetric.B_conv_quantile_near_sharp
#print axioms PositiveQMetric.annularQuantileRate_conv
#print axioms PositiveQMetric.upperPointRate_conv
#print axioms PositiveQMetric.pointQuantileSlowChange_conv
#print axioms PositiveQMetric.pointMomentGrowth_of
#print axioms PositiveQMetric.exists_joint_contact_subsequence_conv
