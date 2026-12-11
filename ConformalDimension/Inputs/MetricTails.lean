import ConformalDimension.Inputs.AcrossLower
import ConformalDimension.Inputs.Dim2.SetDist
import ConformalDimension.Inputs.Dim2.Around
import HigherDimLQGMetric.Sharp.W2Around
import HigherDimLQGMetric.Sec10.Lemma101
import HigherDimLQGMetric.ShellDec.Tail
import HigherDimLQGMetric.Events.ScaledEvent
import LQGMetric.Papers.DFGPS.P3_10Moment

/-!
# Proposition 1.1 (iii) for strong metrics in every `d ≥ 2`: the metric tails (blueprint D §2, §7.8)

* `MetricTails d ξ Q D` (blueprint D §7.8, verbatim): the across lower tail, the crossing upper tail and the
  connection (around) upper tail, all superpolynomial, uniformly in the field, the center `z` and the scale `r`,
  normalized by the sharp normalizer `𝔰_r(z) = r^{ξQ} e^{ξ h_r(z)}` (`sNorm`).
* `sharpWeak_metricTails`: every sharp weak metric at `(ξ, Q)` with `ξ > 0`, `Q ≥ 0` in dimension `d ≥ 2` has them:
  the across lower tail is `across_lower_superpoly` (blueprint D Lemma 2.3, NEW); the upper tails are HDM's
  `setDist_upper_superpoly`, `around_upper_superpoly` for `d ≥ 3` and their relaxed copies
  (`ConformalDimension.Dim2`, ruling C5) for `d = 2` (blueprint D Lemma 2.4); Lemma A.1 is HDM's `lemmaA1`.
* `strong_metricTails : 2 ≤ d → 0 < ξ → √(2d) < Q → IsStrongExpMetric d ξ Q D → MetricTails d ξ Q D` (through
  `lemma101`).
* Moment corollaries (blueprint D Lemma 2.2): every negative moment of the normalized across distance and every
  positive moment of the normalized crossing and connection costs is bounded uniformly in `z` and `r`
  (`MetricTails.across_negMoment`, `MetricTails.cross_moment`, `MetricTails.around_moment`), via
  `LQGMetric.DFGPS.lintegral_rpow_le_of_tail`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ConformalDimension

open MeasureTheory Set
open HigherDimLQGMetric
open scoped ENNReal

open HigherDimLQGMetric in
/-- **Proposition 1.1 (iii)**, tail form (sharp normalizer `𝔰_r(z) = r^{ξQ} e^{ξ h_r(z)}`, uniform in `z`, `r`). -/
structure MetricTails (d : ℕ) (ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop where
  across_lower : ∀ a b : ℝ, 0 < a → a < b → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : HigherDimLFPP.Rd d,
      ∀ A : ℝ, 1 ≤ A →
      P {ω | acrossDist (D (h ω)) z (a * r) (b * r) <
        ENNReal.ofReal (A⁻¹ * sNorm ξ Q (h ω) r z)} ≤ ENNReal.ofReal (C * A ^ (-p))
  cross_upper : ∀ U K₁ K₂ : Set (HigherDimLFPP.Rd d), IsOpen U → IsConnected U →
    IsCompact K₁ → IsConnected K₁ → K₁.Nontrivial → IsCompact K₂ → IsConnected K₂ →
    K₂.Nontrivial → K₁ ⊆ U → K₂ ⊆ U → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : HigherDimLFPP.Rd d,
      ∀ A : ℝ, 1 ≤ A →
      P {ω | ENNReal.ofReal (A * sNorm ξ Q (h ω) r z) <
        setDistIn (D (h ω)) (affineSet r z U) (affineSet r z K₁) (affineSet r z K₂)} ≤
        ENNReal.ofReal (C * A ^ (-p))
  around_upper : ∀ a b : ℝ, 0 < a → a < b → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : HigherDimLFPP.Rd d,
      ∀ A : ℝ, 1 ≤ A →
      P {ω | ENNReal.ofReal (A * sNorm ξ Q (h ω) r z) < aroundDist (D (h ω)) z (a * r) (b * r)} ≤
        ENNReal.ofReal (C * A ^ (-p))

variable {d : ℕ}

/-- **Proposition 1.1 (iii)** for every sharp weak metric at `(ξ, Q)`, `ξ > 0`, `Q ≥ 0`, in every dimension
`d ≥ 2` (blueprint D, Lemmas 2.3 and 2.4). -/
theorem sharpWeak_metricTails (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    {D : DistRd d → ContMetric d} (hD : IsSharpWeakExpMetric d ξ Q D) : MetricTails d ξ Q D where
  across_lower a b ha hab p hp :=
    across_lower_superpoly (lemmaA1 (by omega)) hd hξ hQ hD ha hab hp
  cross_upper U K₁ K₂ hU hUc hK₁ hK₁c hK₁n hK₂ hK₂c hK₂n h₁ h₂ p hp := by
    have hC : ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
        ∀ 𝕣 : ℝ, 0 < 𝕣 → ∀ z : HigherDimLFPP.Rd d, ∀ A : ℝ, 1 ≤ A →
        P {ω | ENNReal.ofReal (A * 𝕣 ^ (ξ * Q) *
          Real.exp (ξ * sphereAvg (h ω) 𝕣 z)) <
          setDistIn (D (h ω)) (affineSet 𝕣 z U)
            (affineSet 𝕣 z K₁) (affineSet 𝕣 z K₂)} ≤
          ENNReal.ofReal (C * A ^ (-p)) := by
      rcases (show d = 2 ∨ 3 ≤ d by omega) with - | h3
      · exact Dim2.setDist_upper_superpoly (lemmaA1 (by omega)) hd hξ hQ hD hU hUc hK₁ hK₁c
          hK₁n hK₂ hK₂c hK₂n h₁ h₂ hp
      · exact setDist_upper_superpoly (lemmaA1 (by omega)) h3 hξ hQ hD hU hUc hK₁ hK₁c
          hK₁n hK₂ hK₂c hK₂n h₁ h₂ hp
    obtain ⟨C, hC⟩ := hC
    refine ⟨C, fun P _ h hh r hr z A hA => ?_⟩
    simpa only [sNorm, mul_assoc] using hC P h hh r hr z A hA
  around_upper a b ha hab p hp := by
    have hC : ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
        ∀ 𝕣 : ℝ, 0 < 𝕣 → ∀ z : HigherDimLFPP.Rd d, ∀ A : ℝ, 1 ≤ A →
        P {ω | ENNReal.ofReal (A * 𝕣 ^ (ξ * Q) *
          Real.exp (ξ * sphereAvg (h ω) 𝕣 z)) <
          aroundDist (D (h ω)) z (a * 𝕣) (b * 𝕣)} ≤
          ENNReal.ofReal (C * A ^ (-p)) := by
      rcases (show d = 2 ∨ 3 ≤ d by omega) with - | h3
      · exact Dim2.around_upper_superpoly (lemmaA1 (by omega)) hd hξ hQ hD ha hab hp
      · exact around_upper_superpoly (lemmaA1 (by omega)) h3 hξ hQ hD ha hab hp
    obtain ⟨C, hC⟩ := hC
    refine ⟨C, fun P _ h hh r hr z A hA => ?_⟩
    simpa only [sNorm, mul_assoc] using hC P h hh r hr z A hA

/-- **Proposition 1.1 (iii) for strong metrics** (packet P-TAILS item 3): for `d ≥ 2`, `ξ > 0`, `√(2d) < Q`, every
strong assignment has the metric tails of `MetricTails`. -/
theorem strong_metricTails {ξ Q : ℝ} {D : DistRd d → ContMetric d} :
    2 ≤ d → 0 < ξ → Real.sqrt (2 * d) < Q → IsStrongExpMetric d ξ Q D → MetricTails d ξ Q D :=
  fun hd hξ hQ hD =>
    sharpWeak_metricTails hd hξ ((Real.sqrt_nonneg _).trans hQ.le) (lemma101 hd hξ hD)

/-- The same for every `Q ≥ 0` (the proofs need no subcriticality). -/
theorem strong_metricTails_of_nonneg {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q) (hD : IsStrongExpMetric d ξ Q D) :
    MetricTails d ξ Q D :=
  sharpWeak_metricTails hd hξ hQ (lemma101 hd hξ hD)

/-! ### Moments (blueprint D, Lemma 2.2) -/

/-- **Lemma 2.2**, in the form used here: a tail `P[ofReal t < X] ≤ C t^{-(p+1)}` for `t ≥ 1` bounds the `p`-th
moment by `momBd p (p + 1) (max C 0) 1` (DFGPS's `lintegral_rpow_le_of_tail` with `t₀ = 1`, `a = p + 1`). -/
theorem lintegral_rpow_le_of_tail_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞) {p C : ℝ} (hp : 0 < p)
    (hT : ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal t < X ω} ≤
      ENNReal.ofReal (C * t ^ (-(p + 1)))) :
    ∫⁻ ω, X ω ^ p ∂P ≤ ENNReal.ofReal (LQGMetric.DFGPS.momBd p (p + 1) (max C 0) 1) := by
  refine LQGMetric.DFGPS.lintegral_rpow_le_of_tail P X hp (by linarith only) (le_max_right _ _)
    le_rfl fun t ht => (hT t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (zero_le_one.trans ht) _)

/-- If `ofReal t < ofReal s / Y` with `t, s > 0`, then `Y < ofReal (t⁻¹ * s)`. -/
theorem lt_ofReal_inv_mul_of_lt_div {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {Y : ℝ≥0∞}
    (h : ENNReal.ofReal t < ENNReal.ofReal s / Y) : Y < ENNReal.ofReal (t⁻¹ * s) := by
  by_contra hY
  have hle : ENNReal.ofReal (t⁻¹ * s) ≤ Y := le_of_not_gt hY
  have hpos : 0 < t⁻¹ * s := mul_pos (inv_pos.2 ht) hs
  have h1 : ENNReal.ofReal s / Y ≤ ENNReal.ofReal s / ENNReal.ofReal (t⁻¹ * s) :=
    ENNReal.div_le_div_left hle _
  have h2 : ENNReal.ofReal s / ENNReal.ofReal (t⁻¹ * s) = ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_div_of_pos hpos]
    congr 1
    field_simp
  exact absurd (h.trans_le (h1.trans h2.le)) (lt_irrefl _)

/-- If `ofReal t < Y / ofReal s` with `t ≥ 0`, `s > 0`, then `ofReal (t * s) < Y`. -/
theorem ofReal_mul_lt_of_lt_div {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) {Y : ℝ≥0∞}
    (h : ENNReal.ofReal t < Y / ENNReal.ofReal s) : ENNReal.ofReal (t * s) < Y := by
  have hq0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hqt : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_mul ht]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl hq0) (Or.inl hqt)).1 h

/-- **Negative moments of the normalized across distance** (blueprint D Lemma 2.2 with the first bound of
Proposition 2.1 (d)): `E[(𝔰_r(z) / D_h(across A_{ar,br}(z)))^p] ≤ C`, uniformly in `h`, `z`, `r`. -/
theorem MetricTails.across_negMoment {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hT : MetricTails d ξ Q D) {a b : ℝ} (ha : 0 < a) (hab : a < b) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : HigherDimLFPP.Rd d,
      ∫⁻ ω, (ENNReal.ofReal (sNorm ξ Q (h ω) r z) /
        acrossDist (D (h ω)) z (a * r) (b * r)) ^ p ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C₀, hC₀⟩ := hT.across_lower a b ha hab (p + 1) (by linarith only [hp])
  refine ⟨LQGMetric.DFGPS.momBd p (p + 1) (max C₀ 0) 1, ?_⟩
  intro Ω _ P _ h hh r hr z
  refine lintegral_rpow_le_of_tail_one P _ hp fun t ht => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (hC₀ P h hh r hr z t ht)
  exact lt_ofReal_inv_mul_of_lt_div (zero_lt_one.trans_le ht) (sNorm_pos ξ Q (h ω) hr z) hω

/-- **Positive moments of the normalized crossing cost** (blueprint D Lemma 2.2 with the second bound of
Proposition 2.1 (d)): `E[(D_h(z + rK₁, z + rK₂; z + rU) / 𝔰_r(z))^p] ≤ C`, uniformly in `h`, `z`, `r`. -/
theorem MetricTails.cross_moment {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hT : MetricTails d ξ Q D) {U K₁ K₂ : Set (HigherDimLFPP.Rd d)} (hU : IsOpen U)
    (hUc : IsConnected U) (hK₁ : IsCompact K₁) (hK₁c : IsConnected K₁) (hK₁n : K₁.Nontrivial)
    (hK₂ : IsCompact K₂) (hK₂c : IsConnected K₂) (hK₂n : K₂.Nontrivial) (h₁ : K₁ ⊆ U)
    (h₂ : K₂ ⊆ U) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : HigherDimLFPP.Rd d,
      ∫⁻ ω, (setDistIn (D (h ω)) (affineSet r z U) (affineSet r z K₁) (affineSet r z K₂) /
        ENNReal.ofReal (sNorm ξ Q (h ω) r z)) ^ p ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C₀, hC₀⟩ := hT.cross_upper U K₁ K₂ hU hUc hK₁ hK₁c hK₁n hK₂ hK₂c hK₂n h₁ h₂ (p + 1)
    (by linarith only [hp])
  refine ⟨LQGMetric.DFGPS.momBd p (p + 1) (max C₀ 0) 1, ?_⟩
  intro Ω _ P _ h hh r hr z
  refine lintegral_rpow_le_of_tail_one P _ hp fun t ht => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (hC₀ P h hh r hr z t ht)
  exact ofReal_mul_lt_of_lt_div (zero_le_one.trans ht) (sNorm_pos ξ Q (h ω) hr z) hω

/-- **Positive moments of the normalized connection cost** (blueprint D Lemma 2.2 with the third bound of
Proposition 2.1 (d)): `E[(aroundDist(D_h; z, ar, br) / 𝔰_r(z))^p] ≤ C`, uniformly in `h`, `z`, `r`. -/
theorem MetricTails.around_moment {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hT : MetricTails d ξ Q D) {a b : ℝ} (ha : 0 < a) (hab : a < b) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : HigherDimLFPP.Rd d,
      ∫⁻ ω, (aroundDist (D (h ω)) z (a * r) (b * r) /
        ENNReal.ofReal (sNorm ξ Q (h ω) r z)) ^ p ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C₀, hC₀⟩ := hT.around_upper a b ha hab (p + 1) (by linarith only [hp])
  refine ⟨LQGMetric.DFGPS.momBd p (p + 1) (max C₀ 0) 1, ?_⟩
  intro Ω _ P _ h hh r hr z
  refine lintegral_rpow_le_of_tail_one P _ hp fun t ht => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (hC₀ P h hh r hr z t ht)
  exact ofReal_mul_lt_of_lt_div (zero_le_one.trans ht) (sNorm_pos ξ Q (h ω) hr z) hω

end ConformalDimension
