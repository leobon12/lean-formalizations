import PositiveQMetric.Interfaces.I03Inputs
import PositiveQMetric.S04.GaussianSetDistance

/-!
# The raw annular exponent for every fixed annulus and level (I03)

SV-04.9–SV-04.11 (Proposition 4.4, text lines 1038–1113) for the sharp model,
from PR-SV-04's proved results:

* `annularQ`, `annularQ_spec`, `eq_annularQ_of_tendsto` (SV-04.9);
* `generalAnnulusMedian_annularQ_limit` (SV-04.10–.11, every cube annulus of
  ratio `R ≤ 2r`, lower median);
* the remaining ratios `R > 2r` from the named input `S04LargeRatioAnnulusInput`;
* the level change from the median to every interior level by the Gaussian
  log-crossing concentration (SV-04.3), proved here for an arbitrary annulus.

The model adapter identifies the time-indexed sharp versions with the
library's dyadic realization at integer times.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric.Interfaces

open Assembly

/-- Time-indexed sharp versions restrict at integer times to the library's
coherent dyadic realization. -/
theorem i03_dyadicRealization {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {H : ℝ≥0 → Space d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (hH : ∀ t, IsSharpVersion P W K t (H t)) :
    IsDyadicRealization K.1 P W (fun n : ℕ => H (n : ℝ≥0)) where
  whiteNoise := hW
  band n := by
    have h := hH (n : ℝ≥0)
    simpa only [IsSharpVersion, dyadicScale, NNReal.coe_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow] using h

/-- SV-04.3, level change for an arbitrary fixed cube annulus: every interior
level of the sharp crossing is within `O(√(n+1))` (in log) of the lower median. -/
theorem i03_dyadic_level_change {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) (z : Space d) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    ∃ C : ℝ, ∀ n : ℕ,
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => acrossDist ξ (fun x => Y n x ω) z R r) (ENNReal.ofReal q)) -
        Real.log (generalAnnulusMedian P ξ Y z r R n)| ≤ C * Real.sqrt ((n : ℝ) + 1) := by
  have hd0 : 0 < d := by omega
  have hW := hY.whiteNoise
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hvers := bandVersion_of_dyadicRealization hY
  let Φ : (Space d → ℝ) → ℝ := fun φ => acrossDist ξ φ z R r
  have hLip : ∀ φ ψ : Space d → ℝ, Continuous φ → Continuous ψ → ∀ A : ℝ, 0 ≤ A →
      (∀ x ∈ cbox z R, |φ x - ψ x| ≤ A) → |Real.log (Φ φ) - Real.log (Φ ψ)| ≤ |ξ| * A :=
    isSupLipschitzOn_log_acrossDist ξ z hrR
  have hpos : ∀ φ : Space d → ℝ, Continuous φ → 0 < Φ φ :=
    fun φ hφ => acrossDist_pos hd0 hφ hr.le hrR
  let D : ℕ → Ω → ℝ := fun n ω => Φ fun x => Y (n + 1) x ω
  have hm : ∀ n, AEMeasurable (D n) P := fun n =>
    (measurable_of_logLipschitz_of_pos (hvers (n + 1)) (isCompact_cbox z R) hLip hpos).aemeasurable
  have hDpos : ∀ n, ∀ᵐ ω ∂P, 0 < D n ω := fun n =>
    ae_of_all _ fun ω => hpos _ ((hvers (n + 1)).continuous ω)
  have hc : 0 < ξ ^ 2 * Real.log 2 := by
    have := Real.log_pos one_lt_two
    positivity
  have htail : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |Real.log (D n ω) - ∫ ω, Real.log (D n ω) ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (ξ ^ 2 * Real.log 2 * ((n : ℝ) + 1))))) := by
    intro n t ht
    have hh := measure_abs_log_sub_ge_le_of_logLipschitz K.2 hW (by positivity)
      (inv_le_one₀ (by positivity) |>.mpr (one_le_pow₀ (by norm_num))) (hvers (n + 1))
      (isCompact_cbox z R) ξ hLip ht
    have hlog : Real.log (1 / ((2 : ℝ) ^ (n + 1))⁻¹) = ((n : ℝ) + 1) * Real.log 2 := by
      rw [one_div, inv_inv, Real.log_pow]
      push_cast
      ring
    have hden : 2 * ξ ^ 2 * (((n : ℝ) + 1) * Real.log 2) =
        2 * (ξ ^ 2 * Real.log 2 * ((n : ℝ) + 1)) := by ring
    rw [hlog, hden] at hh
    exact hh
  have hlev := log_quantile_levels_of_gaussian_mean_tail D hm hDpos hc
    (fun n => ∫ ω, Real.log (D n ω) ∂P) htail hq0 hq1 (v := 1 / 2) (by norm_num) (by norm_num)
  let C₀ := (quantileConst q + quantileConst (1 / 2)) * Real.sqrt (ξ ^ 2 * Real.log 2)
  have hC₀ : 0 ≤ C₀ := by
    have := quantileConst_nonneg q
    have := quantileConst_nonneg (1 / 2)
    positivity
  let e₀ := |Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => acrossDist ξ (fun x => Y 0 x ω) z R r) (ENNReal.ofReal q)) -
    Real.log (generalAnnulusMedian P ξ Y z r R 0)|
  have he₀ : 0 ≤ e₀ := abs_nonneg _
  refine ⟨C₀ + e₀, fun n => ?_⟩
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
    change e₀ ≤ _
    linarith
  · have h := hlev m
    have hs : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hs0 : 0 ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_nonneg _
    change |Real.log (LQGMetric.lowerQuantile (P.map (D m)) (ENNReal.ofReal q)) -
      Real.log (LQGMetric.lowerQuantile (P.map (D m)) (ENNReal.ofReal (1 / 2)))| ≤ _
    refine h.trans ?_
    change C₀ * Real.sqrt ((m : ℝ) + 1) ≤ (C₀ + e₀) * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)
    nlinarith [mul_le_mul_of_nonneg_left hs hC₀, mul_nonneg he₀ (Real.sqrt_nonneg
      (((m + 1 : ℕ) : ℝ) + 1))]

/-- SV-04.9–.11 for the sharp dyadic model: every fixed cube annulus
`B̄_R(z) \ B_r(z)` and every interior level has the annular exponent
`annularQ`. Ratios `R ≤ 2r` are PR-SV-04's proved theorem; ratios `R > 2r`
use the named input. -/
theorem i03_dyadic_annulus_limit (p : Parameters) (large : S04LargeRatioAnnulusInput p)
    (K : NoiseKernel p.d) (z : Space p.d) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ}
    {Y : ℕ → Space p.d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => acrossDist p.ξ.1 (fun x => Y n x ω) z R r) (ENNReal.ofReal q)) /
          Real.log 2 / n) atTop (𝓝 (-(1 - p.ξ.1 * annularQ K p.ξ.1))) := by
  have hmed : Tendsto (fun n : ℕ => Real.log (generalAnnulusMedian P p.ξ.1 Y z r R n) /
      Real.log 2 / n) atTop (𝓝 (-(1 - p.ξ.1 * annularQ K p.ξ.1))) := by
    by_cases h2 : R ≤ 2 * r
    · exact generalAnnulusMedian_annularQ_limit p.dimension K p.ξ.2 z hr hrR h2 hY
    · exact large K z r R hr (lt_of_not_ge h2) hY
  obtain ⟨C, hC⟩ := i03_dyadic_level_change p.dimension K p.ξ.2 z hr hrR hq0 hq1 hY
  exact normalized_limit_of_sqrt_log_error hC hmed

/-- Derivation of the intermediate statement `S04AnnularExponentInput` with
`Q_a = annularQ K ξ`, from PR-SV-04's results and the large-ratio input. -/
theorem i03_annularExponent_holds (p : Parameters) (large : S04LargeRatioAnnulusInput p) :
    S04AnnularExponentInput p := by
  intro Ω _ P W K H hW hH
  refine ⟨annularQ K p.ξ.1, fun A q hq0 hq1 => ?_⟩
  have hqtop : q ≠ ∞ := (hq1.trans ENNReal.one_lt_top).ne
  have hr0 : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqtop
  have hr1 : q.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hqtop ENNReal.one_ne_top).mpr hq1
    simpa using this
  have h := i03_dyadic_annulus_limit p large K A.center A.inner.2 A.lt hr0 hr1
    (i03_dyadicRealization hW hH)
  rw [ENNReal.ofReal_toReal hqtop] at h
  refine h.congr fun n => ?_
  rw [div_div]
  rfl

/-- Derivation of the intermediate statement `S06AnnularIdentificationInput`
from the `annularQ` identification input, using the uniqueness part of SV-04.9
(`eq_annularQ_of_tendsto`). -/
theorem i03_identification_holds (p : Parameters)
    (identification : S06AnnularQIdentificationInput p) :
    S06AnnularIdentificationInput p := by
  intro Ω _ P W K H hW hH Qa hQa hQ
  have hY := i03_dyadicRealization hW hH
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hlim : Tendsto (fun n : ℕ => crossingLogMedian P p.ξ.1 (fun n : ℕ => H (n : ℝ≥0)) n /
      Real.log 2 / n) atTop (𝓝 (-(1 - p.ξ.1 * Qa))) := by
    refine hQa.congr fun n => ?_
    rw [div_div, hhalf]
    rfl
  rw [eq_annularQ_of_tendsto p.dimension K p.ξ.2 hY hlim]
  exact identification K hQ

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i03_dyadic_level_change
#print axioms PositiveQMetric.Interfaces.i03_annularExponent_holds
#print axioms PositiveQMetric.Interfaces.i03_identification_holds
