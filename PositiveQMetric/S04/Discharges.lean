import PositiveQMetric.S04.PointMomentsMain
import PositiveQMetric.S04.CutoffInvarianceGeneral
import PositiveQMetric.S04.StationaryConcentration
import PositiveQMetric.Prelim.E21LocalSupMomentBridge
import PositiveQMetric.Prelim.E21StationaryPointVariance
import PositiveQMetric.Prelim.E21StationaryMoment
import PositiveQMetric.Prelim.E21StationaryCoupling
import PositiveQMetric.S03.Unconditional
import PositiveQMetric.S03.SharedExponent

/-!
# §4 for the actual fields: the named §2/§3 inputs discharged

The five §2 inputs of `S04/Inputs.lean` hold for F-0's fields, by landed E-21 theorems:

* `StationaryPointVarianceInput` — `stationary_point_variance` (E-21);
* `E21StationaryCompactSupInput` — `stationary_field_exp_sup_abs` (Lemma 2.5(1));
* `E21RegularizationCouplingInput` — `stationary_sharp_coupling` (Lemma 2.6, (2.15));
* `E21LocalSupMomentInput` — `local_sup_moment_sharp_stationary` (Lemma 2.5(2), (2.13));
* `E21TerminalGlobalSupInput` — from Lemma 2.5(1) on a cube (`sup X ≤ sup |X|`).

§3's three abstract field inputs are no longer needed: S03's
`good_mesh_event_unconditional` gives (3.4) for F-0's fields. The finiteness of the
point exponent (bounded normalized logarithms of `b_n(q)`) follows from S03's proved
Lemma 2.7 comparison and the elementary growth of the pinned median.

Consequently the convolution-model statements of SV-04.3–04.4 (concentration),
(4.6)–(4.7), SV-04.11 (every annulus, every level) and SV-04.15 ((4.10)) hold for the
actual field with no named input. Paper §4, source text lines 1000–1178.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ (lsph SmallClusters)

namespace PositiveQMetric

section Inputs

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- `StationaryPointVarianceInput` holds (E-21). -/
theorem stationaryPointVarianceInput_holds (K : NoiseKernel d) (ρ : Mollifier d) :
    StationaryPointVarianceInput K ρ :=
  stationary_point_variance K ρ

/-- `E21StationaryCompactSupInput` holds (Lemma 2.5(1), E-21). -/
theorem e21StationaryCompactSupInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (ρ : Mollifier d) {Hfine : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) :
    E21StationaryCompactSupInput P ρ Hfine :=
  stationary_field_exp_sup_abs K ρ hW hF

/-- `E21RegularizationCouplingInput` holds (Lemma 2.6, (2.15), E-21). -/
theorem e21RegularizationCouplingInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (ρ : Mollifier d) {Hfine : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) {H : ℕ → Space d → Ω → ℝ}
    (hH : ∀ n : ℕ, IsSharpVersion P W K (n : ℝ≥0) (H n)) :
    E21RegularizationCouplingInput P ρ Hfine H :=
  stationary_sharp_coupling K ρ hW hF hH

/-- `E21LocalSupMomentInput` holds (Lemma 2.5(2), (2.13), E-21). -/
theorem e21LocalSupMomentInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (ρ : Mollifier d) {Hfine : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) {H : ℕ → Space d → Ω → ℝ}
    (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k)) :
    E21LocalSupMomentInput P H (fun k z ω => stationaryField ρ (k : ℝ≥0) (Hfine ω) z) :=
  local_sup_moment_sharp_stationary K ρ hW hF hH

/-- `E21TerminalGlobalSupInput` holds: Lemma 2.5(1) on the cube, since
`sup X ≤ sup |X|`. -/
theorem e21TerminalGlobalSupInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (ρ : Mollifier d) {Hfine : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) :
    E21TerminalGlobalSupInput P (fun k z ω => stationaryField ρ (k : ℝ≥0) (Hfine ω) z) := by
  intro R hR u hu
  obtain ⟨C, hC, h⟩ := stationary_field_exp_sup_abs K ρ hW hF (Osc.box (0 : Space d) R)
    (Osc.isCompact_box _ _).isBounded u hu
  refine ⟨C, hC, fun n => ?_⟩
  obtain ⟨hi, hle⟩ := h n
  haveI : CompactSpace (Osc.box (0 : Space d) R) :=
    isCompact_iff_compactSpace.mp (Osc.isCompact_box _ _)
  have hpt : ∀ ω, Real.exp (u * ⨆ z : Osc.box (0 : Space d) R,
      stationaryField ρ (n : ℝ≥0) (Hfine ω) z) ≤ Real.exp (u * ⨆ z : Osc.box (0 : Space d) R,
      |stationaryField ρ (n : ℝ≥0) (Hfine ω) z|) := by
    intro ω
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu.le
    exact ciSup_mono (isCompact_range ((continuous_abs.comp
      (continuous_stationaryField ρ _ _)).comp continuous_subtype_val)).bddAbove
      (fun z => le_abs_self _)
  have hm : Measurable fun ω => Real.exp (u * ⨆ z : Osc.box (0 : Space d) R,
      stationaryField ρ (n : ℝ≥0) (Hfine ω) z) :=
    Real.measurable_exp.comp ((measurable_iSup_box
      (fun ω => mollifiedField ρ (dyadicScale (n : ℝ≥0)) (Hfine ω))
      (fun z => (measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const))
      0 hR.le).const_mul u)
  have hiB : Integrable (fun ω => Real.exp (u * ⨆ z : Osc.box (0 : Space d) R,
      stationaryField ρ (n : ℝ≥0) (Hfine ω) z)) P := by
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpt ω
  exact ⟨hiB, (integral_mono hiB hi hpt).trans hle⟩

/-- The pairing identity of a fine version in the form used by §4. -/
theorem fine_pairing_of_isFineVersion (K : NoiseKernel d) {Hfine : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) :
    ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := fun φ => by
  simpa only [fineVector_eq_wnsFine] using hF.ae_pairing φ

end Inputs

section Concentration

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- SV-04.3–04.4 in the stationary convolution model, no named input: the
compact-functional Gaussian concentration of `X_n`, variance scale `C(n+1)`. -/
theorem stationary_functional_concentration_source
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ρ : Mollifier d)
    {Hfine : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ {V : Set (Space d)}, IsCompact V →
      ∀ {L : ℝ} {F : (Space d → ℝ) → ℝ}, IsSupLipschitzOn V L F →
      Integrable (fun ω => F (stationaryField ρ (n : ℝ≥0) (Hfine ω))) P ∧
      ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |F (stationaryField ρ (n : ℝ≥0) (Hfine ω)) -
        ∫ ω, F (stationaryField ρ (n : ℝ≥0) (Hfine ω)) ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * L ^ 2 * (C * ((n : ℝ) + 1))))) :=
  stationary_functional_concentration hW K ρ hF.measurable (fine_pairing_of_isFineVersion K hF)
    (stationary_point_variance K ρ) (stationary_field_exp_sup_abs K ρ hW hF)

/-- Median-centred (4.4) for the stationary field, no named input. -/
theorem stationary_log_functional_median_tail_source
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ρ : Mollifier d)
    {Hfine : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine)
    {V : Set (Space d)} (hV : IsCompact V) {ξ : ℝ} (hξ : 0 < ξ)
    (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn V |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ, Continuous φ → 0 < Φ φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      P {ω | t < |Real.log (Φ (stationaryField ρ (n : ℝ≥0) (Hfine ω))) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ (stationaryField ρ (n : ℝ≥0) (Hfine ω)))
          (ENNReal.ofReal (1 / 2 : ℝ)))|} ≤
      ENNReal.ofReal (C * Real.exp (-t ^ 2 / (C * ((n : ℝ) + 1)))) :=
  stationary_log_functional_median_tail hW K ρ hF.measurable
    (fine_pairing_of_isFineVersion K hF) (stationary_point_variance K ρ)
    (stationary_field_exp_sup_abs K ρ hW hF) hV hξ Φ hΦ hpos

/-- SV-04.3 in the stationary model for unrestricted set distances, no named input. -/
theorem stationary_unrestricted_log_setDistance_concentration_source
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ρ : Mollifier d)
    {Hfine : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) (ξ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∀ {A B : Set (Space d)}, IsCompact A → A.Nonempty → IsCompact B → B.Nonempty →
        Disjoint A B →
      Integrable (fun ω => Real.log (lfppSetDist ξ
        (stationaryField ρ (n : ℝ≥0) (Hfine ω)) univ A B)) P ∧
      ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |Real.log (lfppSetDist ξ (stationaryField ρ (n : ℝ≥0) (Hfine ω)) univ A B) -
        ∫ ω, Real.log (lfppSetDist ξ (stationaryField ρ (n : ℝ≥0) (Hfine ω)) univ A B) ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ξ ^ 2 * (C * ((n : ℝ) + 1))))) :=
  stationary_unrestricted_log_setDistance_concentration hW K ρ hF.measurable
    (fine_pairing_of_isFineVersion K hF) (stationary_point_variance K ρ)
    (stationary_field_exp_sup_abs K ρ hW hF) ξ

/-- (4.6)–(4.7) for the stationary field (integer and bounded fractional cutoff
shifts of compact log-Lipschitz functional quantiles), no named input. -/
theorem stationary_functional_quantile_cutoff_shifts_source
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (ρ : Mollifier d) {Hfine : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine)
    {H : ℕ → Space d → Ω → ℝ} (hH : ∀ n : ℕ, IsSharpVersion P W K n (H n))
    {V : Set (Space d)} (hV : IsCompact V) {ξ : ℝ} (hξ : 0 < ξ)
    (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn V |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ, Continuous φ → 0 < Φ φ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j n : ℕ, j < n →
        |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ (stationaryField ρ (n : ℝ≥0) (Hfine ω))) (ENNReal.ofReal q)) -
          Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ (stationaryField ρ (j : ℝ≥0) (Hfine ω))) (ENNReal.ofReal q))| ≤
          C * Real.sqrt (((n - j : ℕ) : ℝ) * ((n : ℝ) + 1))) ∧
      (∀ n : ℕ, ∀ u : ℝ≥0, u ≤ 1 →
        |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ (stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω))) (ENNReal.ofReal q)) -
          Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ (stationaryField ρ (n : ℝ≥0) (Hfine ω))) (ENNReal.ofReal q))| ≤
          C * Real.sqrt ((n : ℝ) + 1)) :=
  stationary_functional_quantile_cutoff_shifts hW K ρ hF.measurable hH
    (stationary_sharp_coupling K ρ hW hF hH) hV hξ Φ hΦ hpos hq0 hq1

end Concentration

section CutoffInvariance

/-- SV-04.11 (Proposition 4.4) for the `(1,2)` annuli, no named input. -/
theorem stationaryAnnulusQuantile_annularQ_limit_source {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (ρ : Mollifier d) {r : ℝ} (hr : 0 < r)
    (x₀ : Space d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {Hfine : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) :
    Tendsto (fun n : ℕ => Real.log (stationaryAnnulusQuantile P ξ ρ Hfine x₀ r q n) /
      Real.log 2 / n) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) :=
  stationaryAnnulusQuantile_annularQ_limit hd K hξ ρ hr x₀ hq0 hq1 hY hF.measurable
    (stationary_sharp_coupling K ρ hY.whiteNoise hF (isSharpVersion_of_dyadicRealization hY))

/-- SV-04.11 (Proposition 4.4) for every cube annulus and every level, no named input. -/
theorem stationaryGeneralAnnulusQuantile_annularQ_limit_source {d : ℕ} [NeZero d]
    (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (ρ : Mollifier d) (z : Space d)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {Hfine : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) :
    Tendsto (fun n : ℕ => Real.log (stationaryGeneralAnnulusQuantile P ξ ρ Hfine z r R u n) /
      Real.log 2 / n) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) :=
  stationaryGeneralAnnulusQuantile_annularQ_limit hd K hξ ρ z hr hrR hu0 hu1 hY hF.measurable
    (stationary_sharp_coupling K ρ hY.whiteNoise hF (isSharpVersion_of_dyadicRealization hY))

end CutoffInvariance

section PointMoments

variable {d : ℕ} [NeZero d]

theorem tendsto_realDyadicScale_nat :
    Tendsto (fun n : ℕ => realDyadicScale (n : ℝ)) atTop
      (Filter.comap (fun ε : Scale => ε.1) (𝓝[>] (0 : ℝ))) := by
  rw [tendsto_comap_iff]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => (realDyadicScale (n : ℝ)).2⟩
  have h : ((fun ε : Scale => ε.1) ∘ fun n : ℕ => realDyadicScale (n : ℝ)) =
      fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ := by
    funext n
    simp [realDyadicScale, Real.rpow_neg, Real.rpow_natCast]
  rw [h]
  exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- The normalized logarithms of the point quantiles are bounded (both ways): the
finiteness of `γ_p` preceding (3.2), from S03's proved Lemma 2.7 comparison and the
elementary growth of the pinned median. -/
theorem pointQuantile_normalized_abs_bdd_source (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |Real.log (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q n) / Real.log 2 / n|
        ≤ B := by
  obtain ⟨Cc, hCc, hcomp⟩ := bufferedPointComparisonInput_source hd hW K hF ρ hξ hq0 hq1
  obtain ⟨Cg, hCg, hgrowth⟩ := elementaryPointGrowth_sharedMedian ⟨d, hd⟩ ξ ρ
  have hev := tendsto_realDyadicScale_nat.eventually hgrowth
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Cg + 2 * Cc / Real.log 2, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [log_inv_realDyadicScale] at hn
  set la := Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ (realDyadicScale (n : ℝ)))
  set lb := Real.log (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q n)
  have hc : |lb - la| ≤ Cc * (Real.sqrt (n : ℝ) + 1) := hcomp n n le_rfl (by linarith)
  have hnL : 0 < (n : ℝ) * Real.log 2 := mul_pos hn0 hL
  have hla : |la| ≤ Cg * ((n : ℝ) * Real.log 2) := by
    rw [abs_div, abs_of_pos hnL, div_le_iff₀ hnL] at hn
    exact hn
  have hsq : Real.sqrt (n : ℝ) ≤ n :=
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = n := Real.sqrt_sq hn0.le
  have hlb : |lb| ≤ Cg * ((n : ℝ) * Real.log 2) + 2 * Cc * n := by
    have h1 : |lb| ≤ |lb - la| + |la| := by
      have := abs_add_le (lb - la) la
      simpa using this
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hsq hn1') hCc]
  rw [abs_div, abs_div, abs_of_pos hL, abs_of_pos hn0, div_div, div_le_iff₀ (mul_pos hL hn0)]
  have he : (Cg + 2 * Cc / Real.log 2) * (Real.log 2 * n) =
      Cg * ((n : ℝ) * Real.log 2) + 2 * Cc * n := by
    field_simp
  rw [he]
  exact hlb

theorem pointQuantile_normalized_bdd_source (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun m : ℕ => Real.log (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q m) /
        Real.log 2 / m) := by
  obtain ⟨B, hB⟩ := pointQuantile_normalized_abs_bdd_source hd hW K hF ρ hξ hq0 hq1
  exact isBoundedUnder_of_eventually_le (a := B)
    (hB.mono fun n hn => (le_abs_self _).trans hn)

/-- **SV-04.15, (4.10), for the actual convolution field, with no named input.**
For each buffered point geometry (connected buffer) there is `q₀ < 1` such that for
every `q ∈ (q₀,1)` with `Q_p > 0`, every `0 < p < 2Q_p/ξ` and `δ > 0`,
`E D_n(x,y;U)^p ≤ C 2^{p(γ_p+δ)n}` uniformly in `n`. -/
theorem point_moment_upper_source (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {ξ : ℝ} (hξ : 0 < ξ) (G : BufferedPointGeometry d) (hGc : IsPreconnected G.V) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q →
      ∀ p : ℝ, 0 < p →
        p < 2 * (1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ ^ 2 →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        ∫⁻ ω, weightedDistanceIn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y ^ p ∂P ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (p * (upperPointExponent P
            (fun k => sourceStationary ρ Fd k) ξ q + δ) * n)) := by
  haveI := hW.isProbabilityMeasure
  obtain ⟨q₀, hq₀, hq₀1, h⟩ := point_moment_upper_of_mesh hd P hW K
    (H := sourceSharp Hs fun k => (hH k).continuous) (X := sourceStationary ρ Fd)
    (F := sourceFine ρ Fd Hs fun k => (hH k).continuous)
    (measurable_sourceStationary ρ hF.measurable) hRρ hρ (fun k => hH k)
    (e21LocalSupMomentInput_holds hW K ρ hF (fun k => hH k))
    (e21TerminalGlobalSupInput_holds hW K ρ hF) hξ G hGc
    (good_mesh_event_unconditional hd hW K hF ρ hH hK hRρ hρ 0 G.R)
  exact ⟨q₀, hq₀, hq₀1, fun q hq hq1 =>
    h q hq hq1 (pointQuantile_normalized_bdd_source hd hW K hF ρ hξ (hq₀.trans hq) hq1)⟩

end PointMoments

end PositiveQMetric

#print axioms PositiveQMetric.e21TerminalGlobalSupInput_holds
#print axioms PositiveQMetric.stationary_functional_concentration_source
#print axioms PositiveQMetric.stationary_unrestricted_log_setDistance_concentration_source
#print axioms PositiveQMetric.stationary_functional_quantile_cutoff_shifts_source
#print axioms PositiveQMetric.stationaryGeneralAnnulusQuantile_annularQ_limit_source
#print axioms PositiveQMetric.pointQuantile_normalized_bdd_source
#print axioms PositiveQMetric.point_moment_upper_source
