import LFPPSmallDisorder.Bridge.SupTail
import HigherDimLQGMetric.Frozen.DistExpSpec
import HigherDimLQGMetric.Main.ExponentBridge
import HigherDimLFPP.Frozen.MainTheorem
import HigherDimLFPP.Frozen.FieldExists
import HigherDimLFPP.Exist.Quantile
import GaussianLQG.Probability.Medians

/-!
# B4 — Bridge: the median exponent of SD's field (packet P-LS-B4)

SD (1.3)–(1.7), l. 48–91; blueprint LS-L1 N1, N8–N10 (plan `planning/PACKETS-LS.md` §8 B4, headline
`P_B4_bridge_median_exponent`).

Write `D_ε(h) = lfppDistance d ξ (sdField φ ε h)` (SD (1.3) for SD's mollified field (1.2)) and
`𝔞_ε = sInf {m | 1/2 ≤ normLGFLaw d {D_ε ≤ m}}` (the lower median (1.4)).

* `sdB4_tendstoInMeasure_of_close`: two families whose difference tends to `0` in (outer) measure have the same
  limits in measure;
* **`L1:N8`** — `sdB4_tendstoInMeasure_iff` (a: on B3's coupling, `log D(H_ε)/log ε → λ` in probability iff
  `log D(h*_ε)/log ε → λ`; the Lipschitz bound `L1:N8#lipschitz` of B1 and the sup bound of B3) and
  `sdB4_tendstoInMeasure_coupled` (b: the limit is `1 − ξ Q_d(ξ)`, by `HigherDimLQGMetric.distExp_spec`);
* **`SD:eq1.5#in-probability`** — `sdB4_tendstoInMeasure_normLGFLaw`: the same under `normLGFLaw d` (transfer
  through the law of the coupled field; the events are measurable by B1);
* **`L1:N9#law`** — `sdB4_median_eq_lowerMedianLaw`, `sdB4_median_eq_coupled`, `sdB4_median_pos`;
* **`L1:N9#median-limit`** — `sdB4_median_limit`: along any filter of `ε ∈ (0, 1)`, convergence in probability of
  `log D_ε / log ε` gives convergence of `log (lower median of D_ε) / log ε` (host
  `GaussianLQG.tendsto_of_isMedian_of_tendstoInMeasure`, filter-general; the sequential form is
  `sdB4_median_limit_seq`);
* **`L1:N9#filter-closure`** — `sdB4_median_exponent_normLGFLaw` (the filter `𝓝[>] 0`);
* **`L1:N9`** = **headline** `P_B4_bridge_median_exponent` (probe text verbatim);
* **`SD:eq1.5`** — `sdB4_eq15` ((1.5) and (1.6));
* **`L1:N1`** — `sdB4_lfppLimit` ([1] Theorem 1.1 in the consumed form; the probe's `lfppLimit`);
* **`L1:N10`** — `sdB4_kd_spec`; **`SD:eq1.7`** — `sdB4_eq17` (the iterated limit exists, equals
  `HigherDimLFPP.kappa d` for every admissible `φ`, and is positive).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd lfppDistance)
open HigherDimLQGMetric (TestRd DistRd normLGFLaw testAffinePull distExp)

variable {d : ℕ}

/-! ### Convergence in measure is stable under asymptotically negligible perturbations -/

/-- If `X i − Y i → 0` in (outer) measure and `X i → c` in measure, then `Y i → c` in measure. -/
theorem sdB4_tendstoInMeasure_of_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} {L : Filter ι} {X Y : ι → Ω → ℝ} {c : ℝ}
    (hclose : ∀ η : ℝ, 0 < η → Tendsto (fun i => P {ω | η ≤ |X i ω - Y i ω|}) L (𝓝 0))
    (hX : TendstoInMeasure P X L (fun _ => c)) : TendstoInMeasure P Y L (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist] at hX ⊢
  intro η hη
  have h2 : 0 < η / 2 := half_pos hη
  have hsum : Tendsto (fun i => P {ω | η / 2 ≤ dist (X i ω) c} +
      P {ω | η / 2 ≤ |X i ω - Y i ω|}) L (𝓝 0) := by
    simpa using (hX _ h2).add (hclose _ h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) ?_
  intro i
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, mem_union, Real.dist_eq] at hω ⊢
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have htri := abs_sub_le (Y i ω) (X i ω) c
  rw [abs_sub_comm (Y i ω) (X i ω)] at htri
  linarith [hcon.1, hcon.2]

/-! ### `L1:N8`: SD's field and the band field have the same distance exponent -/

/-- The open cube `U = (-2, 2)^d` lies in the closed box `[-2, 2]^d` of B3. -/
theorem sdB4_cube_subset_box {z : Rd d} (hz : z ∈ HigherDimLFPP.cube d) (i : Fin d) : |z i| ≤ 2 :=
  (hz i).le

/-- The two normalized log-distances differ by `o(1)` in probability when the fields differ by
`o(log ε⁻¹)` uniformly on the box (`L1:N8#lipschitz` = `abs_log_lfppDistance_sub_le_of_pos`). -/
theorem sdB4_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ} (hξ : 0 < ξ)
    {F G : ℝ → Rd d → Ω → ℝ}
    (hF : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ ω, Continuous fun z => F ε z ω)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ ω, Continuous fun z => G ε z ω)
    (hsup : ∀ δ : ℝ, 0 < δ → Tendsto (fun ε : ℝ => P
      {ω | ∃ x : Rd d, (∀ i, |x i| ≤ 2) ∧ δ * Real.log ε⁻¹ < |F ε x ω - G ε x ω|}) (𝓝[>] 0) (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun ε : ℝ => P {ω | η ≤
      |Real.log (lfppDistance d ξ (fun z => F ε z ω)) / Real.log ε -
        Real.log (lfppDistance d ξ (fun z => G ε z ω)) / Real.log ε|}) (𝓝[>] 0) (𝓝 0) := by
  set δ : ℝ := η / (2 * ξ) with hδdef
  have hδ : 0 < δ := div_pos hη (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsup δ hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with ε hε
  refine measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  have hM : ∀ z ∈ HigherDimLFPP.cube d, |F ε z ω - G ε z ω| ≤ δ * Real.log ε⁻¹ := by
    intro z hz
    by_contra hlt
    exact hcon ⟨z, fun i => sdB4_cube_subset_box hz i, not_le.1 hlt⟩
  have hlip := abs_log_lfppDistance_sub_le_of_pos hξ (hF ε hε ω) (hG ε hε ω) hM
  have hl : Real.log ε < 0 := Real.log_neg hε.1 hε.2
  rw [← sub_div, abs_div, abs_of_neg hl] at hω
  have hle : |Real.log (lfppDistance d ξ (fun z => F ε z ω)) -
      Real.log (lfppDistance d ξ (fun z => G ε z ω))| / -Real.log ε ≤ η / 2 := by
    rw [div_le_iff₀ (by linarith)]
    calc _ ≤ ξ * (δ * Real.log ε⁻¹) := hlip
      _ = η / 2 * -Real.log ε := by
        rw [Real.log_inv, hδdef]
        field_simp
  linarith

/-- **`L1:N8` (a)**: on a coupling where SD's field `F` and the band field `G` differ by `o(log ε⁻¹)` uniformly on
the box in probability, `log D(G_ε)/log ε → λ` in probability iff `log D(F_ε)/log ε → λ`. -/
theorem sdB4_tendstoInMeasure_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ} (hξ : 0 < ξ)
    {F G : ℝ → Rd d → Ω → ℝ}
    (hF : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ ω, Continuous fun z => F ε z ω)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ ω, Continuous fun z => G ε z ω)
    (hsup : ∀ δ : ℝ, 0 < δ → Tendsto (fun ε : ℝ => P
      {ω | ∃ x : Rd d, (∀ i, |x i| ≤ 2) ∧ δ * Real.log ε⁻¹ < |F ε x ω - G ε x ω|}) (𝓝[>] 0) (𝓝 0))
    (lam : ℝ) :
    TendstoInMeasure P (fun ε ω => Real.log (lfppDistance d ξ (fun z => G ε z ω)) / Real.log ε)
        (𝓝[>] 0) (fun _ => lam) ↔
      TendstoInMeasure P (fun ε ω => Real.log (lfppDistance d ξ (fun z => F ε z ω)) / Real.log ε)
        (𝓝[>] 0) (fun _ => lam) := by
  constructor
  · refine sdB4_tendstoInMeasure_of_close fun η hη => ?_
    simpa only [abs_sub_comm] using sdB4_close hξ hF hG hsup η hη
  · exact sdB4_tendstoInMeasure_of_close (sdB4_close hξ hF hG hsup)

/-- **`L1:N8` (b)**: on any coupling with B3's properties, `log D(h*_ε)/log ε → 1 − ξ Q_d(ξ)` in probability. -/
theorem sdB4_tendstoInMeasure_coupled (hd : 2 ≤ d) {φ : TestRd d} {κ : Rd d → ℝ}
    {W : HigherDimLFPP.WN d → (ℕ → ℝ) → ℝ} {hn : (ℕ → ℝ) → DistRd d} {H : ℝ → Rd d → (ℕ → ℝ) → ℝ}
    (hκ : HigherDimLFPP.IsLFPPKernel κ) (hc : IsSDCoupling d W hn)
    (hH : ∀ ε ∈ Ioo (0 : ℝ) 1, HigherDimLFPP.IsBandVersion LQGDimension.ExistAsm.stdP W κ ε 1 (H ε))
    (hsup : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun ε : ℝ => LQGDimension.ExistAsm.stdP
        {ω | ∃ x : Rd d, (∀ i, |x i| ≤ 2) ∧ δ * Real.log ε⁻¹ < |sdField φ ε (hn ω) x - H ε x ω|})
        (𝓝[>] 0) (𝓝 0))
    {ξ : ℝ} (hξ : 0 < ξ) :
    TendstoInMeasure LQGDimension.ExistAsm.stdP
      (fun ε ω => Real.log (lfppDistance d ξ (sdField φ ε (hn ω))) / Real.log ε) (𝓝[>] 0)
      (fun _ => 1 - ξ * distExp d ξ) := by
  have hQ := (HigherDimLQGMetric.distExp_spec d hd ξ hξ (distExp d ξ)).2 rfl
  have hlam : HigherDimLFPP.IsLFPPExponent H LQGDimension.ExistAsm.stdP ξ (1 - ξ * distExp d ξ) :=
    hQ κ hκ (ℕ → ℝ) LQGDimension.ExistAsm.stdP W hc.1 H hH
  exact (sdB4_tendstoInMeasure_iff (F := fun ε z ω => sdField φ ε (hn ω) z) hξ
    (fun ε hε ω => continuous_sdField φ hε.1.ne' (hn ω)) (fun ε hε ω => (hH ε hε).continuous ω)
    hsup _).1 hlam

/-! ### `SD:eq1.5#in-probability`: transfer to the law `normLGFLaw d` -/

/-- The normalized log-distance `log D_ε(h) / log ε` is measurable on distributions for `ε ≠ 0` (B1). -/
theorem sdB4_measurable_logDist (φ : TestRd d) (ξ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Measurable fun h : DistRd d => Real.log (lfppDistance d ξ (sdField φ ε h)) / Real.log ε :=
  ((measurable_lfppDistance_sdField φ ξ hε).log).div_const _

/-- Events of the coupled field have the `normLGFLaw d`-probability of the corresponding event of distributions. -/
theorem sdB4_normLGFLaw_apply {W : HigherDimLFPP.WN d → (ℕ → ℝ) → ℝ} {hn : (ℕ → ℝ) → DistRd d}
    (hc : IsSDCoupling d W hn) {S : Set (DistRd d)} (hS : MeasurableSet S) :
    normLGFLaw d S = LQGDimension.ExistAsm.stdP {ω | hn ω ∈ S} := by
  rw [← hc.2.2.1, Measure.map_apply hc.2.1 hS]
  rfl

/-- **`SD:eq1.5#in-probability`** (SD (1.6)): under the law `normLGFLaw d` of SD's normalized field,
`log D^{ξ,ε}_h(0, e₁; U) / log ε → 1 − ξ Q_d(ξ)` in probability, for every admissible `φ` and `ξ > 0`. -/
theorem sdB4_tendstoInMeasure_normLGFLaw (hd : 2 ≤ d) (φ : TestRd d)
    (h0 : ∀ x : Rd d, 0 ≤ φ x) (hr : ∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) (h1 : ∫ x : Rd d, φ x = 1)
    {ξ : ℝ} (hξ : 0 < ξ) :
    TendstoInMeasure (normLGFLaw d)
      (fun ε h => Real.log (lfppDistance d ξ (sdField φ ε h)) / Real.log ε) (𝓝[>] 0)
      (fun _ => 1 - ξ * distExp d ξ) := by
  obtain ⟨κ, W, hn, H, hκ, hc, hH, hsup⟩ := P_B3_coupling_sup d hd
  have hcoup := sdB4_tendstoInMeasure_coupled hd hκ hc hH (hsup φ h0 hr h1) hξ
  rw [tendstoInMeasure_iff_dist] at hcoup ⊢
  intro η hη
  refine (hcoup η hη).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hS : MeasurableSet {h : DistRd d |
      η ≤ dist (Real.log (lfppDistance d ξ (sdField φ ε h)) / Real.log ε) (1 - ξ * distExp d ξ)} :=
    measurableSet_le measurable_const
      ((sdB4_measurable_logDist φ ξ hε.ne').dist measurable_const)
  rw [sdB4_normLGFLaw_apply hc hS]
  rfl

/-! ### `L1:N9#law`: the lower median of SD's distance -/

/-- `normLGFLaw d` is a probability measure (`d ≥ 2`; it is the law of B2's coupled field). -/
theorem sdB4_isProbabilityMeasure (hd : 2 ≤ d) : IsProbabilityMeasure (normLGFLaw d) := by
  rw [← (isSDCoupling_sdHn hd).2.2.1]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sdHn hd).aemeasurable).2 inferInstance

/-- **`L1:N9#law`** (first form): SD's lower median `𝔞_ε` (1.4) is the lower median of the law of `D_ε` under
`normLGFLaw d`. -/
theorem sdB4_median_eq_lowerMedianLaw (φ : TestRd d) (ξ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ normLGFLaw d {h : DistRd d | lfppDistance d ξ (sdField φ ε h) ≤ m}} =
      LQGMetric.lowerMedianLaw ((normLGFLaw d).map fun h => lfppDistance d ξ (sdField φ ε h)) := by
  change _ = sInf {x : ℝ | (2 : ℝ≥0∞)⁻¹ ≤
    ((normLGFLaw d).map fun h => lfppDistance d ξ (sdField φ ε h)) (Iic x)}
  congr 1
  ext m
  simp only [mem_ofPred_eq]
  rw [Measure.map_apply (measurable_lfppDistance_sdField φ ξ hε) measurableSet_Iic]
  rfl

/-- **`L1:N9#law`** (coupled form): on any SD coupling, `𝔞_ε = inf {m : P(D_ε(h^N) ≤ m) ≥ 1/2}`. -/
theorem sdB4_median_eq_coupled {W : HigherDimLFPP.WN d → (ℕ → ℝ) → ℝ} {hn : (ℕ → ℝ) → DistRd d}
    (hc : IsSDCoupling d W hn) (φ : TestRd d) (ξ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ normLGFLaw d {h : DistRd d | lfppDistance d ξ (sdField φ ε h) ≤ m}} =
      sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤
        LQGDimension.ExistAsm.stdP {ω | lfppDistance d ξ (sdField φ ε (hn ω)) ≤ m}} := by
  congr 1
  ext m
  simp only [mem_ofPred_eq]
  rw [sdB4_normLGFLaw_apply hc (measurableSet_le (measurable_lfppDistance_sdField φ ξ hε) measurable_const)]
  rfl

/-- **`L1:N9#law`** (positivity): `𝔞_ε > 0` for `ε ≠ 0`. -/
theorem sdB4_median_pos (hd : 2 ≤ d) (φ : TestRd d) (ξ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    0 < sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ normLGFLaw d {h : DistRd d | lfppDistance d ξ (sdField φ ε h) ≤ m}} := by
  have := sdB4_isProbabilityMeasure hd
  rw [sdB4_median_eq_lowerMedianLaw φ ξ hε]
  exact HigherDimLFPP.Conc.lowerQuantile_map_pos
    (measurable_lfppDistance_sdField φ ξ hε).aemeasurable
    (ae_of_all _ fun h => lfppDistance_sdField_pos (by omega) φ ξ hε h)
    LQGMetric.inv_two_pos' LQGMetric.inv_two_lt_one'

/-! ### `L1:N9#median-limit`, `#filter-closure`, `L1:N9` -/

/-- **`L1:N9#median-limit`**: along any filter `L` of `ε ∈ (0, 1)`, if the positive measurable `D ε` satisfy
`log D_ε / log ε → c` in probability, then `log (lower median of D_ε) / log ε → c`. -/
theorem sdB4_median_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Filter ℝ} (hL : ∀ᶠ ε in L, ε ∈ Ioo (0 : ℝ) 1) {D : ℝ → Ω → ℝ}
    (hDm : ∀ᶠ ε in L, Measurable (D ε)) (hDp : ∀ᶠ ε in L, ∀ ω, 0 < D ε ω) {c : ℝ}
    (hconv : TendstoInMeasure P (fun ε ω => Real.log (D ε ω) / Real.log ε) L (fun _ => c)) :
    Tendsto (fun ε => Real.log (LQGMetric.lowerMedianLaw (P.map (D ε))) / Real.log ε) L (𝓝 c) := by
  have hX : ∀ᶠ ε in L, AEMeasurable (fun ω => Real.log (D ε ω) / Real.log ε) P := by
    filter_upwards [hDm] with ε hm
    exact (hm.log.div_const _).aemeasurable
  have hm : ∀ᶠ ε in L, LQGMetric.IsMedian (P.map fun ω => Real.log (D ε ω) / Real.log ε)
      (Real.log (LQGMetric.lowerMedianLaw (P.map (D ε))) / Real.log ε) := by
    filter_upwards [hL, hDm, hDp] with ε hε hm hp
    have : IsProbabilityMeasure (P.map (D ε)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have hq : 0 < LQGMetric.lowerMedianLaw (P.map (D ε)) :=
      HigherDimLFPP.Conc.lowerQuantile_map_pos hm.aemeasurable (ae_of_all _ hp)
        LQGMetric.inv_two_pos' LQGMetric.inv_two_lt_one'
    exact HigherDimLQGMetric.l10a_isMedian_log_div_of_neg hm hp hq (Real.log_neg hε.1 hε.2)
      LQGMetric.isMedian_lowerMedianLaw
  refine GaussianLQG.tendsto_of_isMedian_of_tendstoInMeasure hconv hX
    measurable_const.aemeasurable ?_ hm
  intro r hr
  obtain ⟨hl, hu⟩ := (LQGMetric.isMedian_map_iff measurable_const.aemeasurable).1 hr
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he : {ω : Ω | c ≤ r} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ => not_le.mpr hlt)
    rw [he, measure_empty] at hl
    exact (not_le.mpr LQGMetric.inv_two_pos') hl
  · have he : {ω : Ω | r ≤ c} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ => not_le.mpr hgt)
    rw [he, measure_empty] at hu
    exact (not_le.mpr LQGMetric.inv_two_pos') hu

/-- **`L1:N9#filter-closure`**: `log 𝔞_ε / log ε → 1 − ξ Q_d(ξ)` as `ε ↓ 0` (along `𝓝[>] 0`). -/
theorem sdB4_median_exponent_normLGFLaw (hd : 2 ≤ d) (φ : TestRd d)
    (h0 : ∀ x : Rd d, 0 ≤ φ x) (hr : ∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) (h1 : ∫ x : Rd d, φ x = 1)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun ε : ℝ => Real.log (sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤
        normLGFLaw d {h : DistRd d | lfppDistance d ξ (sdField φ ε h) ≤ m}}) / Real.log ε)
      (𝓝[>] 0) (𝓝 (1 - ξ * distExp d ξ)) := by
  have := sdB4_isProbabilityMeasure hd
  have hL : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hlim := sdB4_median_limit (P := normLGFLaw d)
    (D := fun ε h => lfppDistance d ξ (sdField φ ε h)) hL
    (hL.mono fun ε hε => measurable_lfppDistance_sdField φ ξ hε.1.ne')
    (hL.mono fun ε hε h => lfppDistance_sdField_pos (by omega) φ ξ hε.1.ne' h)
    (sdB4_tendstoInMeasure_normLGFLaw hd φ h0 hr h1 hξ)
  refine hlim.congr' ?_
  filter_upwards [hL] with ε hε
  rw [sdB4_median_eq_lowerMedianLaw φ ξ hε.1.ne']

/-- **B4 headline** (= **`L1:N9`**; SD (1.5), (1.7)): the median exponent of SD's field is `1 − ξ Q_d(ξ)`. -/
theorem P_B4_bridge_median_exponent (d : ℕ) (hd : 2 ≤ d) (φ : TestRd d)
    (h0 : ∀ x : Rd d, 0 ≤ φ x) (hr : ∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) (h1 : ∫ x : Rd d, φ x = 1)
    (ξ : ℝ) (hξ : 0 < ξ) :
    Tendsto
      (fun ε : ℝ => Real.log (sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ normLGFLaw d
        {h : DistRd d | lfppDistance d ξ
          (fun x : Rd d => (ε ^ d)⁻¹ * h (testAffinePull (-ε) x φ)) ≤ m}}) / Real.log ε)
      (𝓝[>] 0) (𝓝 (1 - ξ * distExp d ξ)) :=
  sdB4_median_exponent_normLGFLaw hd φ h0 hr h1 hξ

/-- **`L1:N9#median-limit`** (sequential form of SD l. 235–238): along every sequence `ε_k ↓ 0`. -/
theorem sdB4_median_limit_seq (hd : 2 ≤ d) (φ : TestRd d)
    (h0 : ∀ x : Rd d, 0 ≤ φ x) (hr : ∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) (h1 : ∫ x : Rd d, φ x = 1)
    {ξ : ℝ} (hξ : 0 < ξ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) :
    Tendsto (fun k => Real.log (sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤
        normLGFLaw d {h : DistRd d | lfppDistance d ξ (sdField φ (ε k) h) ≤ m}}) / Real.log (ε k))
      atTop (𝓝 (1 - ξ * distExp d ξ)) :=
  (sdB4_median_exponent_normLGFLaw hd φ h0 hr h1 hξ).comp hε

/-- **`SD:eq1.5`**: (1.5) the limit `λ_d(ξ) = lim log 𝔞_ε / log ε` exists and equals `1 − ξ Q_d(ξ)`, and (1.6)
`log D^{ξ,ε}_h / log ε → λ_d(ξ)` in probability under `normLGFLaw d`. -/
theorem sdB4_eq15 (hd : 2 ≤ d) (φ : TestRd d)
    (h0 : ∀ x : Rd d, 0 ≤ φ x) (hr : ∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) (h1 : ∫ x : Rd d, φ x = 1)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun ε : ℝ => Real.log (sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤
        normLGFLaw d {h : DistRd d | lfppDistance d ξ (sdField φ ε h) ≤ m}}) / Real.log ε)
      (𝓝[>] 0) (𝓝 (1 - ξ * distExp d ξ)) ∧
    TendstoInMeasure (normLGFLaw d)
      (fun ε h => Real.log (lfppDistance d ξ (sdField φ ε h)) / Real.log ε) (𝓝[>] 0)
      (fun _ => 1 - ξ * distExp d ξ) :=
  ⟨sdB4_median_exponent_normLGFLaw hd φ h0 hr h1 hξ, sdB4_tendstoInMeasure_normLGFLaw hd φ h0 hr h1 hξ⟩

/-! ### `L1:N1`, `L1:N10`, `SD:eq1.7` -/

/-- **`L1:N1`** ([1] Theorem 1.1 in the form SD consumes; the probe's `lfppLimit`): (i) `A_{n,d}` finite,
(ii) subadditive, (iii) `A_{n,d}/(n log 2) → κ_d`, (iv) `κ_d > 0`, (v) `(1 − ξ Q_d(ξ))/ξ^{4/3} → κ_d`. -/
theorem sdB4_lfppLimit (hd : 2 ≤ d) :
    (∀ n : ℕ, HigherDimLFPP.A n d ≠ ⊥ ∧ HigherDimLFPP.A n d ≠ ⊤) ∧
    (∀ n r : ℕ, HigherDimLFPP.A (n + r) d ≤ HigherDimLFPP.A n d + HigherDimLFPP.A r d) ∧
    Tendsto (fun n : ℕ => (HigherDimLFPP.A n d).toReal / ((n : ℝ) * Real.log 2)) atTop
      (𝓝 (HigherDimLFPP.kappa d)) ∧
    0 < HigherDimLFPP.kappa d ∧
    Tendsto (fun ξ : ℝ => (1 - ξ * distExp d ξ) / ξ ^ (4 / 3 : ℝ))
      (𝓝[>] 0) (𝓝 (HigherDimLFPP.kappa d)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := HigherDimLFPP.theorem11 d hd
  refine ⟨h1, h2, h3, h4, ?_⟩
  obtain ⟨⟨κ, hκ⟩, hex⟩ := HigherDimLFPP.field_exists d (by omega)
  obtain ⟨Ω, _, P, W, H, _, hW, hH⟩ := hex κ hκ
  refine (h5 κ hκ Ω P W hW H hH).2 (fun ξ => 1 - ξ * distExp d ξ) ⟨1, one_pos, ?_⟩
  intro ξ hξ
  have hQ := (HigherDimLQGMetric.distExp_spec d hd ξ hξ.1 _).2 rfl
  exact hQ κ hκ Ω P W hW H hH

/-- **`L1:N10`** (`kd_spec`): for every admissible `φ`, (i) for every `ξ > 0`, `log 𝔞_ε / log ε → 1 − ξ Q_d(ξ)`;
(ii)–(iii) whatever `λ` the inner limits (1.5) define on some `(0, ξ₀)`, `λ(ξ)/ξ^{4/3} → κ_d`
(so `k_d(φ) = κ_d`). -/
theorem sdB4_kd_spec (hd : 2 ≤ d) (φ : TestRd d)
    (h0 : ∀ x : Rd d, 0 ≤ φ x) (hr : ∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) (h1 : ∫ x : Rd d, φ x = 1) :
    (∀ ξ : ℝ, 0 < ξ → Tendsto (fun ε : ℝ => Real.log (sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤
        normLGFLaw d {h : DistRd d | lfppDistance d ξ (sdField φ ε h) ≤ m}}) / Real.log ε)
      (𝓝[>] 0) (𝓝 (1 - ξ * distExp d ξ))) ∧
    ∀ ξ₀ : ℝ, 0 < ξ₀ → ∀ lam : ℝ → ℝ,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, Tendsto (fun ε : ℝ => Real.log (sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤
        normLGFLaw d {h : DistRd d | lfppDistance d ξ (sdField φ ε h) ≤ m}}) / Real.log ε)
        (𝓝[>] 0) (𝓝 (lam ξ))) →
      Tendsto (fun ξ : ℝ => lam ξ / ξ ^ (4 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (HigherDimLFPP.kappa d)) := by
  have hi : ∀ ξ : ℝ, 0 < ξ → _ := fun ξ hξ => sdB4_median_exponent_normLGFLaw hd φ h0 hr h1 hξ
  refine ⟨hi, fun ξ₀ hξ₀ lam hlam => ?_⟩
  refine (sdB4_lfppLimit hd).2.2.2.2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hξ₀] with ξ hξ
  rw [tendsto_nhds_unique (hi ξ hξ.1) (hlam ξ hξ)]

/-- **`SD:eq1.7`**: the iterated limit `k_d = lim_{ξ↓0} ξ^{-4/3} lim_{ε↓0} log 𝔞_ε / log ε` exists (inner limit for
every `ξ > 0`, then the outer limit), equals `κ_d = HigherDimLFPP.kappa d` for every admissible `φ`, and
`0 < k_d` (finiteness: `k_d ∈ ℝ`). -/
theorem sdB4_eq17 (hd : 2 ≤ d) (φ : TestRd d)
    (h0 : ∀ x : Rd d, 0 ≤ φ x) (hr : ∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) (h1 : ∫ x : Rd d, φ x = 1) :
    ∃ k : ℝ, k = HigherDimLFPP.kappa d ∧ 0 < k ∧ ∃ lam : ℝ → ℝ,
      (∀ ξ : ℝ, 0 < ξ → Tendsto (fun ε : ℝ => Real.log (sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤
        normLGFLaw d {h : DistRd d | lfppDistance d ξ (sdField φ ε h) ≤ m}}) / Real.log ε)
        (𝓝[>] 0) (𝓝 (lam ξ))) ∧
      Tendsto (fun ξ : ℝ => lam ξ / ξ ^ (4 / 3 : ℝ)) (𝓝[>] 0) (𝓝 k) := by
  obtain ⟨hi, hii⟩ := sdB4_kd_spec hd φ h0 hr h1
  exact ⟨_, rfl, (sdB4_lfppLimit hd).2.2.2.1, fun ξ => 1 - ξ * distExp d ξ, hi,
    hii 1 one_pos _ fun ξ hξ => hi ξ hξ.1⟩

end LFPPSmallDisorder
