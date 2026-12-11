import PositiveQMetric.S08.ClipT131MUniform

/-!
# T13-1M's buffered core over every clip containing a template band, white-noise model
(PR-SV-08, round 5)

The clips covered by `s08_t131mBufCore_centred_moments` are the *centred* ones. This file covers every
clip whose capped annulus contains one of the 61 template bands; this is exactly centred **or far**:

* `s08BandK_subset_unitRegion_far`: the enlarged band `s08BandK r₀ r₁ η` lies in
  `t21r4UnitRegion z R` when `|z|_∞ ≥ r₁ + η + R/4` and `r₁ + η + |z|_∞ ≤ 4R` (the inner cube of the
  clip lies outside the band);
* `s08_t131mBufCore_band_actual`: `s08_t131mBufCore_centred_actual` with the band inclusion itself as
  the hypothesis on the clip;
* **`s08_t131mBufCore_band_moments`**: one measurable `Ŷ_N`, every moment bounded uniformly in `N`,
  with `t131mBufCore(D_N) ≤ B_N Ŷ_N` for every clip whose region contains a template band
  `s08BandK k (k + 1/2) (1/4)` (`2 ≤ k ≤ 62`), every buffer level and every cutoff;
* **`s08_t131mBufCore_clip_moments`**: the same, with the explicit clip condition
  `(|z|_∞ + R/4 ≤ k - 1/4 ∨ k + 3/4 + R/4 ≤ |z|_∞) ∧ k + 3/4 + |z|_∞ ≤ 4R`.

Not covered: clips that cut every template band, i.e. those whose outer cube misses part of every band
(`|z|_∞ + k + 3/4 > 4R` for all `k ≥ 2`) or whose inner cube meets every band; these need chained
orthant or face templates.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-- The reverse triangle inequality for the cubical radius. -/
theorem s08_cubicalRadius_sub_ge (x z : Space d) :
    cubicalRadius z - cubicalRadius x ≤ cubicalRadius (x - z) := by
  unfold cubicalRadius
  have h := norm_sub_norm_le (fun i : Fin d => z i) (fun i : Fin d => x i)
  have he : (fun i : Fin d => (x - z) i) = -((fun i : Fin d => z i) - fun i : Fin d => x i) := by
    funext i
    simp [PiLp.sub_apply]
  rw [he, norm_neg]
  exact h

/-- A band whose clip has its inner cube outside the band (a far clip). -/
theorem s08BandK_subset_unitRegion_far {r₀ r₁ η : ℝ} (h1 : 1 ≤ r₀ - η) (h64 : r₁ + η ≤ 64)
    {z : Space d} {R : ℝ} (hfar : r₁ + η + R / 4 ≤ cubicalRadius z)
    (hout : r₁ + η + cubicalRadius z ≤ 4 * R) :
    s08BandK r₀ r₁ η ⊆ t21r4UnitRegion z R := by
  rintro x ⟨hx1, hx2⟩
  have hxi : ∀ i, |x i| ≤ r₁ + η := fun i => by simpa using hx1 i
  simp only [HigherDimLFPP.DGZ.obox, mem_ofPred_eq, not_forall, not_lt] at hx2
  obtain ⟨i, hi⟩ := hx2
  simp only [PiLp.zero_apply, sub_zero] at hi
  have hz0 : 0 ≤ cubicalRadius z := (abs_nonneg (z i)).trans (s08_abs_le_cubicalRadius z i)
  have hx0 : cubicalRadius x ≤ r₁ + η := by
    unfold cubicalRadius
    exact (pi_norm_le_iff_of_nonneg (by linarith [hxi i, abs_nonneg (x i)])).mpr fun l => by
      rw [Real.norm_eq_abs]; exact hxi l
  refine ⟨⟨fun l => by simpa using (hxi l).trans h64, fun h => ?_⟩, ?_, ?_⟩
  · have := h i
    simp only [PiLp.zero_apply, sub_zero] at this
    linarith
  · have := s08_cubicalRadius_sub_ge x z
    linarith
  · unfold cubicalRadius
    refine (pi_norm_le_iff_of_nonneg (by linarith [hxi i, hi, hz0])).mpr fun l => ?_
    rw [Real.norm_eq_abs]
    have := abs_sub (x l) (z l)
    have hzl := s08_abs_le_cubicalRadius z l
    change |(x - z) l| ≤ 4 * R
    rw [PiLp.sub_apply]
    linarith [hxi l]

/-- **T13-1M's buffered core for every clip containing a band, white-noise model.** -/
theorem s08_t131mBufCore_band_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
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
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) {ε : ℝ} :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Ω → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (z : Space d) (Rc : ℝ), s08BandK r₀ r₁ η ⊆ t21r4UnitRegion z Rc →
        ∀ j : ℕ, 1 + t131mBuf j ≤ r₀ → r₁ + t131mBuf j < 64 → ∀ (N L : ℕ) (ω : Ω), L₀ ≤ L →
        2 * (C * recordRatio (s08SrcA P ξ p ρ Fd)
          (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
            Real.exp (-(c * Real.log 2) * L)) ≤ ε →
        t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
            (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
            (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hreg⟩ :=
    s08_regionCoreExcess_actual hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1
      hθ hpSmall hsmall hr₀ hr hη hηr (ε := ε)
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom,
    fun z Rc hsub j hj1 hj64 N L ω hL hcoef => ?_⟩
  have hδ := (t131mBuf_pos j).le
  unfold t131mBufCore
  refine hreg _ _ _ ?_ ?_ ?_ N L ω hL hcoef
  · exact hsub.trans (self_subset_cthickening _)
  · exact (cthickening_cbox_subset hδ).trans fun x hx i => (hx i).trans hj1
  · exact obox_subset_compl_cthickening hδ hj64

/-- **T13-1M's buffered core over every clip containing a template band: uniform moments,
white-noise model.** -/
theorem s08_t131mBufCore_band_moments [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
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
      ∀ (z : Space d) (Rc : ℝ) (k : ℕ), 2 ≤ k → k ≤ 62 →
        s08BandK (k : ℝ) ((k : ℝ) + 1 / 2) (1 / 4) ⊆ t21r4UnitRegion z Rc →
        ∀ (j N : ℕ) (ω : Ω),
          t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
              (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
            ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
              (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Yh N ω := by
  classical
  set RRf := recordRatio (s08SrcA P ξ p ρ Fd)
    (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) with hRRf
  set Bf := combinedEnvelope (s08SrcA P ξ p ρ Fd)
    (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) with hBf
  have hk : ∀ k : ℕ, ∃ (L₀ : ℕ) (C c : ℝ) (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      0 < C ∧ 0 < c ∧ (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      (2 ≤ k → k ≤ 62 → ∀ (z : Space d) (Rc : ℝ),
        s08BandK (k : ℝ) ((k : ℝ) + 1 / 2) (1 / 4) ⊆ t21r4UnitRegion z Rc →
        ∀ (j N L : ℕ) (ω : Ω), L₀ ≤ L →
        2 * (C * RRf N * Real.exp (-(c * Real.log 2) * L)) ≤ ε →
        t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
            (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
          ENNReal.ofReal (Bf N) * Y N L ω) := by
    intro k
    by_cases hk : 2 ≤ k ∧ k ≤ 62
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hk62 : (k : ℝ) ≤ 62 := by exact_mod_cast hk.2
      obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hY⟩ :=
        s08_t131mBufCore_band_actual hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀
          hp₁ hθ1 hθ hpSmall hsmall (r₀ := k) (r₁ := k + 1 / 2) (η := 1 / 4) (by linarith)
          (by linarith) (by norm_num) (by linarith) (ε := ε)
      refine ⟨L₀, C, c, Y, hC, hc, hYm, fun q hq => ?_, fun _ _ z Rc hsub j N L ω hL hco => ?_⟩
      · obtain ⟨Cq, -, h⟩ := hmom q hq
        exact ⟨Cq, h⟩
      · have hb := t131mBuf_le_one j
        exact hY z Rc hsub j (by linarith) (by linarith) N L ω hL hco
    · refine ⟨1, 1, 1, fun _ _ _ => 0, one_pos, one_pos, fun _ _ => measurable_const,
        fun q hq => ⟨0, fun N L _ => ?_⟩, fun h2 h62 => absurd ⟨h2, h62⟩ hk⟩
      simp [ENNReal.zero_rpow_of_pos hq]
  choose L₀f Cf cf Yf hCf hcf hYm hmom hY using hk
  have hev : ∀ k : ℕ, ∃ Lk : ℕ, ∀ L ≥ Lk,
      2 * (Cf k * KR * Real.exp (-(cf k * Real.log 2) * L)) < ε := by
    intro k
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Tendsto (fun L : ℕ => Real.exp (-(cf k * Real.log 2) * L)) atTop (𝓝 0) := by
      have : Tendsto (fun L : ℕ => -(cf k * Real.log 2) * (L : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by nlinarith [hcf k])
      exact Real.tendsto_exp_atBot.comp this
    have h2 := (h1.const_mul (Cf k * KR)).const_mul 2
    simp only [mul_zero] at h2
    exact eventually_atTop.mp (h2.eventually (gt_mem_nhds hε))
  choose Lk hLk using hev
  set Lst : ℕ := (Finset.range 63).sup fun k => max (L₀f k) (Lk k) with hLst
  have hLst_ge : ∀ k ∈ Finset.range 63, L₀f k ≤ Lst ∧ Lk k ≤ Lst := fun k hk => by
    have := Finset.le_sup (f := fun k => max (L₀f k) (Lk k)) hk
    exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
  refine ⟨fun N ω => ∑ k ∈ Finset.range 63, Yf k N Lst ω,
    fun N => Finset.measurable_sum _ fun k _ => hYm k N Lst, fun q hq => ?_,
    fun z Rc k hk2 hk62 hsub j N ω => ?_⟩
  · set q' := max q 1 with hq'
    have hq'1 : 1 ≤ q' := le_max_right _ _
    have hq'0 : 0 < q' := lt_of_lt_of_le one_pos hq'1
    have hC := fun k => hmom k q' hq'0
    choose Cq hCq using hC
    refine ⟨1 + ((Finset.range 63).card : ℝ≥0∞) ^ (q' - 1) *
        ∑ k ∈ Finset.range 63, ENNReal.ofReal (Real.exp (Cq k * Lst)), ?_, fun N => ?_⟩
    · refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ?_ ?_⟩
      · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
      · exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
    · calc ∫⁻ ω, (∑ k ∈ Finset.range 63, Yf k N Lst ω) ^ q ∂P
          ≤ ∫⁻ ω, (1 + (∑ k ∈ Finset.range 63, Yf k N Lst ω) ^ q') ∂P :=
            lintegral_mono fun ω => s08_rpow_le_one_add_rpow hq.le (le_max_left _ _)
        _ ≤ ∫⁻ ω, (1 + ((Finset.range 63).card : ℝ≥0∞) ^ (q' - 1) *
              ∑ k ∈ Finset.range 63, Yf k N Lst ω ^ q') ∂P :=
            lintegral_mono fun ω => add_le_add le_rfl
              (ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.range 63)
                (f := fun k => Yf k N Lst ω) hq'1)
        _ = 1 + ((Finset.range 63).card : ℝ≥0∞) ^ (q' - 1) *
              ∑ k ∈ Finset.range 63, ∫⁻ ω, Yf k N Lst ω ^ q' ∂P := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul _ (Finset.measurable_sum _ fun k _ =>
                (hYm k N Lst).pow_const _),
              lintegral_finsetSum _ fun k _ => (hYm k N Lst).pow_const _]
        _ ≤ 1 + ((Finset.range 63).card : ℝ≥0∞) ^ (q' - 1) *
              ∑ k ∈ Finset.range 63, ENNReal.ofReal (Real.exp (Cq k * Lst)) := by
            gcongr with k hk
            exact hCq k N Lst (hLst_ge k hk).1
  · have hkr : k ∈ Finset.range 63 := Finset.mem_range.mpr (by omega)
    have hco : 2 * (Cf k * RRf N * Real.exp (-(cf k * Real.log 2) * Lst)) ≤ ε := by
      have h := (hLk k Lst (hLst_ge k hkr).2).le
      have hmono : Cf k * RRf N * Real.exp (-(cf k * Real.log 2) * Lst) ≤
          Cf k * KR * Real.exp (-(cf k * Real.log 2) * Lst) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRR N) (hCf k).le)
          (Real.exp_pos _).le
      linarith
    refine (hY k hk2 hk62 z Rc hsub j N Lst ω (hLst_ge k hkr).1 hco).trans ?_
    exact mul_le_mul' le_rfl (Finset.single_le_sum (f := fun k => Yf k N Lst ω)
      (fun _ _ => zero_le) hkr)

/-- **The explicit clip condition** (centred or far, with the outer cube containing the band). -/
theorem s08_t131mBufCore_clip_moments [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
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
      ∀ (z : Space d) (Rc : ℝ) (k : ℕ), 2 ≤ k → k ≤ 62 →
        (cubicalRadius z + Rc / 4 ≤ (k : ℝ) - 1 / 4 ∨
          (k : ℝ) + 3 / 4 + Rc / 4 ≤ cubicalRadius z) →
        (k : ℝ) + 3 / 4 + cubicalRadius z ≤ 4 * Rc →
        ∀ (j N : ℕ) (ω : Ω),
          t131mBufCore (s08PrelimitMetric ξ ρ Fd N ω) (t21r4UnitRegion z Rc)
              (cbox (0 : Space d) 1) (obox (0 : Space d) 64) ε j ≤
            ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
              (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Yh N ω := by
  obtain ⟨Yh, hYm, hmom, hY⟩ :=
    s08_t131mBufCore_band_moments hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁
      hθ1 hθ hpSmall hsmall hε hRR
  refine ⟨Yh, hYm, hmom, fun z Rc k hk2 hk62 hin hout => hY z Rc k hk2 hk62 ?_⟩
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk62' : (k : ℝ) ≤ 62 := by exact_mod_cast hk62
  rcases hin with hin | hin
  · exact s08BandK_subset_unitRegion (by linarith) (by linarith) (by linarith) (by linarith)
  · exact s08BandK_subset_unitRegion_far (by linarith) (by linarith) (by linarith) (by linarith)

end PositiveQMetric

#print axioms PositiveQMetric.s08BandK_subset_unitRegion_far
#print axioms PositiveQMetric.s08_t131mBufCore_band_actual
#print axioms PositiveQMetric.s08_t131mBufCore_band_moments
#print axioms PositiveQMetric.s08_t131mBufCore_clip_moments
