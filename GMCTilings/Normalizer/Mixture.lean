import GMCTilings.Normalizer.Claim

/-!
# Proposition 4.4, Steps 2–3 along the level mixture (ruling G10)

`coneW_le_add`: for each `z`, the expectation of `𝔚` under the cone is at most `e^{αε} liminf φ_n(z)` plus the error, where `φ_n(z)` is the average of (4.f) over the levels `b ∈ (0, n]`.
T3 couples the mixture; here the same comparison is the inequality `coneW_zoomField_le` integrated against the level average, using Input 4.H for the bounded functionals `𝔚`, `𝔈`.

`coneW_le_liminf`: the limit `ε ↓ 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The level average, shifted to `(0, n]`. -/
lemma setLIntegral_Ioc_shift (H : ℝ → ℝ≥0∞) (c n : ℝ) : ∫⁻ y in Ioc c (c + n), H y = ∫⁻ b in Ioc (0 : ℝ) n, H (b + c) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) ((Ioc c (c + n)).indicator H) c]
  refine lintegral_congr fun b => ?_
  by_cases hb : b ∈ Ioc (0 : ℝ) n
  · have : b + c ∈ Ioc c (c + n) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rw [indicator_of_mem this, indicator_of_mem hb]
  · have : b + c ∉ Ioc c (c + n) := fun h => hb ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem this, indicator_of_notMem hb]

/-- The Cesàro average of an antitone function which tends to `0`. -/
theorem tendsto_cesaro_antitone {p : ℝ → ℝ≥0∞} (h1 : ∀ b, p b ≤ 1) (hlim : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal n)⁻¹ * ∫⁻ b in Ioc (0 : ℝ) n, p b) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by simp)
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ2))
  set B₁ := max B₀ 0 with hB₁
  have hinv : Tendsto (fun n : ℕ => (ENNReal.ofReal n)⁻¹ * ENNReal.ofReal B₁) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (ENNReal.ofReal n)⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_inv_nat_nhds_zero
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr (ENNReal.ofReal_ne_top (r := B₁)))
    simpa using h3
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 hinv) (δ / 2) hδ2
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnne : ENNReal.ofReal n ≠ 0 := (ENNReal.ofReal_pos.2 hn0).ne'
  have hint : ∫⁻ b in Ioc (0 : ℝ) n, p b ≤ ENNReal.ofReal B₁ + ENNReal.ofReal n * (δ / 2) := by
    calc ∫⁻ b in Ioc (0 : ℝ) n, p b ≤ ∫⁻ b in Ioc (0 : ℝ) n, ((Iio B₁).indicator (fun _ => 1) b + δ / 2) := by
          refine lintegral_mono fun b => ?_
          by_cases hb : b < B₁
          · rw [indicator_of_mem (show b ∈ Iio B₁ from hb)]
            exact (h1 b).trans le_self_add
          · have hbB : B₀ ≤ b := (le_max_left _ _).trans (not_lt.1 hb)
            exact (hB₀ b hbB).le.trans le_add_self
      _ = (∫⁻ b in Ioc (0 : ℝ) n, (Iio B₁).indicator (fun _ => 1) b) + ENNReal.ofReal n * (δ / 2) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero]
          congr 1
          exact mul_comm _ _
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          rw [setLIntegral_indicator measurableSet_Iio, setLIntegral_one]
          calc volume (Iio B₁ ∩ Ioc (0 : ℝ) n) ≤ volume (Ioc (0 : ℝ) B₁) := measure_mono fun b hb => ⟨hb.2.1, (le_of_lt hb.1)⟩
            _ = ENNReal.ofReal B₁ := by rw [Real.volume_Ioc, sub_zero]
  calc (ENNReal.ofReal n)⁻¹ * ∫⁻ b in Ioc (0 : ℝ) n, p b ≤ (ENNReal.ofReal n)⁻¹ * (ENNReal.ofReal B₁ + ENNReal.ofReal n * (δ / 2)) := by gcongr
    _ = (ENNReal.ofReal n)⁻¹ * ENNReal.ofReal B₁ + δ / 2 := by
        rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hnne ENNReal.ofReal_ne_top, one_mul]
    _ ≤ δ / 2 + δ / 2 := by gcongr; exact hN n hnN
    _ = δ := ENNReal.add_halves δ

/-- The limit of an inequality with one convergent term. -/
lemma le_mul_liminf_add {a φ b : ℕ → ℝ≥0∞} {a' β c : ℝ≥0∞} (hc : c ≠ ⊤) (ha : Tendsto a atTop (𝓝 a')) (hb : Tendsto b atTop (𝓝 β))
    (hle : ∀ n, a n ≤ c * φ n + b n) : a' ≤ c * liminf φ atTop + β := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hcon
  have hβt : β ≠ ⊤ := fun h => by simp [h] at hcon
  have hLt : c * liminf φ atTop ≠ ⊤ := fun h => by simp [h] at hcon
  have hr2 : (0 : ℝ≥0∞) < ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_pos]
    exact half_pos hr0
  have hle1 : β < β + ((r / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.lt_add_right hβt hr2.ne'
  have hle2 : c * liminf φ atTop < c * liminf φ atTop + ((r / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.lt_add_right hLt hr2.ne'
  have hsum : (c * liminf φ atTop + ((r / 2 : ℝ≥0) : ℝ≥0∞)) + (β + ((r / 2 : ℝ≥0) : ℝ≥0∞)) < a' := by
    refine lt_of_le_of_lt (le_of_eq ?_) hr
    have e : (r : ℝ≥0∞) = ((r / 2 : ℝ≥0) : ℝ≥0∞) + ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, add_halves]
    rw [e]
    ring
  have hL : liminf (fun n => c * φ n) atTop < c * liminf φ atTop + ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
    rwa [ENNReal.liminf_const_mul_of_ne_top hc]
  have hf := frequently_lt_of_liminf_lt (by isBoundedDefault) hL
  have he1 := ha.eventually (lt_mem_nhds hsum)
  have he2 := hb.eventually (gt_mem_nhds hle1)
  obtain ⟨n, hn, hn1, hn2⟩ := (hf.and_eventually (he1.and he2)).exists
  have h3 := hle n
  have h4 : c * φ n + b n < (c * liminf φ atTop + ((r / 2 : ℝ≥0) : ℝ≥0∞)) + (β + ((r / 2 : ℝ≥0) : ℝ≥0∞)) :=
    ENNReal.add_lt_add hn hn2
  exact absurd (h3.trans_lt h4) (not_lt.2 hn1.le)

/-! ### The comparison along the mixture -/

section Mix

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- A bounded measurable functional along the level averages, shifted to `(0, n]`. -/
theorem tendsto_avg (hd : 2 ≤ d) (hI : Input4H d γ) (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {z : Euc d} (hz : z ∈ D0 d) (c : ℝ)
    {F : DistRd d → ℝ≥0∞} (hF : Measurable F) {B : ℝ} (hB : 0 < B) (hFB : ∀ f, F f ≤ ENNReal.ofReal B) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal n)⁻¹ * ∫⁻ b in Ioc (0 : ℝ) n, ∫⁻ g, F (zoomField d γ z (b + c) g) ∂normLGFLaw d) atTop (𝓝 (∫⁻ f, F f ∂P.map h)) := by
  refine (tendsto_levelAverage hd hI H hz c hF hB hFB).congr fun n => ?_
  rw [setLIntegral_Ioc_shift]

lemma coneW_le (d : ℕ) (β₁ β₂ R : ℝ) (A : ℝ≥0∞) (f : DistRd d) : coneW d β₁ β₂ R A f ≤ A := by
  have := isFiniteMeasure_restrict_closedBall β₁ f R
  exact rootW_le R A (isPoissonLaw_pppLaw _)

lemma coneE_le (d : ℕ) (β₁ R K : ℝ) (f : DistRd d) : coneE d β₁ R K f ≤ 1 := nzProb_le_one _

/-- The integrated inequality, for one level. -/
theorem lintegral_coneW_zoom_le (hγ : InRange d γ) {R ε K₀ : ℝ} (A : ℝ≥0∞) (hAt : A ≠ ⊤) {z : Euc d} (hR : 0 < R) (hε : 0 ≤ ε)
    (hK₀ : ∀ r, 0 < r → r ≤ Real.exp (-K₀) → (∀ u, simT r z u ∈ closedBall (0 : Euc d) R → u ∈ D0 d) ∧
      ∀ u, simT r z u ∈ closedBall (0 : Euc d) R → |fZ d (alpha d γ) z u - fZ d (alpha d γ) z z| ≤ ε)
    (hGγ : ∀ᵐ g ∂normLGFLaw d, ∃ μ, IsGMCLimit γ (gZ (alpha d γ) z g) μ) (hGα : ∀ᵐ g ∂normLGFLaw d, ∃ μ, IsGMCLimit (alpha d γ) (gZ (alpha d γ) z g) μ)
    (hreg : ∀ᵐ g ∂normLGFLaw d, IsRegularAt (coupling d γ) z (gZ (alpha d γ) z g)) (b : ℝ) :
    ∫⁻ g, coneW d γ (alpha d γ) R A (zoomField d γ z (b + fZ d (alpha d γ) z z) g) ∂normLGFLaw d ≤
      ENNReal.ofReal (Real.exp (alpha d γ * ε)) * tZ d γ A z b +
        (ENNReal.ofReal (Real.exp (alpha d γ * ε)) + 1) * A * (∫⁻ g, coneE d γ R (Real.exp (γ * ε) - Real.exp (-(γ * ε))) (zoomField d γ z (b + fZ d (alpha d γ) z z) g) ∂normLGFLaw d) +
        A * normLGFLaw d (lowEvent (coupling d γ) z (alpha d γ) K₀ (b + fZ d (alpha d γ) z z)) := by
  have hd2 : 2 ≤ d := by have := hγ.three_le; omega
  have hprob := (normLGFLaw_spec d hd2).1
  set c := ENNReal.ofReal (Real.exp (alpha d γ * ε)) with hc
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmF : Measurable fun g : DistRd d => c * rootFz d γ (Real.exp (γ * b)) A (g + insF (alpha d γ) z) z :=
    (measurable_rootFz γ A measurable_const (measurable_add_insF hd2 _ measurable_id measurable_const) measurable_const).const_mul c
  have hLm := measurableSet_lowEvent (coupling d γ) z (alpha d γ) K₀ (b + fZ d (alpha d γ) z z)
  have hmL : Measurable fun g : DistRd d => A * (lowEvent (coupling d γ) z (alpha d γ) K₀ (b + fZ d (alpha d γ) z z)).indicator 1 g :=
    (measurable_one.indicator hLm).const_mul A
  have hce : (c + 1) * A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hct, ENNReal.one_ne_top⟩) hAt
  calc ∫⁻ g, coneW d γ (alpha d γ) R A (zoomField d γ z (b + fZ d (alpha d γ) z z) g) ∂normLGFLaw d
      ≤ ∫⁻ g, (c * rootFz d γ (Real.exp (γ * b)) A (g + insF (alpha d γ) z) z +
          (c + 1) * A * coneE d γ R (Real.exp (γ * ε) - Real.exp (-(γ * ε))) (zoomField d γ z (b + fZ d (alpha d γ) z z) g) +
          A * (lowEvent (coupling d γ) z (alpha d γ) K₀ (b + fZ d (alpha d γ) z z)).indicator 1 g) ∂normLGFLaw d := by
        refine lintegral_mono_ae ?_
        filter_upwards [hGγ, hGα, hreg] with g h1 h2 h3
        exact coneW_zoomField_le hγ A hR hε hK₀ h1 h2 h3 b
    _ = _ := by
        rw [lintegral_add_right _ hmL, lintegral_add_left hmF, lintegral_const_mul' _ _ hct, lintegral_const_mul' _ _ hce,
          lintegral_const_mul' _ _ hAt, lintegral_indicator_one hLm]
        rfl

/-- **Steps 2–3 along the mixture.** -/
theorem coneW_le_add (hγ : InRange d γ) (hI : Input4H d γ) (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {z : Euc d} (hz : z ∈ D0 d)
    (hGγ : ∀ᵐ g ∂normLGFLaw d, ∃ μ, IsGMCLimit γ (gZ (alpha d γ) z g) μ) (hGα : ∀ᵐ g ∂normLGFLaw d, ∃ μ, IsGMCLimit (alpha d γ) (gZ (alpha d γ) z g) μ)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) {A : ℝ≥0∞} (hA0 : A ≠ 0) (hAt : A ≠ ⊤) :
    ∫⁻ f, coneW d γ (alpha d γ) R A f ∂P.map h ≤ ENNReal.ofReal (Real.exp (alpha d γ * ε)) * liminf (phiZ d γ A z) atTop +
      (ENNReal.ofReal (Real.exp (alpha d γ * ε)) + 1) * A * ∫⁻ f, coneE d γ R (Real.exp (γ * ε) - Real.exp (-(γ * ε))) f ∂P.map h := by
  have hd2 : 2 ≤ d := by have := hγ.three_le; omega
  have hd1 : 1 ≤ d := by omega
  have hprob := (normLGFLaw_spec d hd2).1
  obtain ⟨K₀, hK₀⟩ := exists_good_radius hd2 hz (alpha d γ) hR hε
  have hreg := hI.regular z hz
  set c₀ := fZ d (alpha d γ) z z with hc₀
  set K := Real.exp (γ * ε) - Real.exp (-(γ * ε)) with hK
  have hApos : 0 < A.toReal := ENNReal.toReal_pos hA0 hAt
  have ha := tendsto_avg hd2 hI H hz c₀ (measurable_coneW d γ (alpha d γ) R A) hApos (fun f => by
    rw [ENNReal.ofReal_toReal hAt]
    exact coneW_le d γ _ R A f)
  have hv := tendsto_avg hd2 hI H hz c₀ (measurable_coneE d γ R K) one_pos (fun f => by
    rw [ENNReal.ofReal_one]
    exact coneE_le d γ R K f)
  -- the low event
  set p : ℝ → ℝ≥0∞ := fun b => normLGFLaw d (lowEvent (coupling d γ) z (alpha d γ) K₀ (b + c₀)) with hp
  have hpm : Measurable p := by
    refine Antitone.measurable fun b b' hb => measure_mono (lowEvent_antitone _ _ _ _ (by linarith))
  have hp1 : ∀ b, p b ≤ 1 := fun b => prob_le_one
  have hpl : Tendsto p atTop (𝓝 0) :=
    (tendsto_measure_lowEvent hd2 hreg).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hw := tendsto_cesaro_antitone hp1 hpl
  set c := ENNReal.ofReal (Real.exp (alpha d γ * ε)) with hc
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hce : (c + 1) * A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hct, ENNReal.one_ne_top⟩) hAt
  have hb := fun b => lintegral_coneW_zoom_le hγ (b := b) A hAt hR hε.le hK₀ hGγ hGα hreg
  -- the remainder
  have hrem : Tendsto (fun n : ℕ => (c + 1) * A * ((ENNReal.ofReal n)⁻¹ * ∫⁻ b in Ioc (0 : ℝ) n, ∫⁻ g, coneE d γ R K (zoomField d γ z (b + c₀) g) ∂normLGFLaw d) +
      A * ((ENNReal.ofReal n)⁻¹ * ∫⁻ b in Ioc (0 : ℝ) n, p b)) atTop (𝓝 ((c + 1) * A * ∫⁻ f, coneE d γ R K f ∂P.map h)) := by
    have h1 := ENNReal.Tendsto.const_mul (a := (c + 1) * A) hv (Or.inr hce)
    have h2 := ENNReal.Tendsto.const_mul (a := A) hw (Or.inr hAt)
    have h3 := h1.add h2
    simpa using h3
  refine le_mul_liminf_add hct ha hrem fun n => ?_
  have hTm : Measurable fun b : ℝ => tZ d γ A z b := (measurable_tZ_param hd2 γ A).comp (measurable_const.prodMk measurable_id)
  have hint : ∫⁻ b in Ioc (0 : ℝ) n, ∫⁻ g, coneW d γ (alpha d γ) R A (zoomField d γ z (b + c₀) g) ∂normLGFLaw d ≤
      c * (∫⁻ b in Ioc (0 : ℝ) n, tZ d γ A z b) + ((c + 1) * A * (∫⁻ b in Ioc (0 : ℝ) n, ∫⁻ g, coneE d γ R K (zoomField d γ z (b + c₀) g) ∂normLGFLaw d) +
        A * ∫⁻ b in Ioc (0 : ℝ) n, p b) := by
    calc _ ≤ ∫⁻ b in Ioc (0 : ℝ) n, (c * tZ d γ A z b + (c + 1) * A * (∫⁻ g, coneE d γ R K (zoomField d γ z (b + c₀) g) ∂normLGFLaw d) + A * p b) :=
          lintegral_mono fun b => hb b
      _ = _ := by
          rw [lintegral_add_right _ (hpm.const_mul A), lintegral_add_left (hTm.const_mul c), lintegral_const_mul' _ _ hct, lintegral_const_mul' _ _ hce,
            lintegral_const_mul' _ _ hAt, add_assoc]
  unfold phiZ
  calc _ ≤ (ENNReal.ofReal n)⁻¹ * (c * (∫⁻ b in Ioc (0 : ℝ) n, tZ d γ A z b) + ((c + 1) * A * (∫⁻ b in Ioc (0 : ℝ) n, ∫⁻ g, coneE d γ R K (zoomField d γ z (b + c₀) g) ∂normLGFLaw d) +
        A * ∫⁻ b in Ioc (0 : ℝ) n, p b)) := by gcongr
    _ = _ := by ring

end Mix

end GMCTilings.Normalizer
