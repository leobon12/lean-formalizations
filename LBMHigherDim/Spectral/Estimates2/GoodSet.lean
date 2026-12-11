import LBMHigherDim.Spectral.Estimates2.Meas

/-!
# The good-set argument of Lemma 5.18 (packet LBM-SPEC3; blueprint L3, Lemma 5.18, Step 3)

`SpecEst2.ae_setLIntegral_Ioc_eq_top`: let `f : ℝ → X → [0,∞]` be jointly measurable, `e > 1`, and assume that for every
`ε > 0` there are `s > 0`, `t₀ > 0` with `P(f(t,·) < s t^{−e}) ≤ ε` for all `t ∈ (0,t₀)`. Then a.s.
`∫_0^1 f(t,·) dt = ∞`.

Proof (a variant of the blueprint's, without "i.o."): fix `K` and `ε`; choose `a ∈ (0, min(t₀,1))` with
`s a^{1−e}/4 > K`, and `B = (a/2, a]`. By Tonelli the bad times `G_x = {t ∈ B : f(t,x) < s t^{−e}}` have
`E|G_x| ≤ ε|B|`, so `P(|G_x| ≥ a/4) ≤ 2ε` (Markov). If `|G_x| < a/4` then `|B∖G_x| ≥ a/4` and
`∫_0^1 f(t,x)dt ≥ s a^{−e} a/4 > K`. Hence `P(∫ ≤ K) ≤ 2ε` for every `ε`, i.e. `= 0`, for every `K`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace LBMHigherDim

namespace SpecEst2

theorem measure_setLIntegral_le_le {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {f : ℝ → X → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {e : ℝ} (he : 1 < e) (K : ℕ) {ε s t₀ : ℝ} (hε : 0 < ε)
    (hs : 0 < s) (ht₀ : 0 < t₀)
    (hP : ∀ t ∈ Ioo 0 t₀, P {x | f t x < ENNReal.ofReal (s * t ^ (-e))} ≤ ENNReal.ofReal ε) :
    P {x | ∫⁻ t in Ioc (0 : ℝ) 1, f t x ≤ K} ≤ ENNReal.ofReal (2 * ε) := by
  set b : ℝ := (4 * (K + 1) / s) ^ (1 - e)⁻¹ with hb
  have hbpos : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  set a : ℝ := min (min (t₀ / 2) 1) b with ha
  have hapos : 0 < a := lt_min (lt_min (by linarith) one_pos) hbpos
  have hat₀ : a < t₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hab : a ≤ b := min_le_right _ _
  have hpow : 4 * (K + 1) / s ≤ a ^ (1 - e) := by
    have h1 : b ^ (1 - e) = 4 * (K + 1) / s := Real.rpow_inv_rpow (by positivity) (by linarith)
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos hapos hab (by linarith)
  set B : Set ℝ := Ioc (a / 2) a with hB
  set S : Set (ℝ × X) := {p | p.1 ∈ B ∧ f p.1 p.2 < ENNReal.ofReal (s * p.1 ^ (-e))} with hS
  have hSm : MeasurableSet S := by
    refine (measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_lt hf ?_)
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))
  -- Tonelli
  have hT : ∫⁻ x, volume ((fun t => (t, x)) ⁻¹' S) ∂P ≤ ENNReal.ofReal ε * ENNReal.ofReal (a / 2) := by
    rw [← Measure.prod_apply_symm hSm, Measure.prod_apply hSm]
    have hle : ∀ t, P (Prod.mk t ⁻¹' S) ≤ B.indicator (fun _ => ENNReal.ofReal ε) t := by
      intro t
      by_cases htB : t ∈ B
      · rw [indicator_of_mem htB]
        refine (measure_mono fun x hx => hx.2).trans (hP t ⟨?_, ?_⟩)
        · exact (half_pos hapos).trans htB.1
        · exact htB.2.trans_lt hat₀
      · rw [indicator_of_notMem htB]
        have : Prod.mk t ⁻¹' S = ∅ := by
          ext x; simp only [hS, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun h => absurd h htB
        rw [this, measure_empty]
    refine (lintegral_mono hle).trans (le_of_eq ?_)
    rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc]
    congr 2; ring
  -- Markov
  have hM : P {x | ENNReal.ofReal (a / 4) ≤ volume ((fun t => (t, x)) ⁻¹' S)} ≤ ENNReal.ofReal (2 * ε) := by
    refine (meas_ge_le_lintegral_div (measurable_measure_prodMk_right hSm).aemeasurable
      (by simpa using (by positivity : 0 < a / 4)) ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul (hT.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine le_trans (measure_mono fun x hx => ?_) hM
  simp only [mem_ofPred_eq] at hx ⊢
  by_contra hlt
  push Not at hlt
  set G : Set ℝ := (fun t => (t, x)) ⁻¹' S with hG
  have hvol : ENNReal.ofReal (a / 4) ≤ volume (B \ G) := by
    calc ENNReal.ofReal (a / 4) = ENNReal.ofReal (a / 2) - ENNReal.ofReal (a / 4) := by
          rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
      _ ≤ volume B - volume G := by
          rw [hB, Real.volume_Ioc, show a - a / 2 = a / 2 by ring]
          exact tsub_le_tsub le_rfl hlt.le
      _ ≤ volume (B \ G) := le_measure_sdiff
  have hlow : ∀ t ∈ B \ G, ENNReal.ofReal (s * a ^ (-e)) ≤ f t x := by
    intro t ht
    have htpos : 0 < t := (half_pos hapos).trans ht.1.1
    have hnot : ¬ f t x < ENNReal.ofReal (s * t ^ (-e)) := fun h' => ht.2 ⟨ht.1, h'⟩
    push Not at hnot
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hnot
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos htpos ht.1.2 (by linarith)) hs.le
  have hBsub : B \ G ⊆ Ioc (0 : ℝ) 1 := fun t ht => ⟨(half_pos hapos).trans ht.1.1, ht.1.2.trans ha1⟩
  have hfx : Measurable fun t => f t x := hf.comp (measurable_id.prodMk measurable_const)
  have hge : ENNReal.ofReal (s * a ^ (-e)) * ENNReal.ofReal (a / 4) ≤ ∫⁻ t in Ioc (0 : ℝ) 1, f t x := by
    calc _ ≤ ENNReal.ofReal (s * a ^ (-e)) * volume (B \ G) := mul_le_mul' le_rfl hvol
      _ = ∫⁻ t in B \ G, ENNReal.ofReal (s * a ^ (-e)) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ t in B \ G, f t x := setLIntegral_mono hfx hlow
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, f t x := lintegral_mono_set hBsub
  have hK : (K : ℝ≥0∞) < ENNReal.ofReal (s * a ^ (-e)) * ENNReal.ofReal (a / 4) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have e1 : s * a ^ (-e) * (a / 4) = s * a ^ (1 - e) / 4 := by
      rw [Real.rpow_sub hapos, Real.rpow_one, Real.rpow_neg hapos.le]; field_simp
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left hpow hs.le
    have e2 : s * (4 * (K + 1) / s) = 4 * (K + 1) := by field_simp
    rw [e2] at h2
    linarith
  exact absurd (hge.trans hx) (not_le.2 hK)

/-- **The good-set argument** (blueprint L3, Lemma 5.18, Steps 2–3): if `f` is jointly measurable, `e > 1`, and for every
`ε > 0` there are `s, t₀ > 0` with `P(f(t,·) < s t^{−e}) ≤ ε` for `t ∈ (0,t₀)`, then a.s. `∫_0^1 f(t,·) dt = ∞`. -/
theorem ae_setLIntegral_Ioc_eq_top {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {f : ℝ → X → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {e : ℝ} (he : 1 < e)
    (h : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀,
      P {x | f t x < ENNReal.ofReal (s * t ^ (-e))} ≤ ENNReal.ofReal ε) :
    ∀ᵐ x ∂P, ∫⁻ t in Ioc (0 : ℝ) 1, f t x = ⊤ := by
  have hzero : ∀ K : ℕ, P {x | ∫⁻ t in Ioc (0 : ℝ) 1, f t x ≤ K} = 0 := by
    intro K
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    obtain ⟨s, hs, t₀, ht₀, hP⟩ := h (ε / 2) (by positivity)
    refine (measure_setLIntegral_le_le hf he K (by positivity) hs ht₀ hP).trans (le_of_eq ?_)
    rw [show 2 * ((ε : ℝ) / 2) = ε by ring, ENNReal.ofReal_coe_nnreal]
  rw [ae_iff]
  have hsub : {x | ¬ ∫⁻ t in Ioc (0 : ℝ) 1, f t x = ⊤} ⊆ ⋃ K : ℕ, {x | ∫⁻ t in Ioc (0 : ℝ) 1, f t x ≤ K} := by
    intro x hx
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hx
    exact mem_iUnion.2 ⟨K, hK.le⟩
  exact measure_mono_null hsub (measure_iUnion_null hzero)

end SpecEst2

end LBMHigherDim
