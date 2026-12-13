import LQGMetric.Statement.LFPP
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# F Lemma 8.1: stability of the median (packet P-L81, worker PF-DET)

F p. 19, Lemma 8.1: "Let `H` be a centered nondegenerate Gaussian and let `Z_ξ = H + R_ξ`. Suppose that for every fixed
`1 ≤ q < ∞`, `‖R_ξ‖_{L^q} ≤ C_q ξ^ν` for all sufficiently small `ξ`. Then for every `0 < r < ν`,
`|med Z_ξ| ≤ C_r ξ^r` for all sufficiently small `ξ`."

The median is F's lower median `med X = inf {t : P[X ≤ t] ≥ 1/2}` (F (1.7)), i.e. `LQGMetric.lowerMedian`
(`lqg_metric/LQGMetric/Statement/LFPP.lean:60`), the one used by the frozen surface (`IsLowerMedianOne`).

* `abs_lowerMedian_le_of_split`: the deterministic core (no measurability needed): if
  `P[H ≤ −t] + P[|Z − H| > t] < 1/2 < P[H < t] − P[|Z − H| > t]`, then `|med Z| ≤ 2t`.
* `gaussianReal_anticoncentration`: for `v ≠ 0` there is `c > 0` with `N(0,v)(−∞, −t] + ct ≤ 1/2` and
  `1/2 + ct ≤ N(0,v)(−∞, t)` for `0 < t ≤ 1` (F: "the distribution function of `H` has derivative bounded below by a
  positive constant near zero").
* `median_stability_uniform`: Lemma 8.1 with constants uniform over an admissible family (what PF-81 needs), proved
  with `C_r = 1`; `median_stability`: Lemma 8.1 in PLAN-F's exact form (packet PF-L81).

Proof route (F's, with `t = ξ^s`, `r < s < ν`, in place of `t = A ξ^{νq/(q+1)}`): choose `q ∈ ℕ` with
`q(ν − s) > s`; Markov gives `P[|R_ξ| > ξ^s] ≤ C^q ξ^{q(ν−s)} = (C^q ξ^{q(ν−s)−s}) ξ^s < c ξ^s` for small `ξ`; the core
lemma gives `|med Z_ξ| ≤ 2ξ^s ≤ ξ^r` once `ξ^{s−r} ≤ 1/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace SmallParameterAllDim.F

/-- **Deterministic core of F Lemma 8.1.** If `P[H ≤ −t] + P[|Z − H| > t] < 1/2` and
`1/2 + P[|Z − H| > t] < P[H < t]`, then the lower median of `Z` lies in `[−2t, 2t]`. No measurability is needed. -/
theorem abs_lowerMedian_le_of_split {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z H : Ω → ℝ) {t : ℝ}
    (h1 : P {ω | H ω ≤ -t} + P {ω | t < |Z ω - H ω|} < 2⁻¹)
    (h2 : 2⁻¹ + P {ω | t < |Z ω - H ω|} < P {ω | H ω < t}) :
    |LQGMetric.lowerMedian P Z| ≤ 2 * t := by
  set B := {ω | t < |Z ω - H ω|} with hB
  have hBfin : P B ≠ ∞ := ne_top_of_lt (lt_of_le_of_lt le_add_self h1)
  set S := {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ P {ω | Z ω ≤ m}} with hS
  have hlow : ∀ m ∈ S, -(2 * t) ≤ m := by
    intro m hm
    by_contra hlt
    push Not at hlt
    have hsub : {ω | Z ω ≤ m} ⊆ {ω | H ω ≤ -t} ∪ B := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω
      by_cases hc : t < |Z ω - H ω|
      · exact Or.inr hc
      · left
        push Not at hc
        have := (abs_le.1 hc).1
        simp only [mem_ofPred_eq]
        linarith
    have : P {ω | Z ω ≤ m} < 2⁻¹ :=
      lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _)) h1
    exact absurd hm (not_le.2 this)
  have hup : 2 * t ∈ S := by
    have hsub : {ω | H ω < t} ⊆ {ω | Z ω ≤ 2 * t} ∪ B := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω
      by_cases hc : t < |Z ω - H ω|
      · exact Or.inr hc
      · left
        push Not at hc
        have := (abs_le.1 hc).2
        simp only [mem_ofPred_eq]
        linarith
    have h3 : 2⁻¹ + P B < P {ω | Z ω ≤ 2 * t} + P B :=
      lt_of_lt_of_le h2 ((measure_mono hsub).trans (measure_union_le _ _))
    exact ((ENNReal.add_lt_add_iff_right hBfin).1 h3).le
  have hne : S.Nonempty := ⟨2 * t, hup⟩
  have hbdd : BddBelow S := ⟨-(2 * t), hlow⟩
  have hle : LQGMetric.lowerMedian P Z ≤ 2 * t := csInf_le hbdd hup
  have hge : -(2 * t) ≤ LQGMetric.lowerMedian P Z := le_csInf hne hlow
  exact abs_le.2 ⟨hge, hle⟩

/-- `a + a ≥ 1 → a ≥ 1/2` in `ℝ≥0∞`. -/
theorem inv_two_le_of_one_le_add_self {a : ℝ≥0∞} (h : 1 ≤ a + a) : 2⁻¹ ≤ a := by
  by_contra hlt
  push Not at hlt
  have := ENNReal.add_lt_add hlt hlt
  rw [ENNReal.inv_two_add_inv_two] at this
  exact absurd h (not_le.2 this)

/-- `a + a ≤ 1 → a ≤ 1/2` in `ℝ≥0∞`. -/
theorem le_inv_two_of_add_self_le_one {a : ℝ≥0∞} (h : a + a ≤ 1) : a ≤ 2⁻¹ := by
  by_contra hlt
  push Not at hlt
  have := ENNReal.add_lt_add hlt hlt
  rw [ENNReal.inv_two_add_inv_two] at this
  exact absurd h (not_le.2 this)

/-- **Gaussian anti-concentration at the centre** (F p. 19: "the distribution function of `H` has derivative bounded
below by a positive constant near zero"). For `v ≠ 0` there is `c > 0` such that for `0 < t ≤ 1`,
`N(0,v)(−∞, −t] + ct ≤ 1/2` and `1/2 + ct ≤ N(0,v)(−∞, t)`. -/
theorem gaussianReal_anticoncentration {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      gaussianReal 0 v (Iic (-t)) + ENNReal.ofReal (c * t) ≤ 2⁻¹ ∧
      2⁻¹ + ENNReal.ofReal (c * t) ≤ gaussianReal 0 v (Iio t) := by
  set G := gaussianReal 0 v with hG
  set c := gaussianPDFReal 0 v 1 with hc
  have hcpos : 0 < c := gaussianPDFReal_pos 0 v 1 hv
  -- the density is at least `c` on `[-1, 1]`
  have hpdf : ∀ x ∈ Icc (-1 : ℝ) 1, ENNReal.ofReal c ≤ gaussianPDF 0 v x := by
    intro x hx
    rw [gaussianPDF]
    apply ENNReal.ofReal_le_ofReal
    rw [hc, gaussianPDFReal, gaussianPDFReal]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Real.sqrt_nonneg _))
    apply Real.exp_le_exp.2
    have hx2 : (x - 0) ^ 2 ≤ (1 - 0) ^ 2 := by
      rw [sub_zero, sub_zero, one_pow, sq_le_one_iff_abs_le_one]
      exact abs_le.2 hx
    have hv0 : (0 : ℝ) < 2 * (v : ℝ) := by
      have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
      linarith
    rw [div_le_div_iff_of_pos_right hv0]
    linarith
  -- lower bound on intervals inside `[-1, 1]`
  have hint : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → a ≤ b → ENNReal.ofReal (c * (b - a)) ≤ G (Ioo a b) := by
    intro a b ha hb hab
    rw [hG, gaussianReal_apply 0 hv]
    calc ENNReal.ofReal (c * (b - a)) = ∫⁻ _ in Ioo a b, ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul hcpos.le]
      _ ≤ ∫⁻ x in Ioo a b, gaussianPDF 0 v x :=
          setLIntegral_mono (measurable_gaussianPDF 0 v) (fun x hx =>
            hpdf x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  -- symmetry
  have hsymm : ∀ s : Set ℝ, MeasurableSet s → G ((fun x => -x) ⁻¹' s) = G s := by
    intro s hs
    rw [← Measure.map_apply measurable_neg hs, hG, gaussianReal_map_neg, neg_zero]
  have hIic : 2⁻¹ ≤ G (Iic 0) := by
    apply inv_two_le_of_one_le_add_self
    have h1 : G (Ici 0) = G (Iic 0) := by
      rw [← hsymm (Iic 0) measurableSet_Iic]
      congr 1
      ext x; simp
    calc (1 : ℝ≥0∞) = G univ := by rw [hG, measure_univ]
      _ = G (Iic 0 ∪ Ici 0) := by rw [Iic_union_Ici]
      _ ≤ G (Iic 0) + G (Ici 0) := measure_union_le _ _
      _ = G (Iic 0) + G (Iic 0) := by rw [h1]
  have hIio : G (Iio 0) ≤ 2⁻¹ := by
    apply le_inv_two_of_add_self_le_one
    have h1 : G (Ioi 0) = G (Iio 0) := by
      rw [← hsymm (Iio 0) measurableSet_Iio]
      congr 1
      ext x; simp
    calc G (Iio 0) + G (Iio 0) = G (Iio 0) + G (Ioi 0) := by rw [h1]
      _ = G (Iio 0 ∪ Ioi 0) := (measure_union (Set.disjoint_left.2 fun x hx hx' =>
            absurd (lt_trans (mem_Iio.1 hx) (mem_Ioi.1 hx')) (lt_irrefl _)) measurableSet_Ioi).symm
      _ ≤ G univ := measure_mono (subset_univ _)
      _ = 1 := by rw [hG, measure_univ]
  refine ⟨c, hcpos, fun t ht0 ht1 => ⟨?_, ?_⟩⟩
  · have hdisj : Disjoint (Iic (-t)) (Ioo (-t) 0) :=
      Set.disjoint_left.2 fun x hx hx' => absurd (mem_Iic.1 hx) (not_le.2 hx'.1)
    have hsub : Iic (-t) ∪ Ioo (-t) 0 ⊆ Iio 0 := by
      intro x hx
      rcases hx with hx | hx
      · exact mem_Iio.2 (lt_of_le_of_lt (mem_Iic.1 hx) (by linarith))
      · exact mem_Iio.2 hx.2
    calc G (Iic (-t)) + ENNReal.ofReal (c * t)
        = G (Iic (-t)) + ENNReal.ofReal (c * (0 - -t)) := by rw [zero_sub, neg_neg]
      _ ≤ G (Iic (-t)) + G (Ioo (-t) 0) := by
          gcongr; exact hint (-t) 0 (by linarith) (by norm_num) (by linarith)
      _ = G (Iic (-t) ∪ Ioo (-t) 0) := (measure_union hdisj measurableSet_Ioo).symm
      _ ≤ G (Iio 0) := measure_mono hsub
      _ ≤ 2⁻¹ := hIio
  · have hdisj : Disjoint (Iic 0) (Ioo 0 t) :=
      Set.disjoint_left.2 fun x hx hx' => absurd (mem_Iic.1 hx) (not_le.2 hx'.1)
    have hsub : Iic 0 ∪ Ioo 0 t ⊆ Iio t := by
      intro x hx
      rcases hx with hx | hx
      · exact mem_Iio.2 (lt_of_le_of_lt (mem_Iic.1 hx) ht0)
      · exact mem_Iio.2 hx.2
    calc 2⁻¹ + ENNReal.ofReal (c * t) = 2⁻¹ + ENNReal.ofReal (c * (t - 0)) := by rw [sub_zero]
      _ ≤ G (Iic 0) + G (Ioo 0 t) := by
          gcongr; exact hint 0 t (by norm_num) ht1 ht0.le
      _ = G (Iic 0 ∪ Ioo 0 t) := (measure_union hdisj measurableSet_Ioo).symm
      _ ≤ G (Iio t) := measure_mono hsub

/-- From `∀ᶠ ξ in 𝓝[>] 0` to an explicit interval `(0, ξ₀]`. -/
theorem exists_Ioc_of_eventually_nhdsGT {p : ℝ → Prop} (h : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), p ξ) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₀, p ξ := by
  obtain ⟨ξ₀, hξ₀, hsub⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.1 h
  exact ⟨ξ₀, hξ₀, fun ξ hξ => hsub hξ⟩

/-- `ξ^e → 0` as `ξ ↓ 0` for `e > 0`. -/
theorem tendsto_rpow_nhdsGT_zero_of_pos {e : ℝ} (he : 0 < e) :
    Tendsto (fun ξ : ℝ => ξ ^ e) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_rpow_const he.le).tendsto 0
  rw [Real.zero_rpow he.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **F Lemma 8.1 (stability of the median), uniform over admissible families.** Let `H` be a centered nondegenerate
Gaussian (`P.map H = N(0, v)`, `v ≠ 0`). Let `Z i ξ` (`i : ι`, admissible at `ξ` when `Adm ξ i`) be random variables,
a.e.-measurable when `ξ > 0` and `Adm ξ i`. Suppose that for every real `q ≥ 1` there are `ξ₃ > 0` and `C` with
`‖Z i ξ − H‖_{L^q} ≤ C ξ^ν` for `0 < ξ ≤ ξ₃` and every admissible `i`. Then for every `0 < r < ν` there are `ξ₄ > 0` and
`C'` with `|med Z i ξ| ≤ C' ξ^r` for `0 < ξ ≤ ξ₄` and every admissible `i`. Here `med` is the lower median
`LQGMetric.lowerMedian` (F (1.7)). The proof gives `C' = 1`. (For PF-81: `ι = DistRd d → ContMetric d`, `Adm ξ D` = "`D`
is strong at `(ξ, Q_d(ξ))`", so the constants are uniform over the strong metric, as (8.1) requires.) -/
theorem median_stability_uniform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hH : P.map H = gaussianReal 0 v)
    {ι : Type*} (Adm : ℝ → ι → Prop) (Z : ι → ℝ → Ω → ℝ)
    (hZ : ∀ ξ : ℝ, 0 < ξ → ∀ i, Adm ξ i → AEMeasurable (Z i ξ) P) {ν : ℝ}
    (hR : ∀ q : ℝ, 1 ≤ q → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ i, Adm ξ i →
      eLpNorm (fun ω => Z i ξ ω - H ω) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (C * ξ ^ ν)) :
    ∀ r : ℝ, 0 < r → r < ν → ∃ ξ₄ C' : ℝ, 0 < ξ₄ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₄, ∀ i, Adm ξ i →
      |LQGMetric.lowerMedian P (Z i ξ)| ≤ C' * ξ ^ r := by
  intro r hr hrν
  -- `H` is a.e.-measurable (otherwise its image measure would be `0`)
  have hHm : AEMeasurable H P := by
    by_contra hne
    have h0 := Measure.map_of_not_aemeasurable_of_ne_zero hne (IsProbabilityMeasure.ne_zero P)
    rw [hH] at h0
    have h1 : ∀ x : ℝ, gaussianReal 0 v {x} = 0 := fun x => by
      have := nullSingletonClass_gaussianReal (μ := 0) hv
      exact measure_singleton x
    rw [h0] at h1
    have h2 := h1 Classical.ofNonempty
    simp at h2
  have hlaw : ∀ s : Set ℝ, MeasurableSet s → P (H ⁻¹' s) = gaussianReal 0 v s := by
    intro s hs
    rw [← hH, Measure.map_apply_of_aemeasurable hHm hs]
  obtain ⟨c, hcpos, hc⟩ := gaussianReal_anticoncentration hv
  -- exponents
  set s : ℝ := (r + ν) / 2 with hs
  have hrs : r < s := by rw [hs]; linarith
  have hsν : s < ν := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  set q : ℕ := ⌈s / (ν - s)⌉₊ + 1 with hq
  have hq1 : (1 : ℝ) ≤ q := by rw [hq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈s / (ν - s)⌉₊]
  have hqe : s < q * (ν - s) := by
    have h1 : s / (ν - s) ≤ ⌈s / (ν - s)⌉₊ := Nat.le_ceil _
    have h2 : s / (ν - s) < q := by rw [hq]; push_cast; linarith
    rwa [div_lt_iff₀ (by linarith)] at h2
  set e : ℝ := q * (ν - s) - s with he
  have he0 : 0 < e := by rw [he]; linarith
  -- the `L^q` hypothesis
  obtain ⟨ξq, C, hξq, hRq⟩ := hR (q : ℝ) hq1
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  -- smallness conditions
  have hev : ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      ξ ∈ Ioc 0 ξq ∧ ξ ∈ Ioo 0 1 ∧ C' ^ q * ξ ^ e < c ∧ ξ ^ (s - r) < 2⁻¹ := by
    have e3 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), C' ^ q * ξ ^ e < c := by
      have ht := (tendsto_rpow_nhdsGT_zero_of_pos he0).const_mul (C' ^ q)
      rw [mul_zero] at ht
      exact ht.eventually (gt_mem_nhds hcpos)
    have e4 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ ^ (s - r) < 2⁻¹ :=
      (tendsto_rpow_nhdsGT_zero_of_pos (by linarith : 0 < s - r)).eventually
        (gt_mem_nhds (by norm_num))
    filter_upwards [Ioc_mem_nhdsGT hξq, Ioo_mem_nhdsGT one_pos, e3, e4] with ξ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ξ₀, hξ₀, hgood⟩ := exists_Ioc_of_eventually_nhdsGT hev
  refine ⟨ξ₀, 1, hξ₀, fun ξ hξ i hi => ?_⟩
  obtain ⟨hξq', ⟨hξ0, hξ1⟩, hsmall, hhalf⟩ := hgood ξ hξ
  set t : ℝ := ξ ^ s with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hξ0 s
  have ht1 : t ≤ 1 := Real.rpow_le_one hξ0.le hξ1.le hs0.le
  obtain ⟨hc1, hc2⟩ := hc t ht0 ht1
  -- Markov's inequality for `R_ξ = Z_ξ − H`
  set B := {ω | t < |Z i ξ ω - H ω|} with hB
  have hRm : AEStronglyMeasurable (fun ω => Z i ξ ω - H ω) P :=
    ((hZ ξ hξ0 i hi).sub hHm).aestronglyMeasurable
  have hBsub : B ⊆ {ω | ENNReal.ofReal t ≤ ‖Z i ξ ω - H ω‖ₑ} := by
    intro ω hω
    simp only [mem_ofPred_eq, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
  have hmarkov := meas_ge_le_mul_pow_eLpNorm_enorm P (p := (q : ℝ≥0∞)) (by simp [hq]) (by simp)
    hRm (ε := ENNReal.ofReal t) (by simpa using ht0) (by simp)
  have hnorm := hRq ξ hξq' i hi
  rw [ENNReal.ofReal_natCast] at hnorm
  have hnorm' : eLpNorm (fun ω => Z i ξ ω - H ω) q P ≤ ENNReal.ofReal (C' * ξ ^ ν) :=
    hnorm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hξ0.le _)))
  have hPB : P B ≤ ENNReal.ofReal (C' ^ q * ξ ^ e * t) := by
    calc P B ≤ P {ω | ENNReal.ofReal t ≤ ‖Z i ξ ω - H ω‖ₑ} := measure_mono hBsub
      _ ≤ (ENNReal.ofReal t)⁻¹ ^ ((q : ℝ≥0∞).toReal) *
            eLpNorm (fun ω => Z i ξ ω - H ω) q P ^ ((q : ℝ≥0∞).toReal) := hmarkov
      _ ≤ (ENNReal.ofReal t)⁻¹ ^ ((q : ℝ≥0∞).toReal) *
            (ENNReal.ofReal (C' * ξ ^ ν)) ^ ((q : ℝ≥0∞).toReal) := by
          gcongr
      _ = ENNReal.ofReal (t⁻¹ ^ q * (C' * ξ ^ ν) ^ q) := by
          rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
            ← ENNReal.ofReal_inv_of_pos ht0, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 ht0.le) _),
            ENNReal.ofReal_pow (inv_nonneg.2 ht0.le), ENNReal.ofReal_pow
              (mul_nonneg hC'0 (Real.rpow_nonneg hξ0.le _))]
      _ = ENNReal.ofReal (C' ^ q * ξ ^ e * t) := by
          congr 1
          have h1 : (ξ ^ ν) ^ q = ξ ^ (ν * q) := (Real.rpow_mul_natCast hξ0.le ν q).symm
          have h2 : t ^ q = ξ ^ (s * q) := by rw [ht]; exact (Real.rpow_mul_natCast hξ0.le s q).symm
          have h3 : ξ ^ e * t = ξ ^ (ν * q) / ξ ^ (s * q) := by
            rw [ht, ← Real.rpow_add hξ0, ← Real.rpow_sub hξ0, he]
            congr 1; ring
          have htq : 0 < t ^ q := pow_pos ht0 q
          rw [mul_assoc, h3, mul_pow, h1, inv_pow, ← h2]
          field_simp
  have hPBlt : P B < ENNReal.ofReal (c * t) := by
    refine lt_of_le_of_lt hPB ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hcpos ht0)).2 ?_)
    exact mul_lt_mul_of_pos_right hsmall ht0
  -- the two inequalities of the core lemma
  have hH1 : P {ω | H ω ≤ -t} = gaussianReal 0 v (Iic (-t)) := hlaw (Iic (-t)) measurableSet_Iic
  have hH2 : P {ω | H ω < t} = gaussianReal 0 v (Iio t) := hlaw (Iio t) measurableSet_Iio
  have h1 : P {ω | H ω ≤ -t} + P B < 2⁻¹ := by
    rw [hH1]
    calc gaussianReal 0 v (Iic (-t)) + P B < gaussianReal 0 v (Iic (-t)) + ENNReal.ofReal (c * t) :=
          ENNReal.add_lt_add_left (measure_ne_top _ _) hPBlt
      _ ≤ 2⁻¹ := hc1
  have h2 : 2⁻¹ + P B < P {ω | H ω < t} := by
    rw [hH2]
    calc 2⁻¹ + P B < 2⁻¹ + ENNReal.ofReal (c * t) :=
          ENNReal.add_lt_add_left (by simp) hPBlt
      _ ≤ gaussianReal 0 v (Iio t) := hc2
  have hmed := abs_lowerMedian_le_of_split P (Z i ξ) H h1 h2
  -- `2 ξ^s ≤ ξ^r`
  have hsr : ξ ^ s = ξ ^ (s - r) * ξ ^ r := by
    rw [← Real.rpow_add hξ0]; congr 1; ring
  have hξr : 0 ≤ ξ ^ r := Real.rpow_nonneg hξ0.le r
  calc |LQGMetric.lowerMedian P (Z i ξ)| ≤ 2 * t := hmed
    _ = 2 * ξ ^ (s - r) * ξ ^ r := by rw [ht, hsr]; ring
    _ ≤ 2 * 2⁻¹ * ξ ^ r := by gcongr
    _ = 1 * ξ ^ r := by norm_num

/-- **F Lemma 8.1 (stability of the median)** (F p. 19), in the exact form assigned by `planning/PLAN-F.md` (packet
PF-L81). Let `H` be a centered nondegenerate Gaussian (`P.map H = N(0, v)`, `v ≠ 0`) and `Z_ξ` random variables with
`R_ξ = Z_ξ − H`. Suppose that for every real `q ≥ 1` there are `ξ₃ > 0`, `C` with `‖R_ξ‖_{L^q} ≤ C ξ^ν` for
`0 < ξ ≤ ξ₃`. Then for every `0 < r < ν` there are `ξ₄ > 0`, `C'` with `|med Z_ξ| ≤ C' ξ^r` for `0 < ξ ≤ ξ₄`, where
`med` is the lower median `LQGMetric.lowerMedian` (F (1.7)). (The hypotheses `hHm` and `hν` are implied by the others
and are not used; the proof gives `C' = 1`.) -/
theorem median_stability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → ℝ} (hHm : AEMeasurable H P) {v : ℝ≥0} (hv : v ≠ 0) (hH : P.map H = ProbabilityTheory.gaussianReal 0 v)
    {ν : ℝ} (hν : 0 < ν) {Z : ℝ → Ω → ℝ} (hZ : ∀ ξ, AEMeasurable (Z ξ) P)
    (hR : ∀ q : ℝ, 1 ≤ q → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      eLpNorm (fun ω => Z ξ ω - H ω) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (C * ξ ^ ν)) :
    ∀ r : ℝ, 0 < r → r < ν → ∃ ξ₄ C' : ℝ, 0 < ξ₄ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₄, |LQGMetric.lowerMedian P (Z ξ)| ≤ C' * ξ ^ r := by
  have _ : AEMeasurable H P ∧ 0 < ν := ⟨hHm, hν⟩
  intro r hr hrν
  obtain ⟨ξ₄, C', hξ₄, h⟩ := median_stability_uniform P hv hH (fun _ (_ : Unit) => True) (fun _ => Z)
    (fun ξ _ _ _ => hZ ξ)
    (fun q hq => by
      obtain ⟨ξ₃, C, h3, h⟩ := hR q hq
      exact ⟨ξ₃, C, h3, fun ξ hξ _ _ => h ξ hξ⟩) r hr hrν
  exact ⟨ξ₄, C', hξ₄, fun ξ hξ => h ξ hξ () trivial⟩

end SmallParameterAllDim.F
