import LBMHigherDim.Sphere.Markov
import Mathlib

/-!
# Uniqueness of the stationary solution among tight solutions (blueprint L4, Lemma 3.12(d), Theorem A (A5))

* `isBMPath_of_map_eq`: a measurable process with the two-sided Wiener law is a two-sided Brownian motion;
* `norm_exp_smul_matA_mulVec_le`: `‖e^{rA} y‖ ≤ K e^{−2r} ‖y‖` for `r ≥ 0`;
* **`langevin_tight_unique`**: a continuous solution `Y` of (2.3) driven by a two-sided Brownian motion `W′`, whose laws at
  times `s ≤ 0` are tight, is a.s. `Ξ♭(W′)` (no adaptedness assumed): `Y_t − Ξ♭_t = e^{(t−s)A}(Y_s − Ξ♭_s)` and the right side
  tends to `0` in probability as `s → −∞` (tightness of `Y_s`, Chebyshev for `Ξ♭_s`, whose variance is `Σ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Real Set Matrix
open scoped ENNReal

namespace LBMHigherDim

variable {d : ℕ}

/-- A measurable process with the two-sided Wiener law is a two-sided Brownian motion. -/
theorem isBMPath_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → C(ℝ, ℝ)} (hWm : Measurable W)
    (hlaw : P.map W = GMCTilings.twoSidedWienerLaw) : GMCTilings.IsBMPath W P := by
  have hB := GMCTilings.isBMPath_id
  have hev : ∀ t : ℝ, Measurable fun f : C(ℝ, ℝ) => f t := fun t => (continuous_eval_const t).measurable
  refine ⟨hWm, ⟨fun I => ⟨?_, ?_⟩⟩, fun t => ?_, ?_, fun s t => ?_⟩
  · exact (measurable_pi_iff.2 fun (i : I) => (hev i.1).comp hWm).aemeasurable
  · have hm : Measurable fun f : C(ℝ, ℝ) => I.restrict (fun t => f t) := measurable_pi_iff.2 fun i => hev i.1
    have := (hB.gaussian.hasGaussianLaw I).isGaussian_map
    have e : P.map (fun ω => I.restrict fun t => W ω t) = (P.map W).map (fun f : C(ℝ, ℝ) => I.restrict fun t => f t) :=
      (Measure.map_map hm hWm).symm
    rw [e, hlaw]
    exact this
  · rw [show (∫ ω, W ω t ∂P) = ∫ f : C(ℝ, ℝ), f t ∂(P.map W) from
      (integral_map hWm.aemeasurable (hev t).aestronglyMeasurable).symm, hlaw]
    exact hB.centered t
  · have := hB.zero
    simp only [id] at this
    rw [← hlaw, ae_map_iff hWm.aemeasurable (measurableSet_eq_fun (hev 0) measurable_const)] at this
    exact this
  · have := hB.covariance_eq s t
    simp only [id] at this
    rw [← hlaw, covariance_map (hev s).aestronglyMeasurable (hev t).aestronglyMeasurable hWm.aemeasurable] at this
    exact this

/-- `‖e^{rA} y‖ ≤ K e^{−2r} ‖y‖` for `r ≥ 0` (Lemma L4.9(b)). -/
theorem norm_exp_smul_matA_mulVec_le (hd : Even d) (hd4 : 4 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : Fin (cD d) → ℝ) (r : ℝ), 0 ≤ r →
      ‖NormedSpace.exp (r • matA d) *ᵥ y‖ ≤ K * Real.exp (-2 * r) * ‖y‖ := by
  set K : ℝ := ∑ j : Fin (cD d), ∑ i : Fin (cD d), (∑ k, |(vanD d)⁻¹ i k|) * lamD i ^ (j : ℕ)
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _) (pow_nonneg (lamD_pos i).le _)
  refine ⟨K, hK, fun y r hr => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  refine (abs_exp_smul_matA_mulVec_le hd hd4 y j hr).trans ?_
  have hVi : ∀ i, |((vanD d)⁻¹ *ᵥ y) i| ≤ (∑ k, |(vanD d)⁻¹ i k|) * ‖y‖ := fun i => by
    simp only [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm y k) (abs_nonneg _)
  have h1 : ∑ i, |((vanD d)⁻¹ *ᵥ y) i| * lamD i ^ (j : ℕ) ≤
      (∑ i, (∑ k, |(vanD d)⁻¹ i k|) * lamD i ^ (j : ℕ)) * ‖y‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc |((vanD d)⁻¹ *ᵥ y) i| * lamD i ^ (j : ℕ) ≤ (∑ k, |(vanD d)⁻¹ i k|) * ‖y‖ * lamD i ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_right (hVi i) (pow_nonneg (lamD_pos i).le _)
      _ = _ := by ring
  have h2 : (∑ i, (∑ k, |(vanD d)⁻¹ i k|) * lamD i ^ (j : ℕ)) ≤ K :=
    Finset.single_le_sum (f := fun j : Fin (cD d) => ∑ i : Fin (cD d), (∑ k, |(vanD d)⁻¹ i k|) * lamD i ^ (j : ℕ))
      (fun j _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _) (pow_nonneg (lamD_pos i).le _)) (Finset.mem_univ j)
  calc (∑ i, |((vanD d)⁻¹ *ᵥ y) i| * lamD i ^ (j : ℕ)) * Real.exp (-2 * r)
      ≤ ((∑ i, (∑ k, |(vanD d)⁻¹ i k|) * lamD i ^ (j : ℕ)) * ‖y‖) * Real.exp (-2 * r) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ (K * ‖y‖) * Real.exp (-2 * r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (Real.exp_pos _).le
    _ = _ := by ring

/-- Chebyshev for `Ξ♭(W)_s`, uniformly in `s` (its covariance is `Σ` for every `s`). -/
theorem measure_lt_norm_xiFlat_le (hd : Even d) (hd4 : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → C(ℝ, ℝ)} (hW : GMCTilings.IsBMPath W P) (s : ℝ) {b : ℝ} (hb : 0 < b) :
    P {ω | b < ‖xiFlat d (W ω) s‖} ≤ ENNReal.ofReal ((∑ j, sigmaInf d j j) / b ^ 2) := by
  have := hW.isProbabilityMeasure
  have hsub : {ω | b < ‖xiFlat d (W ω) s‖} ⊆
      ⋃ j, {ω | b ≤ |xiFlat d (W ω) s j - ∫ ω', xiFlat d (W ω') s j ∂P|} := by
    intro ω hω
    simp only [mem_setOf_eq] at hω
    by_contra hne
    simp only [mem_iUnion, mem_setOf_eq, not_exists, not_le, integral_xiFlat hd hd4 hW, sub_zero] at hne
    have : ‖xiFlat d (W ω) s‖ ≤ b :=
      (pi_norm_le_iff_of_nonneg hb.le).2 fun j => by rw [Real.norm_eq_abs]; exact (hne j).le
    linarith
  have hvar : ∀ j, Var[fun ω => xiFlat d (W ω) s j; P] = sigmaInf d j j := fun j => by
    rw [← covariance_self (memLp_xiFlat hd hd4 hW s j).aemeasurable, covariance_xiFlat_same hd hd4 hW]
  have hnn : ∀ j, 0 ≤ sigmaInf d j j / b ^ 2 := fun j => by
    rw [← hvar j]; exact div_nonneg (variance_nonneg _ _) (by positivity)
  calc P {ω | b < ‖xiFlat d (W ω) s‖}
      ≤ P (⋃ j, {ω | b ≤ |xiFlat d (W ω) s j - ∫ ω', xiFlat d (W ω') s j ∂P|}) := measure_mono hsub
    _ ≤ ∑ j, P {ω | b ≤ |xiFlat d (W ω) s j - ∫ ω', xiFlat d (W ω') s j ∂P|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ j, ENNReal.ofReal (sigmaInf d j j / b ^ 2) := Finset.sum_le_sum fun j _ => by
        rw [← hvar j]; exact meas_ge_le_variance_div_sq (memLp_xiFlat hd hd4 hW s j) hb
    _ = ENNReal.ofReal ((∑ j, sigmaInf d j j) / b ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hnn j, Finset.sum_div]

/-- **Lemma 3.12(d) / Theorem A (A5)**: a continuous solution of (2.3) driven by a two-sided Brownian motion, whose laws at
times `s ≤ 0` are tight, is almost surely the stationary solution `Ξ♭(W′)`. No adaptedness is assumed. -/
theorem langevin_tight_unique (hd : Even d) (hd4 : 4 ≤ d) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W' : Ω' → C(ℝ, ℝ)} {Y : Ω' → C(ℝ, Fin (cD d) → ℝ)} (hW : GMCTilings.IsBMPath W' P')
    (hY : Measurable Y) (hL : ∀ᵐ ω ∂P', SolvesLangevin d (Y ω) (W' ω))
    (htight : IsTightMeasureSet {μ | ∃ s ≤ (0 : ℝ), μ = P'.map fun ω => Y ω s}) :
    ∀ᵐ ω ∂P', ∀ t, Y ω t = xiFlat d (W' ω) t := by
  obtain ⟨K, hK0, hK⟩ := norm_exp_smul_matA_mulVec_le hd hd4
  have hYm : ∀ s, Measurable fun ω => Y ω s := fun s => (continuous_eval_const s).measurable.comp hY
  have hG : ∀ᵐ ω ∂P', GMCTilings.PolyGrowth (W' ω) ∧ SolvesLangevin d (Y ω) (W' ω) := hW.ae_polyGrowth.and hL
  have hGc : P' {ω | ¬ (GMCTilings.PolyGrowth (W' ω) ∧ SolvesLangevin d (Y ω) (W' ω))} = 0 := ae_iff.1 hG
  set C : ℝ := ∑ j, sigmaInf d j j
  have hpt : ∀ t, ∀ᵐ ω ∂P', Y ω t = xiFlat d (W' ω) t := by
    intro t
    have hε : ∀ ε : ℝ, 0 < ε → P' {ω | ε < ‖Y ω t - xiFlat d (W' ω) t‖} = 0 := by
      intro ε hε
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) (zero_le)
      rw [zero_add]
      have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 := by simp [hη.ne']
      obtain ⟨Kc, hKc, hKcη⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight _ hη2
      obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
      set b : ℝ := |R| + 1 + Real.sqrt (2 * |C| / η)
      have hb0 : 0 < b := by positivity
      have hbC : C / b ^ 2 ≤ (η : ℝ) / 2 := by
        have hηr : (0 : ℝ) < η := hη
        have h1 : Real.sqrt (2 * |C| / η) ≤ b := by simp only [b]; linarith [abs_nonneg R]
        have h2 : 2 * |C| / η ≤ b ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rwa [Real.sq_sqrt (by positivity)] at this
        rw [div_le_iff₀ (by positivity)]
        have h3 : 2 * |C| ≤ η * b ^ 2 := by rw [div_le_iff₀ hηr] at h2; linarith
        nlinarith [le_abs_self C]
      have hlim : Tendsto (fun s : ℝ => K * Real.exp (-2 * (t - s)) * (|R| + b)) atBot (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => -2 * (t - s)) atBot atBot := by
          have := tendsto_id.const_mul_atBot (two_pos : (0 : ℝ) < 2)
          refine (tendsto_atBot_add_const_right _ (-2 * t) this).congr fun s => ?_
          simp only [id]; ring
        have := (Real.tendsto_exp_atBot.comp h1).const_mul K |>.mul_const (|R| + b)
        simpa using this
      obtain ⟨s, hs1, hs2⟩ := ((hlim.eventually (ge_mem_nhds hε)).and (eventually_le_atBot (min t 0))).exists
      have hst : s ≤ t := hs2.trans (min_le_left _ _)
      have hs0 : s ≤ 0 := hs2.trans (min_le_right _ _)
      have hsub : {ω | ε < ‖Y ω t - xiFlat d (W' ω) t‖} ⊆
          ({ω | ¬ (GMCTilings.PolyGrowth (W' ω) ∧ SolvesLangevin d (Y ω) (W' ω))} ∪ (fun ω => Y ω s) ⁻¹' Kcᶜ) ∪
            {ω | b < ‖xiFlat d (W' ω) s‖} := by
        intro ω hω
        simp only [mem_setOf_eq] at hω
        by_contra hne
        simp only [mem_union, mem_setOf_eq, mem_preimage, mem_compl_iff, not_or, not_not, not_lt] at hne
        obtain ⟨⟨⟨hpg, hsl⟩, hYK⟩, hXb⟩ := hne
        have hY' : ‖Y ω s‖ ≤ |R| := by
          have := hR hYK
          rw [Metric.mem_closedBall, dist_zero_right] at this
          exact this.trans (le_abs_self R)
        have hU := langevin_unique hd hd4 hpg (Y ω).continuous hsl hst
        have h1 : ‖Y ω t - xiFlat d (W' ω) t‖ ≤ K * Real.exp (-2 * (t - s)) * (|R| + b) := by
          rw [hU]
          refine (hK _ _ (by linarith)).trans ?_
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by positivity)
        linarith
      have hYs : P' ((fun ω => Y ω s) ⁻¹' Kcᶜ) ≤ (η : ℝ≥0∞) / 2 := by
        rw [← Measure.map_apply (hYm s) hKc.isClosed.measurableSet.compl]
        exact hKcη _ ⟨s, hs0, rfl⟩
      have hXs : P' {ω | b < ‖xiFlat d (W' ω) s‖} ≤ (η : ℝ≥0∞) / 2 := by
        refine (measure_lt_norm_xiFlat_le hd hd4 hW s hb0).trans ?_
        rw [show ((η : ℝ≥0∞) / 2) = ENNReal.ofReal ((η : ℝ) / 2) by
          rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
        exact ENNReal.ofReal_le_ofReal hbC
      calc P' {ω | ε < ‖Y ω t - xiFlat d (W' ω) t‖}
          ≤ P' (({ω | ¬ (GMCTilings.PolyGrowth (W' ω) ∧ SolvesLangevin d (Y ω) (W' ω))} ∪
              (fun ω => Y ω s) ⁻¹' Kcᶜ) ∪ {ω | b < ‖xiFlat d (W' ω) s‖}) := measure_mono hsub
        _ ≤ P' {ω | ¬ (GMCTilings.PolyGrowth (W' ω) ∧ SolvesLangevin d (Y ω) (W' ω))} +
              P' ((fun ω => Y ω s) ⁻¹' Kcᶜ) + P' {ω | b < ‖xiFlat d (W' ω) s‖} :=
            (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
        _ ≤ 0 + (η : ℝ≥0∞) / 2 + (η : ℝ≥0∞) / 2 := by rw [hGc]; gcongr
        _ = η := by rw [zero_add, ENNReal.add_halves]
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null fun n : ℕ => hε (1 / ((n : ℝ) + 1)) (by positivity))
    simp only [mem_setOf_eq] at hω
    have hpos : 0 < ‖Y ω t - xiFlat d (W' ω) t‖ := norm_pos_iff.2 (sub_ne_zero.2 hω)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact mem_iUnion.2 ⟨n, hn⟩
  have hall : ∀ᵐ ω ∂P', ∀ q : ℚ, Y ω q = xiFlat d (W' ω) q := ae_all_iff.2 fun q => hpt q
  filter_upwards [hall, hW.ae_polyGrowth] with ω hω hpg
  have := Continuous.ext_on Rat.denseRange_cast (Y ω).continuous (continuous_xiFlat hd hd4 hpg)
    (fun x ⟨q, hq⟩ => by rw [← hq]; exact hω q)
  exact fun t => congrFun this t

end LBMHigherDim
