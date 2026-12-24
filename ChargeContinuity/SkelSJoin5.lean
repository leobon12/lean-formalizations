import ChargeContinuity.SkelSU

/-!
# Derivations between the steps of Section 9, part 1: `StU3` from `StU2` and `StU3a`

* `eventually_half`: if almost surely `ω ∈ B` implies `ω ∈ B_n` for all large `n`, and `P(B) > 1/2`, then `P(B_n) > 1/2` for all large `n`. No measurability.
* `stU3`: the median of `T(D_t)` is continuous on `[a,b]`. Both strict inequalities at the median come from `StU3a`: `P(T < m+ε) > 1/2 > P(T ≤ m-ε)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelS
open ChargeContinuity.Skel

theorem eventually_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Set Ω} {Bn : ℕ → Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ B → ∀ᶠ n in atTop, ω ∈ Bn n) {q : ℝ≥0∞} (hB : q < P B) : ∀ᶠ n in atTop, q < P (Bn n) := by
  set A : ℕ → Set Ω := fun n => {ω | ∀ k, n ≤ k → ω ∈ Bn k}
  have hA : Monotone A := fun m n hmn ω hω k hk => hω k (hmn.trans hk)
  have h1 : q < P (⋃ n, A n) := hB.trans_le (measure_mono_ae (h.mono fun ω hω hB => by
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hω hB)
    exact mem_iUnion.2 ⟨n, hn⟩))
  filter_upwards [(tendsto_measure_iUnion_atTop (μ := P) hA).eventually_const_lt h1] with n hn
  exact hn.trans_le (measure_mono fun ω hω => hω n le_rfl)

variable {d : ℕ} [NeZero d]

theorem stU3 (hd : 2 ≤ d) (h2 : StU2 d) (h3 : StU3a d) : StU3 d := by
  intro K χ D hD a b ha hab Dhat hDhat
  have hm : ∀ t : ℝ, ∃ m : ℝ, 0 < m ∧ (0 < t → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → lowerMedian P (fun ω => shellCrossing (D t (h ω))) = ENNReal.ofReal m) := fun t => by
    by_cases ht : 0 < t
    · obtain ⟨m, h1, h2⟩ := CanNo.median_assignment hd (hD t ht)
      exact ⟨m, h1, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h => absurd h ht⟩
  choose m hm0 hm using hm
  refine ⟨m, hm0, fun t ht => ?_, fun t ht => hm t ht⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  refine tendsto_of_seq_tendsto fun u hu => ?_
  obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hu2
  refine (tendsto_add_atTop_iff_nat (f := fun n => m (u n)) n₀).1 ?_
  set v : ℕ → ℝ := fun n => u (n + n₀) with hv
  have hvI : ∀ n, v n ∈ Icc a b := fun n => hn₀ _ (by omega)
  have hvt : Tendsto v atTop (𝓝 t) := hu1.comp (tendsto_add_atTop_nat n₀)
  obtain ⟨Ω, _, P, _, h, hh⟩ := ST.exists_isSpherePinnedField hd
  have hconv := h2 K χ D hD a b ha hab Dhat hDhat v t hvI ht hvt P h hh
  have hmeas : ∀ s : ℝ, 0 < s → Measurable fun ω => shellCrossing (D s (h ω)) := fun s hs => CanNo.measurable_crossing (hD s hs).measurable hh.field.measurable
  set Y : Ω → ℝ≥0∞ := fun ω => shellCrossing (D t (h ω)) with hY
  set Yn : ℕ → Ω → ℝ≥0∞ := fun n ω => shellCrossing (D (v n) (h ω)) with hYn
  have hYm : Measurable Y := hmeas t ht0
  have hYnm : ∀ n, Measurable (Yn n) := fun n => hmeas _ (ha.trans_le (hvI n).1)
  have hmed : lowerMedian P Y = ENNReal.ofReal (m t) := hm t ht0 P h hh
  have hmedn : ∀ n, lowerMedian P (Yn n) = ENNReal.ofReal (m (v n)) := fun n => hm _ (ha.trans_le (hvI n).1) P h hh
  -- both inequalities for one small `ε`
  have key : ∀ ε : ℝ, 0 < ε → ε < m t → ∀ᶠ n in atTop, |m (v n) - m t| ≤ ε := by
    intro ε hε hεm
    have a1 : 1 / 2 < P {ω | Y ω < ENNReal.ofReal (m t + ε)} := by
      have b1 := ST.lowerMedian_spec P hYm.aemeasurable
      have b2 := h3 K χ D hD t ht0 (m t) (m t + ε) (hm0 t).le (by linarith) P h hh
      rw [hmed] at b1
      have hdis : Disjoint {ω | Y ω ≤ ENNReal.ofReal (m t)} {ω | ENNReal.ofReal (m t) < Y ω ∧ Y ω < ENNReal.ofReal (m t + ε)} := Set.disjoint_left.2 fun ω h1 h2 => not_lt.2 h1 h2.1
      calc 1 / 2 < 1 / 2 + P {ω | ENNReal.ofReal (m t) < Y ω ∧ Y ω < ENNReal.ofReal (m t + ε)} := ENNReal.lt_add_right (by simp) b2.ne'
        _ ≤ P {ω | Y ω ≤ ENNReal.ofReal (m t)} + P {ω | ENNReal.ofReal (m t) < Y ω ∧ Y ω < ENNReal.ofReal (m t + ε)} := by gcongr
        _ = P ({ω | Y ω ≤ ENNReal.ofReal (m t)} ∪ {ω | ENNReal.ofReal (m t) < Y ω ∧ Y ω < ENNReal.ofReal (m t + ε)}) := (measure_union hdis ((measurableSet_lt measurable_const hYm).inter (measurableSet_lt hYm measurable_const))).symm
        _ ≤ _ := measure_mono fun ω hω => by
          rcases hω with h1 | h1
          · exact lt_of_le_of_lt h1 ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hm0 t])).2 (by linarith))
          · exact h1.2
    have a2 : 1 / 2 < P {ω | ENNReal.ofReal (m t - ε) < Y ω} := by
      have b1 := ST.lowerMedian_lt P Y
      have b2 := h3 K χ D hD t ht0 (m t - ε) (m t) (by linarith) (by linarith) P h hh
      rw [hmed] at b1
      have b3 : 1 / 2 ≤ P {ω | ENNReal.ofReal (m t) ≤ Y ω} := by
        have b4 : {ω | ENNReal.ofReal (m t) ≤ Y ω} = {ω | Y ω < ENNReal.ofReal (m t)}ᶜ := by ext ω; simp
        rw [b4, prob_compl_eq_one_sub (measurableSet_lt hYm measurable_const)]
        calc (1 : ℝ≥0∞) / 2 = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
          _ ≤ _ := tsub_le_tsub_left b1 _
      have hdis : Disjoint {ω | ENNReal.ofReal (m t) ≤ Y ω} {ω | ENNReal.ofReal (m t - ε) < Y ω ∧ Y ω < ENNReal.ofReal (m t)} := Set.disjoint_left.2 fun ω h1 h2 => not_lt.2 h1 h2.2
      calc 1 / 2 < 1 / 2 + P {ω | ENNReal.ofReal (m t - ε) < Y ω ∧ Y ω < ENNReal.ofReal (m t)} := ENNReal.lt_add_right (by simp) b2.ne'
        _ ≤ P {ω | ENNReal.ofReal (m t) ≤ Y ω} + P {ω | ENNReal.ofReal (m t - ε) < Y ω ∧ Y ω < ENNReal.ofReal (m t)} := by gcongr
        _ = P ({ω | ENNReal.ofReal (m t) ≤ Y ω} ∪ {ω | ENNReal.ofReal (m t - ε) < Y ω ∧ Y ω < ENNReal.ofReal (m t)}) := (measure_union hdis ((measurableSet_lt measurable_const hYm).inter (measurableSet_lt hYm measurable_const))).symm
        _ ≤ _ := measure_mono fun ω hω => by
          rcases hω with h1 | h1
          · exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hm0 t)).2 (by linarith)) h1
          · exact h1.1
    have c1 := eventually_half (P := P) (Bn := fun n => {ω | Yn n ω < ENNReal.ofReal (m t + ε)}) (hconv.mono fun ω hω (hB : Y ω < _) => hω.eventually_lt_const hB) a1
    have c2 := eventually_half (P := P) (Bn := fun n => {ω | ENNReal.ofReal (m t - ε) < Yn n ω}) (hconv.mono fun ω hω (hB : _ < Y ω) => hω.eventually_const_lt hB) a2
    filter_upwards [c1, c2] with n e1 e2
    rw [abs_le]
    constructor
    · by_contra hcon
      have f1 : m (v n) ≤ m t - ε := by linarith [not_le.1 hcon]
      have f2 := ST.lowerMedian_spec P (hYnm n).aemeasurable
      rw [hmedn] at f2
      have f3 : 1 / 2 ≤ P {ω | ENNReal.ofReal (m t - ε) < Yn n ω}ᶜ := f2.trans (measure_mono fun ω (hω : Yn n ω ≤ ENNReal.ofReal (m (v n))) =>
        not_lt.2 (hω.trans (ENNReal.ofReal_le_ofReal f1)))
      have f4 := measure_add_measure_compl (μ := P) (measurableSet_lt measurable_const (hYnm n) : MeasurableSet {ω | ENNReal.ofReal (m t - ε) < Yn n ω})
      rw [measure_univ] at f4
      have f5 : (1 : ℝ≥0∞) / 2 + 1 / 2 < 1 := (ENNReal.add_lt_add_of_lt_of_le (by simp) e2 f3).trans_eq f4
      rw [ENNReal.add_halves] at f5
      exact lt_irrefl _ f5
    · have f1 : lowerMedian P (Yn n) ≤ ENNReal.ofReal (m t + ε) := sInf_le (show 1 / 2 ≤ P {ω | Yn n ω ≤ ENNReal.ofReal (m t + ε)} from e1.le.trans (measure_mono fun ω (hω : Yn n ω < ENNReal.ofReal (m t + ε)) => (le_of_lt hω : Yn n ω ≤ _)))
      rw [hmedn, ENNReal.ofReal_le_ofReal_iff (by linarith [hm0 t])] at f1
      linarith
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (key (min (ε / 2) (m t / 2)) (lt_min (by linarith) (by linarith [hm0 t])) ((min_le_right _ _).trans_lt (by linarith [hm0 t])))
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact ((hN n hn).trans (min_le_left _ _)).trans_lt (by linarith)⟩

end ChargeContinuity.SkelS
