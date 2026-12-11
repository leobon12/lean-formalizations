import ParameterizedWalk.Walk.KilledGreen
import ReflectedWalk.RateFunction
import ReflectedWalk.PathProperties

/-!
# Summability of the holding times for a rate with `∑ π/m < ∞` (blueprint Proposition 2.17(2))

For a rate function `w > 0` on a connected conductance graph with `∑_x π(x)/w(x) < ∞`, the conclusion (3.16) of
[GS25, Lemma 3.5] holds almost surely (`IndexSet.HoldingTimesSummable`): this replaces the hypothesis `w ≥ w*` of
Gwynne–Sung, and is exactly the hypothesis `hsum` of `Existence.isReflectedWalk`.

The first clause of (3.16) holds for every `w` (`Exhaustion.jointLaw_ae_tsum_holding_addr_zero_eq_top`). For the
second, `IndexSet.holdingTimesSummable_of` reduces to `∑_n layerTime (n+1) [(0,K)] < ∞`. Given the paths, the
expected time spent in layer `n+1` before `[(0,K)]` is `∑_{j < J^{0,n+1}_K} 1_{layer}(Y_j)/w(Y_j)`. Before
`J^{0,n+1}_K` the level-`(n+1)` chain visits `G_{n₀}` at most `K` times, so this is at most `2^K` times the killed
sum of `KilledGreen.lean`, whose expectation is at most `2^K π(z)⁻¹ ∑_{x ∈ layer} π(x)/w(x)` for every `n`. Summing
over the disjoint layers gives the finite bound `2^K π(z)⁻¹ ∑_x π(x)/w(x)`. The route differs from the blueprint's
proof (trace-chain Green functions plus the excursion decomposition of [GS25, Lemma 3.5, Step 1]): no excursion
decomposition or strong Markov property is needed.
-/

universe u

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

/-! ### The mean of the unit exponential -/

/-- `Exponential(1)` has mean `1`. -/
lemma lintegral_ofReal_expMeasure_one : ∫⁻ x, ENNReal.ofReal x ∂expMeasure 1 = 1 := by
  have hpdf : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [show expMeasure 1 = volume.withDensity (gammaPDF 1 1) from rfl,
    lintegral_withDensity_eq_lintegral_mul _ hpdf ENNReal.measurable_ofReal,
    ← lintegral_gammaPDF_eq_one (a := 2) (r := 1) two_pos one_pos]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 ≤ x
  · simp only [Pi.mul_apply]
    rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx, mul_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2 : Real.Gamma 2 = 1 := by
      have h := Real.Gamma_add_one (s := 1) one_ne_zero
      rw [Real.Gamma_one, mul_one] at h
      rwa [show (2 : ℝ) = 1 + 1 by norm_num]
    norm_num [h2, Real.Gamma_one]
  · have hx' : x < 0 := not_le.mp hx
    simp only [Pi.mul_apply]
    rw [gammaPDF_of_neg hx', gammaPDF_of_neg hx', zero_mul]

/-- `E[E_a / c] = 1/c` for a unit holding time `E_a`. -/
lemma lintegral_expFamily_ofReal_div (a : ℕ →₀ ℕ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ e, ENNReal.ofReal (e a / c) ∂expFamily = ENNReal.ofReal c⁻¹ := by
  have hm : expFamily.map (fun e : (ℕ →₀ ℕ) → ℝ => e a) = expMeasure 1 := by
    rw [expFamily, Measure.infinitePi_map_eval]
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (x / c) :=
    ENNReal.measurable_ofReal.comp (measurable_id.div_const c)
  calc ∫⁻ e, ENNReal.ofReal (e a / c) ∂expFamily
      = ∫⁻ x, ENNReal.ofReal (x / c) ∂expMeasure 1 := by
        rw [← hm, lintegral_map hg (measurable_pi_apply a)]
    _ = ∫⁻ x, ENNReal.ofReal x * ENNReal.ofReal c⁻¹ ∂expMeasure 1 := by
        refine lintegral_congr fun x => ?_
        rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr hc.le)]
    _ = ENNReal.ofReal c⁻¹ := by
        rw [lintegral_mul_const _ ENNReal.measurable_ofReal, lintegral_ofReal_expMeasure_one,
          one_mul]

/-! ### Deterministic estimates for one sample -/

section Deterministic

variable {V : Type*} (Gs : ℕ → Set V) (Y : ℕ → ℕ → V) (w : V → ℝ) (E : (ℕ →₀ ℕ) → ℝ)

open Classical in
/-- Before the level-`0` time `K`, the level-`(n+1)` chain has visited `G_0` at most `K` times. -/
lemma card_filter_mem_le (h : Consistent Gs Y) (hG : Monotone Gs) {n K j : ℕ}
    (hj : j < J Gs Y 0 (n + 1) K) :
    ((Finset.range (j + 1)).filter fun i => Y (n + 1) i ∈ Gs 0).card ≤ K := by
  have hsub : ((Finset.range (j + 1)).filter fun i => Y (n + 1) i ∈ Gs 0) ⊆
      (Finset.range K).image (J Gs Y 0 (n + 1)) := by
    intro i hi
    obtain ⟨hij, hmem⟩ := Finset.mem_filter.mp hi
    have hmem' : Yxi Gs Y (addr Gs Y (n + 1) i) ∈ Gs 0 := by
      rwa [h.Yxi_addr]
    obtain ⟨k, hk⟩ := h.exists_addr_eq_of_mem Gs Y hG (realized_addr Gs Y (n + 1) i) hmem'
    have e := addr_J Gs Y 0 (n + 1) k
    rw [Nat.zero_add] at e
    have hJk : J Gs Y 0 (n + 1) k = i := addr_injective Gs Y (n + 1) (e.trans hk)
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, hJk⟩
    have hlt : J Gs Y 0 (n + 1) k < J Gs Y 0 (n + 1) K := by
      rw [hJk]
      exact lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hij)) hj
    exact (J_strictMono Gs Y 0 (n + 1)).lt_iff_lt.mp hlt
  calc _ ≤ ((Finset.range K).image (J Gs Y 0 (n + 1))).card := Finset.card_le_card hsub
    _ ≤ (Finset.range K).card := Finset.card_image_le
    _ = K := Finset.card_range K

/-- Before the level-`0` time `K` the survival weight is at least `2^{-K}`. -/
lemma one_le_two_pow_mul_killedProduct (h : Consistent Gs Y) (hG : Monotone Gs) {n K j : ℕ}
    (hj : j < J Gs Y 0 (n + 1) K) :
    1 ≤ (2 : ℝ≥0∞) ^ K * killedProduct (killWeight (Gs 0)) (Y (n + 1)) j := by
  classical
  have hprod : killedProduct (killWeight (Gs 0)) (Y (n + 1)) j =
      (2⁻¹ : ℝ≥0∞) ^ ((Finset.range (j + 1)).filter fun i => Y (n + 1) i ∈ Gs 0).card := by
    simp only [killedProduct, killWeight]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard := card_filter_mem_le Gs Y h hG hj
  have hle : (2⁻¹ : ℝ≥0∞) ^ K ≤ killedProduct (killWeight (Gs 0)) (Y (n + 1)) j := by
    rw [hprod]
    exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.mpr one_le_two) hcard
  calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ K * (2⁻¹ : ℝ≥0∞) ^ K := by
        rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    _ ≤ _ := by gcongr

/-- The sum over `j < J^{0,n+1}_K` is at most `2^K` times the killed sum. -/
lemma sum_range_J_le_killed (h : Consistent Gs Y) (hG : Monotone Gs) (n K : ℕ) (g : V → ℝ≥0∞) :
    ∑ j ∈ Finset.range (J Gs Y 0 (n + 1) K), g (Y (n + 1) j) ≤
      (2 : ℝ≥0∞) ^ K *
        ∑' j, g (Y (n + 1) j) * killedProduct (killWeight (Gs 0)) (Y (n + 1)) j := by
  calc ∑ j ∈ Finset.range (J Gs Y 0 (n + 1) K), g (Y (n + 1) j)
      ≤ ∑ j ∈ Finset.range (J Gs Y 0 (n + 1) K), (2 : ℝ≥0∞) ^ K *
          (g (Y (n + 1) j) * killedProduct (killWeight (Gs 0)) (Y (n + 1)) j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 := one_le_two_pow_mul_killedProduct Gs Y h hG (Finset.mem_range.mp hj)
        calc g (Y (n + 1) j) = g (Y (n + 1) j) * 1 := (mul_one _).symm
          _ ≤ g (Y (n + 1) j) *
              ((2 : ℝ≥0∞) ^ K * killedProduct (killWeight (Gs 0)) (Y (n + 1)) j) := by gcongr
          _ = _ := by ring
    _ = (2 : ℝ≥0∞) ^ K * ∑ j ∈ Finset.range (J Gs Y 0 (n + 1) K),
          g (Y (n + 1) j) * killedProduct (killWeight (Gs 0)) (Y (n + 1)) j := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact ENNReal.sum_le_tsum _

open Classical in
/-- The upper bound for the time spent in layer `n+1` before `[(0,K)]`, for fixed paths a finite sum of
holding times at fixed addresses. -/
noncomputable def layerUpper (n K : ℕ) (E : (ℕ →₀ ℕ) → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (J Gs Y 0 (n + 1) K),
    if Y (n + 1) j ∈ layer Gs (n + 1) then
      ENNReal.ofReal (E (addr Gs Y (n + 1) j) / w (Y (n + 1) j)) else 0

lemma layerTime_le_layerUpper (h : Consistent Gs Y) (hG : Monotone Gs) (n K : ℕ) :
    layerTime Gs Y w E (n + 1) (addr Gs Y 0 K) ≤ layerUpper Gs Y w n K E := by
  classical
  rw [layerTime_succ_addr_zero_eq Gs Y w E h hG n K, layerUpper,
    Finset.sum_image (addr_injective Gs Y (n + 1)).injOn]
  refine Finset.sum_le_sum fun j _ => ?_
  refine Set.indicator_apply_le' (fun hmem => ?_) (fun _ => zero_le)
  have hl : Y (n + 1) j ∈ layer Gs (n + 1) := by
    have := hmem.2
    rwa [Set.mem_ofPred_eq, h.Yxi_addr] at this
  rw [ite_eq_left hl, holding, h.Yxi_addr]

lemma measurable_layerUpper (n K : ℕ) :
    Measurable (layerUpper Gs Y w n K) := by
  classical
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases hl : Y (n + 1) j ∈ layer Gs (n + 1)
  · simp only [ite_eq_left hl]
    exact ENNReal.measurable_ofReal.comp ((measurable_pi_apply _).div_const _)
  · simp only [ite_eq_right hl]
    exact measurable_const

/-- The rate weight on layer `n+1`: `1/w` there, `0` elsewhere. -/
noncomputable def layerWeight (n : ℕ) : V → ℝ≥0∞ :=
  (layer Gs (n + 1)).indicator fun x => ENNReal.ofReal (w x)⁻¹

lemma lintegral_layerUpper (hw : ∀ x, 0 < w x) (n K : ℕ) :
    ∫⁻ e, layerUpper Gs Y w n K e ∂expFamily =
      ∑ j ∈ Finset.range (J Gs Y 0 (n + 1) K), layerWeight Gs w n (Y (n + 1) j) := by
  classical
  unfold layerUpper
  rw [lintegral_finsetSum']
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hl : Y (n + 1) j ∈ layer Gs (n + 1)
    · simp only [ite_eq_left hl, layerWeight, Set.indicator_of_mem hl]
      exact lintegral_expFamily_ofReal_div _ (hw _)
    · simp [hl, layerWeight]
  · intro j _
    by_cases hl : Y (n + 1) j ∈ layer Gs (n + 1)
    · simp only [ite_eq_left hl]
      exact (ENNReal.measurable_ofReal.comp ((measurable_pi_apply _).div_const _)).aemeasurable
    · simp only [ite_eq_right hl]
      exact aemeasurable_const

/-- The expected time spent in layer `n+1` before `[(0,K)]`, given the paths, is at most `2^K` times the
killed sum. -/
lemma lintegral_layerUpper_le (h : Consistent Gs Y) (hG : Monotone Gs) (hw : ∀ x, 0 < w x)
    (n K : ℕ) :
    ∫⁻ e, layerUpper Gs Y w n K e ∂expFamily ≤
      (2 : ℝ≥0∞) ^ K * ∑' j, layerWeight Gs w n (Y (n + 1) j) *
        killedProduct (killWeight (Gs 0)) (Y (n + 1)) j := by
  rw [lintegral_layerUpper Gs Y w hw]
  exact sum_range_J_le_killed Gs Y h hG n K _

end Deterministic

/-! ### The expectation under the coupling -/

section Probabilistic

variable {V : Type u} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected) (E : G.Exhaustion) (w : V → ℝ)

/-- The killed sum of the layer weight, as a function of the level-`(n+1)` path. -/
noncomputable def layerKilledSum (Gs : ℕ → Set V) (w : V → ℝ) (n : ℕ) (p : ℕ → V) : ℝ≥0∞ :=
  ∑' j, layerWeight Gs w n (p j) * killedProduct (killWeight (Gs 0)) p j

omit [Nontrivial V] in
lemma measurable_layerKilledSum (Gs : ℕ → Set V) (w : V → ℝ) (n : ℕ) :
    Measurable (layerKilledSum Gs w n) :=
  Measurable.tsum fun j =>
    ((measurable_of_countable _).comp (measurable_pi_apply j)).mul (measurable_killedProduct _ j)

/-- The bound at one layer, from `chainLaw_killed_le`. -/
lemma ofReal_pi_mul_lintegral_layerKilledSum_le (n₀ n : ℕ) {z : V}
    (hz : z ∈ E.Gsub n₀) :
    ENNReal.ofReal (G.pi z) *
        ∫⁻ ω, layerKilledSum (E.levelSets n₀) w n (ω (n + 1)) ∂E.coupling hG n₀ z ≤
      ∑' x, (layer (E.levelSets n₀) (n + 1)).indicator
        (fun x => ENNReal.ofReal (G.pi x / w x)) x := by
  classical
  have hmap := E.coupling_map_apply hG n₀ z (n + 1)
  have hint : ∫⁻ ω, layerKilledSum (E.levelSets n₀) w n (ω (n + 1)) ∂E.coupling hG n₀ z =
      ∫⁻ p, layerKilledSum (E.levelSets n₀) w n p ∂E.chainLaw hG (n₀ + (n + 1)) z := by
    rw [← hmap, lintegral_map (measurable_layerKilledSum _ w n) (measurable_pi_apply (n + 1))]
  set S := E.Gsub (n₀ + (n + 1)) with hS
  have hAS : E.levelSets n₀ 0 ⊆ (↑S : Set V) := by
    intro x hx
    exact E.levelSets_mono n₀ (Nat.zero_le (n + 1)) hx
  have hzS : z ∈ S := hAS hz
  have hf0 : ∀ y, y ∉ S → layerWeight (E.levelSets n₀) w n y = 0 := by
    intro y hy
    refine Set.indicator_of_notMem (fun hl => hy ?_) _
    exact layer_subset (E.levelSets n₀) (n + 1) hl
  have hf : ∀ y ∈ S, layerWeight (E.levelSets n₀) w n y ≠ ⊤ := by
    intro y _
    unfold layerWeight
    by_cases hl : y ∈ layer (E.levelSets n₀) (n + 1)
    · rw [Set.indicator_of_mem hl]
      exact ENNReal.ofReal_ne_top
    · rw [Set.indicator_of_notMem hl]
      exact ENNReal.zero_ne_top
  have hmain := chainLaw_killed_le G hG (E.nonempty (n₀ + (n + 1))) hAS hf0 hf hzS hz
  rw [hint]
  refine hmain.trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (ENNReal.sum_le_tsum S)
  unfold layerWeight
  by_cases hl : x ∈ layer (E.levelSets n₀) (n + 1)
  · rw [Set.indicator_of_mem hl, Set.indicator_of_mem hl, ← ENNReal.ofReal_mul (G.pi_nonneg x),
      div_eq_mul_inv]
  · rw [Set.indicator_of_notMem hl, Set.indicator_of_notMem hl, mul_zero]

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
/-- The layers are disjoint, so the double sum over layers and vertices is at most the sum over vertices. -/
lemma tsum_tsum_layer_indicator_le {Gs : ℕ → Set V} (hGs : Monotone Gs) (g : V → ℝ≥0∞) :
    ∑' n, ∑' x, (layer Gs (n + 1)).indicator g x ≤ ∑' x, g x := by
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : ∃ n, x ∈ layer Gs (n + 1)
  · obtain ⟨n, hn⟩ := hx
    rw [tsum_eq_single n fun m hm => Set.indicator_of_notMem (fun hmem => hm (by
      have := layer_eq_of_mem Gs hGs hmem hn
      omega)) _]
    exact Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le
  · have : ∀ n, (layer Gs (n + 1)).indicator g x = 0 := fun n =>
      Set.indicator_of_notMem (fun h => hx ⟨n, h⟩) _
    simp [this]

/-- Almost surely under the coupling, the series of killed sums over the layers converges. -/
lemma ae_tsum_layerKilledSum_lt_top
    (hsum : Summable fun x => G.pi x / w x) (n₀ : ℕ) {z : V} (hz : z ∈ E.Gsub n₀) :
    ∀ᵐ ω ∂E.coupling hG n₀ z, ∑' n, layerKilledSum (E.levelSets n₀) w n (ω (n + 1)) < ⊤ := by
  have hm : Measurable fun ω : ℕ → ℕ → V =>
      ∑' n, layerKilledSum (E.levelSets n₀) w n (ω (n + 1)) :=
    Measurable.tsum fun n =>
      (measurable_layerKilledSum _ w n).comp (measurable_pi_apply (n + 1))
  refine ae_lt_top hm ?_
  rw [lintegral_tsum (f := fun n (ω : ℕ → ℕ → V) => layerKilledSum (E.levelSets n₀) w n (ω (n + 1)))
    fun n => ((measurable_layerKilledSum _ w n).comp (measurable_pi_apply (n + 1))).aemeasurable]
  have hpi0 : ENNReal.ofReal (G.pi z) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (G.pi_pos_of_connected hG z)).ne'
  have hpitop : ENNReal.ofReal (G.pi z) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : ∀ n, ∫⁻ ω, layerKilledSum (E.levelSets n₀) w n (ω (n + 1)) ∂E.coupling hG n₀ z ≤
      (ENNReal.ofReal (G.pi z))⁻¹ * ∑' x, (layer (E.levelSets n₀) (n + 1)).indicator
        (fun x => ENNReal.ofReal (G.pi x / w x)) x := by
    intro n
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hpi0) (Or.inl hpitop), mul_comm]
    exact ofReal_pi_mul_lintegral_layerKilledSum_le hG E w n₀ n hz
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_)
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr
    (G.pi_pos_of_connected hG z))) ?_
  exact lt_of_le_of_lt (tsum_tsum_layer_indicator_le (E.levelSets_mono n₀) _)
    hsum.tsum_ofReal_lt_top

/-- **Blueprint Proposition 2.17(2), (3.16).** For a rate function `w > 0` with `∑_x π(x)/w(x) < ∞`, for every
base level `n₀` and starting point `z ∈ G_{n₀}`, (3.16) holds almost surely under the joint law of the coupled
chains and the holding times. -/
theorem ae_holdingTimesSummable_of_summable (hw : ∀ x, 0 < w x)
    (hsum : Summable fun x => G.pi x / w x) (n₀ : ℕ) {z : V} (hz : z ∈ E.Gsub n₀) :
    ∀ᵐ p ∂E.jointLaw hG n₀ z, HoldingTimesSummable (E.levelSets n₀) p.1 w p.2 := by
  have hmeas : MeasurableSet {p : (ℕ → ℕ → V) × ((ℕ →₀ ℕ) → ℝ) |
      HoldingTimesSummable (E.levelSets n₀) p.1 w p.2} :=
    PathProperties.measurableSet_holdingTimesSummable (E.levelSets n₀) w measurable_fst
      measurable_snd
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards [E.coupling_ae_consistent hG n₀ z,
    ae_tsum_layerKilledSum_lt_top hG E w hsum n₀ hz,
    Measure.ae_ae_of_ae_prod (E.jointLaw_ae_tsum_holding_addr_zero_eq_top hG n₀ hz w hw)]
    with ω hcons hfin h0
  have hG' := E.levelSets_mono n₀
  have hae : ∀ K, ∀ᵐ e ∂expFamily, ∑' n, layerUpper (E.levelSets n₀) ω w n K e < ⊤ := by
    intro K
    refine ae_lt_top (Measurable.tsum fun n =>
      measurable_layerUpper (E.levelSets n₀) ω w n K) ?_
    rw [lintegral_tsum fun n => (measurable_layerUpper (E.levelSets n₀) ω w n K).aemeasurable]
    have hle := ENNReal.tsum_le_tsum fun n =>
      lintegral_layerUpper_le (E.levelSets n₀) ω w hcons hG' hw n K
    refine ne_of_lt (lt_of_le_of_lt hle ?_)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) hfin
  filter_upwards [h0, ae_all_iff.mpr hae] with e h0' hfin'
  refine holdingTimesSummable_of (E.levelSets n₀) ω w e hcons hG' (E.exists_mem_levelSets n₀) h0'
    fun K => lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) (hfin' K)
  exact layerTime_le_layerUpper (E.levelSets n₀) ω w e hcons hG' n K

end Probabilistic

end ParameterizedWalk
