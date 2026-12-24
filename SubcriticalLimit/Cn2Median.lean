import NonposCharge.Defs.ABPath
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Lower medians of random variables with full support, and their convergence (Section 10)

`X` has full support in `(0,∞)`: `FullSupport P X`, every interval `(a,b)`, `0 < a < b`, has positive probability. Then the lower median is the only median (`FullSupport.median_unique`),
and medians of variables which converge to `X` in distribution (`lowerMed_tendsto_of_distribution`) or almost surely (`lowerMed_tendsto_of_ae`) converge to the median of `X`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open NonposCharge (lowerMed IsQuantileOf half_le_measure_le_lowerMed isQuantileOf_lowerMed)
open scoped ENNReal

namespace SubcriticalLimit.Cn2

/-- Every interval `(a,b)` with `0 < a < b ≤ ∞` has positive probability. -/
def FullSupport {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ≥0∞) : Prop := ∀ a b : ℝ≥0∞, 0 < a → a < b → 0 < P {ω | X ω ∈ Ioo a b}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞}

theorem FullSupport.pos (h : FullSupport P X) {a b : ℝ≥0∞} (hab : a < b) : 0 < P {ω | X ω ∈ Ioo a b} := by
  obtain ⟨c, h1, h2⟩ := exists_between hab
  exact (h c b (bot_le.trans_lt h1) h2).trans_le (measure_mono fun ω hω => ⟨h1.trans hω.1, hω.2⟩)

/-- `P[X < b] > 1/2` for `b` above the lower median. -/
theorem FullSupport.half_lt [IsProbabilityMeasure P] (h : FullSupport P X) (hX : Measurable X) {b : ℝ≥0∞} (hb : lowerMed P X < b) : 2⁻¹ < P {ω | X ω < b} := by
  have h1 : P {ω | X ω ≤ lowerMed P X} + P {ω | X ω ∈ Ioo (lowerMed P X) b} ≤ P {ω | X ω < b} := by
    have hm : MeasurableSet {ω | X ω ∈ Ioo (lowerMed P X) b} := hX measurableSet_Ioo
    have hdis : Disjoint {ω | X ω ≤ lowerMed P X} {ω | X ω ∈ Ioo (lowerMed P X) b} := Set.disjoint_left.2 fun ω (h1 : X ω ≤ _) h2 => not_lt.2 h1 h2.1
    rw [← measure_union hdis hm]
    exact measure_mono fun ω hω => hω.elim (fun h1 => lt_of_le_of_lt h1 hb) fun h1 => h1.2
  refine lt_of_lt_of_le ?_ ((add_le_add_left (half_le_measure_le_lowerMed (P := P) hX) _).trans h1)
  exact ENNReal.lt_add_right (by simp) (h.pos hb).ne'

/-- `P[X > a] > 1/2` for `a` below the lower median. -/
theorem half_lt_of_lt_lowerMed [IsProbabilityMeasure P] (hX : Measurable X) {a : ℝ≥0∞} (ha : a < lowerMed P X) : 2⁻¹ < P {ω | a < X ω} := by
  have h1 : P {ω | X ω ≤ a} < 2⁻¹ := not_le.1 fun h => absurd (sInf_le (show a ∈ {m | 2⁻¹ ≤ P {ω | X ω ≤ m}} from h)) (not_le.2 ha)
  have h2 : {ω | a < X ω} = {ω | X ω ≤ a}ᶜ := by ext ω; simp
  rw [h2, prob_compl_eq_one_sub (show MeasurableSet {ω | X ω ≤ a} from hX measurableSet_Iic)]
  refine lt_tsub_iff_left.2 ?_
  calc P {ω | X ω ≤ a} + 2⁻¹ < 2⁻¹ + 2⁻¹ := (ENNReal.add_lt_add_iff_right (by simp)).2 h1
    _ = 1 := ENNReal.inv_two_add_inv_two

/-- **The lower median is the unique median.** -/
theorem FullSupport.median_unique [IsProbabilityMeasure P] (h : FullSupport P X) (hX : Measurable X) {m : ℝ≥0∞} (hm : IsQuantileOf P X 2⁻¹ m) : m = lowerMed P X := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) (sInf_le hm.1)
  have h1 := h.half_lt hX hlt
  have h2 : 2⁻¹ ≤ P {ω | m ≤ X ω} := by simpa only [ENNReal.one_sub_inv_two] using hm.2
  have h3 : {ω | m ≤ X ω} = {ω | X ω < m}ᶜ := by ext ω; simp
  rw [h3, prob_compl_eq_one_sub (show MeasurableSet {ω | X ω < m} from hX measurableSet_Iio)] at h2
  have h4 : (1 : ℝ≥0∞) < 1 := by
    calc (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
      _ < P {ω | X ω < m} + 2⁻¹ := (ENNReal.add_lt_add_iff_right (by simp)).2 h1
      _ ≤ P {ω | X ω < m} + (1 - P {ω | X ω < m}) := add_le_add_right h2 _
      _ = 1 := add_tsub_cancel_of_le prob_le_one
  exact lt_irrefl _ h4

/-- Convergence of medians from lower bounds for the two tails. -/
theorem lowerMed_tendsto_of_tails {ι : Type*} {l : Filter ι} {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {μ : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Y : ∀ i, Ω' i → ℝ≥0∞} (hY : ∀ᶠ i in l, AEMeasurable (Y i) (μ i)) [IsProbabilityMeasure P] (hX : Measurable X) (h : FullSupport P X)
    (h1 : ∀ a t : ℝ≥0∞, t < P {ω | a < X ω} → ∀ᶠ i in l, t < μ i {ω | a < Y i ω}) (h2 : ∀ b t : ℝ≥0∞, t < P {ω | X ω < b} → ∀ᶠ i in l, t < μ i {ω | Y i ω < b}) :
    Tendsto (fun i => lowerMed (μ i) (Y i)) l (𝓝 (lowerMed P X)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', h3, h4⟩ := exists_between ha
    filter_upwards [h1 a' _ (half_lt_of_lt_lowerMed hX h4), hY] with i hi hm
    refine h3.trans_le (le_sInf fun m hm' => not_lt.1 fun hlt => ?_)
    have h5 : 2⁻¹ ≤ μ i {ω | Y i ω ≤ a'} := le_trans hm' (measure_mono fun ω (hω : Y i ω ≤ m) => hω.trans hlt.le)
    have h6 : {ω | a' < Y i ω} = {ω | Y i ω ≤ a'}ᶜ := by ext ω; simp
    rw [h6, prob_compl_eq_one_sub₀ (show NullMeasurableSet {ω | Y i ω ≤ a'} (μ i) from hm.nullMeasurable measurableSet_Iic)] at hi
    refine absurd hi (not_lt.2 ((tsub_le_tsub_left h5 1).trans ?_))
    rw [ENNReal.one_sub_inv_two]
  · obtain ⟨b', h3, h4⟩ := exists_between hb
    filter_upwards [h2 b' _ (h.half_lt hX h3)] with i hi
    exact lt_of_le_of_lt (sInf_le (show 2⁻¹ ≤ μ i {ω | Y i ω ≤ b'} from hi.le.trans (measure_mono fun ω (hω : Y i ω < b') => hω.le))) h4

/-- **Medians converge under convergence in distribution**, if the limit has full support. -/
theorem lowerMed_tendsto_of_distribution {ι : Type*} {l : Filter ι} {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {μ : ∀ i, Measure (Ω' i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Y : ∀ i, Ω' i → ℝ≥0∞} [IsProbabilityMeasure P] (hX : Measurable X) (h : FullSupport P X) (hd : TendstoInDistribution Y l X μ P) :
    Tendsto (fun i => lowerMed (μ i) (Y i)) l (𝓝 (lowerMed P X)) := by
  have key : ∀ G : Set ℝ≥0∞, IsOpen G → ∀ t : ℝ≥0∞, t < P (X ⁻¹' G) → ∀ᶠ i in l, t < μ i (Y i ⁻¹' G) := fun G hG t ht => by
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hd.tendsto hG
    simp only [ProbabilityMeasure.coe_mk] at h1
    rw [Measure.map_apply hX hG.measurableSet] at h1
    filter_upwards [eventually_lt_of_lt_liminf (ht.trans_le h1)] with i hi
    rwa [Measure.map_apply_of_aemeasurable (hd.forall_aemeasurable i) hG.measurableSet] at hi
  exact lowerMed_tendsto_of_tails (Eventually.of_forall hd.forall_aemeasurable) hX h (fun a t ht => key _ isOpen_Ioi t ht) fun b t ht => key _ isOpen_Iio t ht

/-- **Medians converge under almost sure convergence**, if the limit has full support. `l` may be `𝓝[<] c`: the variables may be indexed by all real parameters. -/
theorem lowerMed_tendsto_of_ae {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Y : ι → Ω → ℝ≥0∞} [IsProbabilityMeasure P] (hY : ∀ᶠ i in l, AEMeasurable (Y i) P)
    (hX : Measurable X) (h : FullSupport P X) (hlim : ∀ᵐ ω ∂P, Tendsto (fun i => Y i ω) l (𝓝 (X ω))) : Tendsto (fun i => lowerMed P (Y i)) l (𝓝 (lowerMed P X)) := by
  have key : ∀ G : Set ℝ≥0∞, IsOpen G → ∀ t : ℝ≥0∞, t < P (X ⁻¹' G) → ∀ᶠ i in l, t < P (Y i ⁻¹' G) := fun G hG t ht => by
    by_contra hn
    obtain ⟨u, hu, h1⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hn).and_eventually hY)
    have h2 : P (X ⁻¹' G) ≤ liminf (fun n => P (Y (u n) ⁻¹' G)) atTop := by
      calc P (X ⁻¹' G) = ∫⁻ ω, (X ⁻¹' G).indicator 1 ω ∂P := (lintegral_indicator_one (hX hG.measurableSet)).symm
        _ ≤ ∫⁻ ω, liminf (fun n => (Y (u n) ⁻¹' G).indicator (1 : Ω → ℝ≥0∞) ω) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hlim] with ω hω
          by_cases hG' : X ω ∈ G
          · rw [indicator_of_mem (show ω ∈ X ⁻¹' G from hG')]
            refine le_liminf_of_le (by isBoundedDefault) ?_
            filter_upwards [(hω.comp hu).eventually (hG.mem_nhds hG')] with n hn
            rw [indicator_of_mem (show ω ∈ Y (u n) ⁻¹' G from hn)]
          · rw [indicator_of_notMem (show ω ∉ X ⁻¹' G from hG')]; exact bot_le
        _ ≤ liminf (fun n => ∫⁻ ω, (Y (u n) ⁻¹' G).indicator 1 ω ∂P) atTop :=
          lintegral_liminf_le' fun n => (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ ((h1 n).2.nullMeasurable hG.measurableSet)
        _ = _ := by simp only [fun n => lintegral_indicator_one₀ ((h1 n).2.nullMeasurable hG.measurableSet)]
    have h3 : liminf (fun n => P (Y (u n) ⁻¹' G)) atTop ≤ t := liminf_le_of_frequently_le' (Frequently.of_forall fun n => not_lt.1 (h1 n).1)
    exact absurd (h2.trans h3) (not_le.2 ht)
  exact lowerMed_tendsto_of_tails hY hX h (fun a t ht => key _ isOpen_Ioi t ht) fun b t ht => key _ isOpen_Iio t ht

end SubcriticalLimit.Cn2
