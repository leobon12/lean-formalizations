import ParameterizedWalk.Path.PathSpaceLaws
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Tools for the Lévy–Prokhorov distance (T7 Lemma 7.11.A, ARCHITECTURE §3.6)

No bounded-Lipschitz distance is used: the direct forms of the two facts T7 uses it for are enough.

* `levyProkhorovEDist_map_le_of_lipschitz`: `1`-Lipschitz maps do not increase `d^Pr`;
* `levyProkhorovEDist_bind_le`: the mixture inequality (ARCHITECTURE D6), with the bad set of mixing variables measured as an outer measure;
* `levyProkhorovEDist_map_le_of_coupling_max`: couplings in the form `P[ρ ≤ dist] ≤ q ⇒ d^Pr ≤ max ρ q`;
* `measurable_levyProkhorovEDist`: Lemma 7.11.A(d), measurability of `d^Pr` of two kernels of finite measures, on any separable pseudo-emetric
  space; tightness is not needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Limit

variable {E F Y : Type*} [MeasurableSpace E] [PseudoEMetricSpace E] [MeasurableSpace F] [PseudoEMetricSpace F]
  [MeasurableSpace Y]

/-- `1`-Lipschitz maps do not increase the Lévy–Prokhorov distance. -/
theorem levyProkhorovEDist_map_le_of_lipschitz [OpensMeasurableSpace F] {φ : E → F} (hφ : Measurable φ)
    (hL : ∀ x y, edist (φ x) (φ y) ≤ edist x y) (μ ν : Measure E) :
    levyProkhorovEDist (μ.map φ) (ν.map φ) ≤ levyProkhorovEDist μ ν := by
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hε hεtop hB => ?_
  have hsub : thickening ε.toReal (φ ⁻¹' B) ⊆ φ ⁻¹' thickening ε.toReal B := by
    intro x hx
    rw [mem_thickening_iff_infEDist_lt, ENNReal.ofReal_toReal hεtop.ne, infEDist_lt_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    change φ x ∈ thickening ε.toReal B
    rw [mem_thickening_iff_infEDist_lt, ENNReal.ofReal_toReal hεtop.ne, infEDist_lt_iff]
    exact ⟨φ y, hy, (hL x y).trans_lt hxy⟩
  have hO : MeasurableSet (thickening ε.toReal B) := isOpen_thickening.measurableSet
  rw [Measure.map_apply hφ hB, Measure.map_apply hφ hB, Measure.map_apply hφ hO, Measure.map_apply hφ hO]
  have hB' := hφ hB
  exact ⟨(left_measure_le_of_levyProkhorovEDist_lt hε hB').trans (by gcongr),
    (right_measure_le_of_levyProkhorovEDist_lt hε hB').trans (by gcongr)⟩

/-- Couplings: if `Y, Z` live on one space and `P[ρ ≤ dist(Y, Z)] ≤ q`, then `d^Pr(law Y, law Z) ≤ max ρ q`. -/
theorem levyProkhorovEDist_map_le_of_coupling_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U V : Ω → E}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {ρ q : ℝ≥0∞}
    (h : P {ω | ρ ≤ edist (U ω) (V ω)} ≤ q) :
    levyProkhorovEDist (P.map U) (P.map V) ≤ max ρ q := by
  refine ParameterizedWalk.levyProkhorovEDist_map_le_of_coupling hU hV
    ((measure_mono fun ω hω => ?_).trans (h.trans (le_max_right _ _)))
  exact (le_max_left ρ q).trans (le_of_lt hω)

/-- **The mixture inequality** (ARCHITECTURE D6): `d^Pr(∫ κ dQ, ν) ≤ η + Q(d^Pr(κ, ν) ≥ η)`, where the bad set is measured as an outer measure. -/
theorem levyProkhorovEDist_bind_le [OpensMeasurableSpace E] {Q : Measure Y} [IsProbabilityMeasure Q] {κ : Y → Measure E}
    (hκ : AEMeasurable κ Q) (hprob : ∀ᵐ y ∂Q, κ y Set.univ ≤ 1) (ν : Measure E) [IsProbabilityMeasure ν] {η q : ℝ≥0∞}
    (hq : Q {y | η ≤ levyProkhorovEDist (κ y) ν} ≤ q) :
    levyProkhorovEDist (Q.bind κ) ν ≤ η + q := by
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hε hεtop hB => ?_
  have hηtop : η ≠ ⊤ := ne_top_of_lt (lt_of_le_of_lt le_self_add hε)
  have hqtop : q ≠ ⊤ := ne_top_of_lt (lt_of_le_of_lt le_add_self hε)
  have hO : MeasurableSet (thickening ε.toReal B) := isOpen_thickening.measurableSet
  set bad : Set Y := {y | η ≤ levyProkhorovEDist (κ y) ν} with hbad
  set hull : Set Y := toMeasurable Q bad with hhull
  have hhullm : MeasurableSet hull := measurableSet_toMeasurable _ _
  have hhullQ : Q hull ≤ q := by rw [hhull, measure_toMeasurable]; exact hq
  have hηε : η ≤ ε := le_self_add.trans hε.le
  have hthick : η.toReal ≤ ε.toReal := ENNReal.toReal_mono hεtop.ne hηε
  have hgood : ∀ y, y ∉ hull → levyProkhorovEDist (κ y) ν < η := fun y hy => by
    by_contra hcon
    exact hy (subset_toMeasurable Q bad (not_lt.1 hcon))
  have hbind : ∀ A : Set E, MeasurableSet A → Q.bind κ A = ∫⁻ y, κ y A ∂Q := fun A hA =>
    Measure.bind_apply hA hκ
  have hindic : ∫⁻ y, hull.indicator 1 y ∂Q = Q hull := lintegral_indicator_one hhullm
  constructor
  · rw [hbind B hB]
    calc ∫⁻ y, κ y B ∂Q
        ≤ ∫⁻ y, (ν (thickening ε.toReal B) + η) + hull.indicator 1 y ∂Q := by
          refine lintegral_mono_ae ?_
          filter_upwards [hprob] with y hy
          by_cases hyh : y ∈ hull
          · refine le_trans ?_ le_add_self
            simp only [hyh, Set.indicator_of_mem, Pi.one_apply]
            exact (measure_mono (Set.subset_univ _)).trans hy
          · refine le_trans ?_ le_self_add
            refine (left_measure_le_of_levyProkhorovEDist_lt (hgood y hyh) hB).trans ?_
            gcongr
      _ = ν (thickening ε.toReal B) + η + Q hull := by
          rw [lintegral_add_right _ (measurable_one.indicator hhullm), lintegral_const, hindic, measure_univ, mul_one]
      _ ≤ ν (thickening ε.toReal B) + η + q := by gcongr
      _ ≤ ν (thickening ε.toReal B) + ε := by rw [add_assoc]; gcongr
  · rw [hbind _ hO]
    have hOη : MeasurableSet (thickening η.toReal B) := isOpen_thickening.measurableSet
    calc ν B ≤ ∫⁻ y, κ y (thickening ε.toReal B) + (η + hull.indicator 1 y) ∂Q := by
          have hconst : ν B = ∫⁻ _, ν B ∂Q := by simp
          rw [hconst]
          refine lintegral_mono fun y => ?_
          by_cases hyh : y ∈ hull
          · simp only [hyh, Set.indicator_of_mem, Pi.one_apply]
            refine (prob_le_one).trans ?_
            exact le_add_left (le_add_self)
          · refine (right_measure_le_of_levyProkhorovEDist_lt (hgood y hyh) hB).trans ?_
            refine add_le_add ?_ le_self_add
            exact measure_mono (thickening_mono hthick _)
      _ = ∫⁻ y, κ y (thickening ε.toReal B) ∂Q + (η + Q hull) := by
          have hm : Measurable fun y => η + hull.indicator (1 : Y → ℝ≥0∞) y :=
            measurable_const.add (measurable_one.indicator hhullm)
          rw [lintegral_add_right _ hm, lintegral_add_left measurable_const, lintegral_const, hindic, measure_univ, mul_one]
      _ ≤ ∫⁻ y, κ y (thickening ε.toReal B) ∂Q + ε := by
          gcongr
          exact (add_le_add le_rfl hhullQ).trans hε.le

section Measurability

variable [OpensMeasurableSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E]

/-- The finite union of the balls `B(e_i, r)`, `i ∈ s`, around a dense sequence. -/
def ballUnion (E : Type*) [PseudoEMetricSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E] (s : Finset ℕ) (r : ℚ) : Set E :=
  ⋃ i ∈ s, thickening (r : ℝ) {TopologicalSpace.denseSeq E i}

omit [OpensMeasurableSpace E] [MeasurableSpace E] in
lemma isOpen_ballUnion (s : Finset ℕ) (r : ℚ) : IsOpen (ballUnion E s r) :=
  isOpen_biUnion fun _ _ => isOpen_thickening

/-- The two defining inequalities at level `c`, on the countable family. -/
def LevelAt (μ ν : Measure E) (c : ℝ≥0) : Prop :=
  ∀ (s : Finset ℕ) (r : ℚ),
    μ (ballUnion E s r) ≤ ν (thickening (c : ℝ) (ballUnion E s r)) + (c : ℝ≥0∞) ∧
    ν (ballUnion E s r) ≤ μ (thickening (c : ℝ) (ballUnion E s r)) + (c : ℝ≥0∞)

lemma levelAt_of_lt {μ ν : Measure E} {c : ℝ≥0} (h : levyProkhorovEDist μ ν < (c : ℝ≥0∞)) : LevelAt μ ν c := by
  intro s r
  have hm : MeasurableSet (ballUnion E s r) := (isOpen_ballUnion s r).measurableSet
  have h1 := left_measure_le_of_levyProkhorovEDist_lt h hm
  have h2 := right_measure_le_of_levyProkhorovEDist_lt h hm
  simpa using And.intro h1 h2

/-- One half of `LevelAt` passes from the countable family to all sets. -/
lemma half_of_levelAt {μ ν : Measure E} [IsFiniteMeasure μ] {c : ℝ≥0}
    (h : ∀ (s : Finset ℕ) (r : ℚ), μ (ballUnion E s r) ≤ ν (thickening (c : ℝ) (ballUnion E s r)) + (c : ℝ≥0∞))
    {ε : ℝ≥0∞} (hε : 0 < ε) (hεtop : ε < ∞) (B : Set E) :
    μ B ≤ ν (thickening ((c : ℝ≥0∞) + ε).toReal B) + (c : ℝ≥0∞) + ε := by
  classical
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop.ne
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (half_pos hεr)
  set e := TopologicalSpace.denseSeq E with he
  let I : Set ℕ := {i | (thickening (r : ℝ) {e i} ∩ B).Nonempty}
  let s : ℕ → Finset ℕ := fun n => (Finset.range n).filter (· ∈ I)
  have hAmono : Monotone fun n => ballUnion E (s n) r := by
    intro m n hmn x hx
    simp only [ballUnion, Set.mem_iUnion, s, Finset.mem_filter, Finset.mem_range, exists_prop] at hx ⊢
    obtain ⟨i, ⟨him, hiI⟩, hxi⟩ := hx
    exact ⟨i, ⟨lt_of_lt_of_le him hmn, hiI⟩, hxi⟩
  have hcover : B ⊆ ⋃ n, ballUnion E (s n) r := by
    intro x hx
    have hxO : (thickening (r : ℝ) {x}).Nonempty := ⟨x, self_subset_thickening hr0 _ (Set.mem_singleton x)⟩
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_mem_open isOpen_thickening hxO
    have hxi : x ∈ thickening (r : ℝ) {e i} := by
      rw [mem_thickening_iff_infEDist_lt, infEDist_singleton] at hi ⊢
      rwa [edist_comm]
    refine Set.mem_iUnion.2 ⟨i + 1, Set.mem_iUnion₂.2 ⟨i, ?_, hxi⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self i), ⟨x, hxi, hx⟩⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hAmono
  have hlim' := hlim.add (tendsto_const_nhds (x := ε))
  have hltop : μ (⋃ n, ballUnion E (s n) r) < μ (⋃ n, ballUnion E (s n) r) + ε :=
    ENNReal.lt_add_right (measure_ne_top _ _) hε.ne'
  obtain ⟨n, hn⟩ := (hlim'.eventually (lt_mem_nhds hltop)).exists
  have hsub : ballUnion E (s n) r ⊆ thickening ((r : ℝ) + r) B := by
    intro x hx
    simp only [ballUnion, Set.mem_iUnion, s, Finset.mem_filter, Finset.mem_range, exists_prop] at hx
    obtain ⟨i, ⟨-, y, hy, hyB⟩, hxi⟩ := hx
    rw [mem_thickening_iff_infEDist_lt, infEDist_singleton] at hxi hy
    rw [mem_thickening_iff_infEDist_lt, infEDist_lt_iff]
    refine ⟨y, hyB, ?_⟩
    calc edist x y ≤ edist x (e i) + edist (e i) y := edist_triangle _ _ _
      _ < ENNReal.ofReal r + ENNReal.ofReal r := by
          rw [edist_comm (e i) y]
          exact ENNReal.add_lt_add hxi hy
      _ = ENNReal.ofReal ((r : ℝ) + r) := (ENNReal.ofReal_add hr0.le hr0.le).symm
  have hthick : thickening (c : ℝ) (ballUnion E (s n) r) ⊆ thickening ((c : ℝ≥0∞) + ε).toReal B := by
    refine (thickening_subset_of_subset (c : ℝ) hsub).trans ?_
    refine (thickening_thickening_subset (c : ℝ) ((r : ℝ) + r) B).trans (thickening_mono ?_ B)
    rw [ENNReal.toReal_add ENNReal.coe_ne_top hεtop.ne, ENNReal.coe_toReal]
    linarith
  calc μ B ≤ μ (⋃ n, ballUnion E (s n) r) := measure_mono hcover
    _ ≤ μ (ballUnion E (s n) r) + ε := hn.le
    _ ≤ ν (thickening (c : ℝ) (ballUnion E (s n) r)) + (c : ℝ≥0∞) + ε := by gcongr; exact h _ _
    _ ≤ _ := by gcongr

/-- **Lemma 7.11.A(d)**: for two measurable kernels of finite measures on a separable space, `d^Pr` is measurable. -/
theorem measurable_levyProkhorovEDist {κ₁ κ₂ : Y → Measure E} (h₁ : Measurable κ₁) (h₂ : Measurable κ₂)
    (hf₁ : ∀ y, IsFiniteMeasure (κ₁ y)) (hf₂ : ∀ y, IsFiniteMeasure (κ₂ y)) :
    Measurable fun y => levyProkhorovEDist (κ₁ y) (κ₂ y) := by
  refine measurable_of_Iio fun a => ?_
  have hset : (fun y => levyProkhorovEDist (κ₁ y) (κ₂ y)) ⁻¹' Set.Iio a =
      ⋃ (q : ℚ) (_ : (Real.toNNReal q : ℝ≥0∞) < a), {y | LevelAt (κ₁ y) (κ₂ y) (Real.toNNReal q)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hy
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hy
      exact ⟨q, hq2, levelAt_of_lt hq1⟩
    · rintro ⟨q, hq, hL⟩
      refine lt_of_le_of_lt ?_ hq
      have := hf₁ y
      have := hf₂ y
      refine levyProkhorovEDist_le_of_forall_add_pos_le _ _ _ fun ε B hε hεtop _ => ⟨?_, ?_⟩
      · exact half_of_levelAt (fun s r => (hL s r).1) hε hεtop B
      · exact half_of_levelAt (fun s r => (hL s r).2) hε hεtop B
  rw [hset]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
  have : {y | LevelAt (κ₁ y) (κ₂ y) (Real.toNNReal q)} = ⋂ (s : Finset ℕ) (r : ℚ),
      {y | κ₁ y (ballUnion E s r) ≤ κ₂ y (thickening (Real.toNNReal q : ℝ) (ballUnion E s r)) + (Real.toNNReal q : ℝ≥0∞)} ∩
      {y | κ₂ y (ballUnion E s r) ≤ κ₁ y (thickening (Real.toNNReal q : ℝ) (ballUnion E s r)) + (Real.toNNReal q : ℝ≥0∞)} := by
    ext y
    simp [LevelAt]
  rw [this]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun r => ?_
  have hB : MeasurableSet (ballUnion E s r) := (isOpen_ballUnion s r).measurableSet
  have hT : MeasurableSet (thickening (Real.toNNReal q : ℝ) (ballUnion E s r)) := isOpen_thickening.measurableSet
  exact (measurableSet_le (Measure.measurable_coe hB |>.comp h₁)
      ((Measure.measurable_coe hT |>.comp h₂).add_const _)).inter
    (measurableSet_le (Measure.measurable_coe hB |>.comp h₂)
      ((Measure.measurable_coe hT |>.comp h₁).add_const _))

end Measurability

end GMCTilings.Limit
