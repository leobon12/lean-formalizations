import HigherDimLQGMetric.Metric.WeightedLength
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Rational partition codes for Lemma A.9 (paper pp. 103–104) -/

noncomputable section

open Set Filter Topology HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric.Appendix

/-- Rational times together with the two endpoints, as required in Lemma A.9. -/
def rationalTimes (a b : ℝ) : Set ℝ := insert a (insert b (range ((↑) : ℚ → ℝ)))

instance (a b : ℝ) : Countable (rationalTimes a b) := by
  apply Set.Countable.to_subtype
  exact ((Set.countable_range ((↑) : ℚ → ℝ)).insert b).insert a

/-- A finite rational-or-endpoint partition. Its finite time vector makes this
a countable code type, unlike an unrestricted infinite sequence of times. -/
def RationalPartition (a b : ℝ) :=
  Σ n : ℕ, {t : Fin (n + 1) → rationalTimes a b //
    Monotone (fun i => (t i : ℝ)) ∧ (t 0 : ℝ) = a ∧ (t (Fin.last n) : ℝ) = b}

instance (a b : ℝ) : Countable (RationalPartition a b) := by
  unfold RationalPartition
  infer_instance

/-- Interpret a rational partition using the existing general partition API. -/
def RationalPartition.toPartition {a b : ℝ} (p : RationalPartition a b) : IccPartition a b where
  n := p.1
  t i := p.2.1 ⟨min i p.1, by omega⟩
  mono := by
    intro i hi j hj hij
    exact p.2.2.1 (show (⟨min i p.1, by omega⟩ : Fin (p.1 + 1)) ≤
      ⟨min j p.1, by omega⟩ from min_le_min_right p.1 hij)
  zero := by simpa using p.2.2.2.1
  last := by
    simpa only [min_self, Fin.last] using p.2.2.2.2

/-- Supremum over the countable rational partition codes of Lemma A.9. -/
def rationalPartitionSup (g : ℝ → ℝ → ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ p : RationalPartition a b, p.toPartition.sum g

theorem rationalPartitionSup_le (g : ℝ → ℝ → ℝ≥0∞) (a b : ℝ) :
    rationalPartitionSup g a b ≤ partitionSup g a b :=
  iSup_le fun p => le_partitionSup p.toPartition

private def gridFloor (n : ℕ) (t : ℝ) : ℝ :=
  (⌊t * (n + 1)⌋ : ℝ) / (n + 1)

private theorem gridFloor_le (n : ℕ) (t : ℝ) : gridFloor n t ≤ t := by
  rw [gridFloor, div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
  exact Int.floor_le _

private theorem gridFloor_mono (n : ℕ) : Monotone (gridFloor n) := by
  intro s t hst
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr
    (Int.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity)))) (by positivity)

private theorem gridFloor_tendsto (t : ℝ) :
    Tendsto (fun n => gridFloor n t) atTop (𝓝 t) := by
  have hlow : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    change t - 1 / ((n : ℝ) + 1) ≤ (⌊t * (n + 1)⌋ : ℝ) / (n + 1)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have h := Int.lt_floor_add_one (t * (n + 1))
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    nlinarith
  · exact fun n => gridFloor_le n t

private def roundedTime (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if b ≤ t then b else max a (gridFloor n t)

private theorem roundedTime_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    MonotoneOn (roundedTime a b n) (Icc a b) := by
  intro s hs t ht hst
  unfold roundedTime
  split_ifs with hbs hbt hbt
  · exact le_rfl
  · exact False.elim (hbt (hbs.trans hst))
  · exact max_le hab ((gridFloor_le n s).trans hs.2)
  · exact max_le_max_left a (gridFloor_mono n hst)

private theorem roundedTime_zero {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    roundedTime a b n a = a := by
  unfold roundedTime
  split_ifs with h
  · exact le_antisymm h hab
  · exact max_eq_left (gridFloor_le n a)

private theorem roundedTime_last (a b : ℝ) (n : ℕ) : roundedTime a b n b = b := by
  simp [roundedTime]

private theorem roundedTime_mem (a b : ℝ) (n : ℕ) (t : ℝ) :
    roundedTime a b n t ∈ rationalTimes a b := by
  unfold roundedTime rationalTimes
  split_ifs
  · exact mem_insert_of_mem _ (mem_insert _ _)
  · rcases le_total (gridFloor n t) a with h | h
    · rw [max_eq_left h]; exact mem_insert _ _
    · rw [max_eq_right h]
      refine mem_insert_of_mem _ (mem_insert_of_mem _ ?_)
      exact ⟨(⌊t * (n + 1)⌋ : ℚ) / (n + 1), by simp [gridFloor]⟩

private theorem roundedTime_tendsto {a b t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun n => roundedTime a b n t) atTop (𝓝 t) := by
  unfold roundedTime
  split_ifs with h
  · have : b = t := le_antisymm h ht.2
    simp [this]
  · simpa [max_eq_right ht.1] using
      (tendsto_const_nhds (x := a)).max (gridFloor_tendsto t)

private def roundedPartition {a b : ℝ} (p : IccPartition a b) (k : ℕ) :
    RationalPartition a b :=
  ⟨p.n, ⟨fun i => ⟨roundedTime a b k (p.t i), roundedTime_mem a b k (p.t i)⟩,
    (fun i j hij => roundedTime_mono p.le k (p.mem_Icc (by omega))
      (p.mem_Icc (by omega)) (p.le_t hij (by omega))),
    by simpa only [Fin.val_zero, p.zero] using roundedTime_zero p.le k,
    by simpa only [Fin.last, p.last] using roundedTime_last a b k⟩⟩

private theorem roundedPartition_t {a b : ℝ} (p : IccPartition a b) (k i : ℕ)
    (hi : i ≤ p.n) :
    (roundedPartition p k).toPartition.t i = roundedTime a b k (p.t i) := by
  change roundedTime a b k (p.t (min i p.n)) = _
  rw [min_eq_left hi]

private theorem roundedPartition_tendsto {a b : ℝ} (p : IccPartition a b) (i : ℕ)
    (hi : i ≤ p.n) :
    Tendsto (fun k => (roundedPartition p k).toPartition.t i) atTop (𝓝 (p.t i)) := by
  simp_rw [roundedPartition_t p _ _ hi]
  exact roundedTime_tendsto (p.mem_Icc hi)

/-- Lemma A.9: lower semicontinuity passes to convergent coordinates. -/
theorem lsc_le_liminf {Z ι : Type*} [TopologicalSpace Z] {l : Filter ι}
    {g : Z → ℝ≥0∞} (hg : LowerSemicontinuous g) {u : ι → Z} {z : Z}
    (hu : Tendsto u l (𝓝 z)) : g z ≤ liminf (fun i => g (u i)) l := by
  exact (lowerSemicontinuous_iff_le_liminf.mp hg z).trans hu.liminf_le_liminf_comp

/-- Lemma A.9 (pp. 103–104): a lower-semicontinuous partition kernel has the
same supremum over all partitions and the countable rational partition codes. -/
theorem partitionSup_eq_rational {g : ℝ → ℝ → ℝ≥0∞}
    (hg : LowerSemicontinuous (fun st : ℝ × ℝ => g st.1 st.2)) (a b : ℝ) :
    partitionSup g a b = rationalPartitionSup g a b := by
  apply le_antisymm
  · refine partitionSup_le fun p => ?_
    have hs : LowerSemicontinuous (fun t : ℕ → ℝ =>
        ∑ i ∈ Finset.range p.n, g (t i) (t (i + 1))) := by
      apply lowerSemicontinuous_sum
      intro i _
      change LowerSemicontinuous ((fun st : ℝ × ℝ => g st.1 st.2) ∘
        (fun t : ℕ → ℝ => (t i, t (i + 1))))
      exact hg.comp ((continuous_apply i).prodMk (continuous_apply (i + 1)))
    let q : ℕ → ℕ → ℝ := fun k i =>
      if i ≤ p.n then (roundedPartition p k).toPartition.t i else p.t i
    have hq : Tendsto q atTop (𝓝 p.t) := by
      apply tendsto_pi_nhds.mpr
      intro i
      by_cases hi : i ≤ p.n
      · simpa only [q, ite_eq_left hi] using roundedPartition_tendsto p i hi
      · simp only [q, ite_eq_right hi]
        exact tendsto_const_nhds
    have hsum := lsc_le_liminf hs hq
    change p.sum g ≤ _
    calc
      p.sum g ≤ liminf (fun k => ∑ i ∈ Finset.range p.n,
          g (q k i) (q k (i + 1))) atTop := hsum
      _ ≤ rationalPartitionSup g a b := by
        apply liminf_le_of_frequently_le'
        apply Filter.Eventually.frequently
        apply Filter.Eventually.of_forall
        intro k
        have heq : (∑ i ∈ Finset.range p.n, g (q k i) (q k (i + 1))) =
            (roundedPartition p k).toPartition.sum g := by
          apply Finset.sum_congr rfl
          intro i hi
          have hin := Finset.mem_range.mp hi
          simp only [q, ite_eq_left hin.le, ite_eq_left (show i + 1 ≤ p.n by omega)]
        rw [heq]
        exact le_iSup (fun r : RationalPartition a b => r.toPartition.sum g) _
  · exact rationalPartitionSup_le g a b

/-- A partition supremum preserves joint lower semicontinuity in arbitrary
distance/curve coordinates (the finite-partition argument in Lemma A.9). -/
theorem lowerSemicontinuous_partitionSup {Z : Type*} [TopologicalSpace Z]
    (g : Z → ℝ → ℝ → ℝ≥0∞) (a b : ℝ)
    (hg : ∀ s t, LowerSemicontinuous (fun z => g z s t)) :
    LowerSemicontinuous (fun z => partitionSup (g z) a b) := by
  unfold partitionSup IccPartition.sum
  exact lowerSemicontinuous_iSup fun p =>
    lowerSemicontinuous_sum fun i _ => hg (p.t i) (p.t (i + 1))

/-- Lemma A.9: the countable partition formula makes length tests Borel.
The coordinates may be any measurable parameter space. -/
theorem measurable_partitionSup {Z : Type*} [MeasurableSpace Z]
    (g : Z → ℝ → ℝ → ℝ≥0∞) (a b : ℝ)
    (hgt : ∀ z, LowerSemicontinuous (fun st : ℝ × ℝ => g z st.1 st.2))
    (hgz : ∀ s t, Measurable (fun z => g z s t)) :
    Measurable (fun z => partitionSup (g z) a b) := by
  simp_rw [partitionSup_eq_rational (hgt _) a b]
  unfold rationalPartitionSup IccPartition.sum
  exact Measurable.iSup fun p =>
    Finset.measurable_sum _ fun i _ => hgz (p.toPartition.t i) (p.toPartition.t (i + 1))

/-- Lemma A.9: the ordinary length is the supremum of its rational partition
sums, with endpoints included. Neither the triangle inequality nor finiteness is needed. -/
theorem curveLength_eq_rational {X : Type*} [TopologicalSpace X]
    (D : X → X → ℝ≥0∞) (hD : LowerSemicontinuous (fun xy : X × X => D xy.1 xy.2))
    (P : ℝ → X) (hP : Continuous P) (a b : ℝ) :
    curveLengthWith D P a b =
      rationalPartitionSup (fun s t => D (P s) (P t)) a b := by
  apply partitionSup_eq_rational
  exact hD.comp ((hP.comp continuous_fst).prodMk (hP.comp continuous_snd))

/-- Lemma A.9: length is Borel jointly in the distance and curve coordinates. -/
theorem measurable_curveLength {Z X : Type*} [MeasurableSpace Z]
    [TopologicalSpace X] [MeasurableSpace X]
    (D : Z → X → X → ℝ≥0∞) (P : Z → ℝ → X) (a b : ℝ)
    (hDt : ∀ z, LowerSemicontinuous (fun xy : X × X => D z xy.1 xy.2))
    (hDm : Measurable (fun zxy : Z × (X × X) => D zxy.1 zxy.2.1 zxy.2.2))
    (hPt : ∀ z, Continuous (P z)) (hPm : ∀ t, Measurable (fun z => P z t)) :
    Measurable (fun z => curveLengthWith (D z) (P z) a b) := by
  apply measurable_partitionSup
  · intro z
    exact (hDt z).comp (((hPt z).comp continuous_fst).prodMk
      ((hPt z).comp continuous_snd))
  · intro s t
    exact hDm.comp (measurable_id.prodMk ((hPm s).prodMk (hPm t)))

/-- Lemma A.9: length is lower semicontinuous whenever distance evaluation is
jointly lower semicontinuous and curve evaluation is continuous. This is the
topological form used for epigraph distance coordinates and uniform curve coordinates. -/
theorem lowerSemicontinuous_curveLength {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] (D : Z → X → X → ℝ≥0∞) (P : Z → ℝ → X) (a b : ℝ)
    (hD : LowerSemicontinuous (fun zxy : Z × (X × X) => D zxy.1 zxy.2.1 zxy.2.2))
    (hP : ∀ t, Continuous (fun z => P z t)) :
    LowerSemicontinuous (fun z => curveLengthWith (D z) (P z) a b) := by
  apply lowerSemicontinuous_partitionSup
  intro s t
  exact hD.comp (continuous_id.prodMk ((hP s).prodMk (hP t)))

end PositiveQMetric.Appendix
