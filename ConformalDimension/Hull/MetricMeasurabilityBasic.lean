import ConformalDimension.Hull.Measurability
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LQGMetric.Metric.Midpoint

/-!
# Hull data as Borel functions of the metric: the standing set (packet PC5, item 1, part 1)

`ContMetric d` carries the subtype of the compact-open topology of `C(ℝ^d × ℝ^d, ℝ)` and its Borel σ-algebra
(`Subtype.borelSpace`). This file proves:

* joint continuity of the evaluation `(D, z, w) ↦ D(z, w)` (`continuous_metric_eval`, `Continuous.metric_eval`);
* the set of proper metrics is Borel: properness is coercivity at `0`, read on countably many levels
  (`properSpace_iff_mem_coerciveSet`, `measurableSet_properSet`);
* the set `standingSet d` of proper length metrics (the standing hypotheses (SH) of part A) is Borel:
  on proper metrics, being a length space is equivalent to having strict rational approximate midpoints between the
  points of a fixed dense sequence (Menger's lemma, `LQGMetric.MetricGeometry.isLengthSpace_of_hasApproxMidpoints`,
  and its converse); `measurableSet_standingSet`.

This is the `ℝ^d` analogue of `LQGMetric.LocalEvent.lenSet` (planar, `ℂ`), with properness in coercive form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open LQGMetric.MetricGeometry

variable {d : ℕ}

/-! ### Continuity of the evaluation -/

/-- Joint continuity of `(D, (z, w)) ↦ D(z, w)` on `ContMetric d × (ℝ^d × ℝ^d)`. -/
theorem continuous_metric_eval : Continuous fun q : ContMetric d × (Rd d × Rd d) => q.1.1 q.2 :=
  continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)

/-- Composite form of `continuous_metric_eval`. -/
theorem Continuous.metric_eval {X : Type*} [TopologicalSpace X] {D : X → ContMetric d} {f g : X → Rd d}
    (hD : Continuous D) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (D x).1 (f x, g x) :=
  continuous_metric_eval.comp (hD.prodMk (hf.prodMk hg))

/-! ### A dense sequence of `ℝ^d` -/

/-- A fixed dense sequence of `ℝ^d`. -/
def dseq (d : ℕ) : ℕ → Rd d := TopologicalSpace.denseSeq (Rd d)

theorem denseRange_dseq : DenseRange (dseq d) := TopologicalSpace.denseRange_denseSeq (Rd d)

/-- Every nonempty open set of `ℝ^d` contains a point of the dense sequence. -/
theorem exists_dseq_mem {U : Set (Rd d)} (hU : IsOpen U) (hne : U.Nonempty) : ∃ k, dseq d k ∈ U :=
  denseRange_dseq.exists_mem_open hU hne

/-- Points of the dense sequence approximate every point in the metric `D`. -/
theorem exists_dseq_metric_lt (D : ContMetric d) (x : Rd d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k, D.1 (x, dseq d k) < δ := by
  have ho : IsOpen {y : Rd d | D.1 (x, y) < δ} :=
    isOpen_lt (D.continuous_apply.comp (continuous_const.prodMk continuous_id)) continuous_const
  exact exists_dseq_mem ho ⟨x, by simp only [mem_ofPred_eq, D.apply_self, hδ]⟩

/-! ### Properness is a Borel condition -/

/-- Coercivity of `D(0, ·)` read on integer levels. -/
def coerciveSet (d : ℕ) : Set (ContMetric d) :=
  {D | ∀ k : ℕ, ∃ n : ℕ, ∀ z : Rd d, (n : ℝ) ≤ ‖z‖ → (k : ℝ) ≤ D.1 (0, z)}

/-- The metrics `D` for which `(ℝ^d, D)` is proper. -/
def properSet (d : ℕ) : Set (ContMetric d) := {D | ProperSpace D.Space}

/-- **The standing hypotheses (SH)**: proper length metrics. -/
def standingSet (d : ℕ) : Set (ContMetric d) := {D | D.IsLength ∧ ProperSpace D.Space}

/-- A coercive continuous metric is proper. -/
theorem properSpace_of_coercive (D : ContMetric d)
    (h : ∀ M : ℝ, ∃ R : ℝ, ∀ z : Rd d, R ≤ ‖z‖ → M < D.1 (0, z)) : ProperSpace D.Space := by
  refine ⟨fun x r => ?_⟩
  obtain ⟨R, hR⟩ := h (D.1 (0, D.unpt x) + r)
  have hA : IsCompact (D.pt ⁻¹' Metric.closedBall x r) := by
    refine (isCompact_closedBall (0 : Rd d) R).of_isClosed_subset
      (Metric.isClosed_closedBall.preimage D.continuous_pt) fun v hv => ?_
    have hv' : D.1 (v, D.unpt x) ≤ r := Metric.mem_closedBall.mp hv
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hvR
    have h1 := hR v (not_le.1 hvR).le
    have h2 := D.apply_triangle 0 (D.unpt x) v
    have h3 := D.apply_comm v (D.unpt x)
    linarith
  have himg := hA.image D.continuous_pt
  rwa [Set.image_preimage_eq _ (fun y => ⟨D.unpt y, rfl⟩)] at himg

theorem properSpace_iff_mem_coerciveSet (D : ContMetric d) : ProperSpace D.Space ↔ D ∈ coerciveSet d := by
  constructor
  · intro hP k
    obtain ⟨R, hR⟩ := exists_lt_metric_of_norm_ge D 0 (k : ℝ)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact ⟨n, fun z hz => (hR z (by simpa using hn.trans hz)).le⟩
  · intro h
    refine properSpace_of_coercive D fun M => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt M
    obtain ⟨n, hn⟩ := h k
    exact ⟨n, fun z hz => hk.trans_le (hn z hz)⟩

theorem properSet_eq_coerciveSet : properSet d = coerciveSet d :=
  Set.ext fun D => properSpace_iff_mem_coerciveSet D

/-- For fixed `n`, `k`, the condition `∀ z, n ≤ |z| → k ≤ D(0, z)` is closed in `D`. -/
theorem isClosed_coercive_level (n : ℝ) (k : ℝ) :
    IsClosed {D : ContMetric d | ∀ z : Rd d, n ≤ ‖z‖ → k ≤ D.1 (0, z)} := by
  have : {D : ContMetric d | ∀ z : Rd d, n ≤ ‖z‖ → k ≤ D.1 (0, z)} =
      ⋂ z : Rd d, {D : ContMetric d | n ≤ ‖z‖ → k ≤ D.1 (0, z)} := by
    ext D; simp only [mem_ofPred_eq, mem_iInter]
  rw [this]
  refine isClosed_iInter fun z => ?_
  by_cases hz : n ≤ ‖z‖
  · simp only [hz, true_imp_iff]
    exact isClosed_le continuous_const
      (Continuous.metric_eval continuous_id continuous_const continuous_const)
  · simp only [hz, false_imp_iff, ofPred_true, isClosed_univ]

theorem measurableSet_coerciveSet : MeasurableSet (coerciveSet d) := by
  have : coerciveSet d = ⋂ k : ℕ, ⋃ n : ℕ,
      {D : ContMetric d | ∀ z : Rd d, (n : ℝ) ≤ ‖z‖ → (k : ℝ) ≤ D.1 (0, z)} := by
    ext D; simp only [coerciveSet, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
    (isClosed_coercive_level (n : ℝ) (k : ℝ)).measurableSet

theorem measurableSet_properSet : MeasurableSet (properSet d) := by
  rw [properSet_eq_coerciveSet]; exact measurableSet_coerciveSet

/-! ### Length metrics among proper metrics: rational approximate midpoints -/

/-- Strict rational approximate midpoints between the points of the dense sequence. -/
def midSet (d : ℕ) : Set (ContMetric d) :=
  {D | ∀ i j m : ℕ, ∃ k : ℕ,
    D.1 (dseq d i, dseq d k) < D.1 (dseq d i, dseq d j) / 2 + 1 / ((m : ℝ) + 1) ∧
    D.1 (dseq d j, dseq d k) < D.1 (dseq d i, dseq d j) / 2 + 1 / ((m : ℝ) + 1)}

theorem measurableSet_midSet : MeasurableSet (midSet d) := by
  have hm : ∀ p : Rd d × Rd d, Measurable fun D : ContMetric d => D.1 p := fun p =>
    (Continuous.metric_eval continuous_id continuous_const continuous_const).measurable
  have : midSet d = ⋂ i : ℕ, ⋂ j : ℕ, ⋂ m : ℕ, ⋃ k : ℕ,
      ({D : ContMetric d | D.1 (dseq d i, dseq d k) < D.1 (dseq d i, dseq d j) / 2 + 1 / ((m : ℝ) + 1)} ∩
       {D : ContMetric d | D.1 (dseq d j, dseq d k) < D.1 (dseq d i, dseq d j) / 2 + 1 / ((m : ℝ) + 1)}) := by
    ext D; simp only [midSet, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun m =>
    MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_ <;>
  exact measurableSet_lt (hm _) (((hm _).div_const 2).add_const _)

theorem isLength_of_mem_midSet (D : ContMetric d) [ProperSpace D.Space] (hD : D ∈ midSet d) : D.IsLength := by
  refine isLengthSpace_of_hasApproxMidpoints fun x y ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 4)
  obtain ⟨i, hi⟩ := exists_dseq_metric_lt D (D.unpt x) (by positivity : (0 : ℝ) < ε / 4)
  obtain ⟨j, hj⟩ := exists_dseq_metric_lt D (D.unpt y) (by positivity : (0 : ℝ) < ε / 4)
  obtain ⟨k, hk1, hk2⟩ := hD i j m
  refine ⟨D.pt (dseq d k), ?_, ?_⟩
  · show D.1 (D.unpt x, dseq d k) ≤ D.1 (D.unpt x, D.unpt y) / 2 + ε
    have t1 := D.apply_triangle (D.unpt x) (dseq d i) (dseq d k)
    have t2 := D.apply_triangle (dseq d i) (D.unpt x) (dseq d j)
    have t3 := D.apply_triangle (D.unpt x) (D.unpt y) (dseq d j)
    have s1 := D.apply_comm (D.unpt x) (dseq d i)
    have s2 := D.apply_comm (D.unpt y) (dseq d j)
    linarith
  · show D.1 (D.unpt y, dseq d k) ≤ D.1 (D.unpt x, D.unpt y) / 2 + ε
    have t1 := D.apply_triangle (D.unpt y) (dseq d j) (dseq d k)
    have t2 := D.apply_triangle (dseq d i) (D.unpt x) (dseq d j)
    have t3 := D.apply_triangle (D.unpt x) (D.unpt y) (dseq d j)
    have s1 := D.apply_comm (D.unpt x) (dseq d i)
    have s2 := D.apply_comm (D.unpt y) (dseq d j)
    linarith

theorem mem_midSet_of_isLength (D : ContMetric d) (hL : D.IsLength) : D ∈ midSet d := by
  intro i j m
  set ε : ℝ := 1 / ((m : ℝ) + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨z, hz1, hz2⟩ := hasApproxMidpoints_of_isLengthSpace hL (D.pt (dseq d i)) (D.pt (dseq d j))
    (ε / 3) (by positivity)
  obtain ⟨k, hk⟩ := exists_dseq_metric_lt D (D.unpt z) (by positivity : (0 : ℝ) < ε / 3)
  have e1 : ∀ a b : Rd d, dist (D.pt a) (D.pt b) = D.1 (a, b) := fun a b => rfl
  have hz1' : D.1 (dseq d i, D.unpt z) ≤ D.1 (dseq d i, dseq d j) / 2 + ε / 3 := by
    rw [← e1, ← e1]; exact hz1
  have hz2' : D.1 (dseq d j, D.unpt z) ≤ D.1 (dseq d i, dseq d j) / 2 + ε / 3 := by
    rw [← e1, ← e1]; exact hz2
  refine ⟨k, ?_, ?_⟩
  · have t := D.apply_triangle (dseq d i) (D.unpt z) (dseq d k)
    linarith
  · have t := D.apply_triangle (dseq d j) (D.unpt z) (dseq d k)
    linarith

theorem standingSet_eq : standingSet d = properSet d ∩ midSet d := by
  ext D
  constructor
  · rintro ⟨hL, hP⟩
    exact ⟨hP, mem_midSet_of_isLength D hL⟩
  · rintro ⟨hP, hM⟩
    have : ProperSpace D.Space := hP
    exact ⟨isLength_of_mem_midSet D hM, hP⟩

/-- **The standing set is Borel.** -/
theorem measurableSet_standingSet : MeasurableSet (standingSet d) := by
  rw [standingSet_eq]; exact measurableSet_properSet.inter measurableSet_midSet

theorem standingSet_subset_properSet : standingSet d ⊆ properSet d := fun _ h => h.2

/-! ### Indicator calculus for functions that are Borel on a measurable set -/

/-- A real function whose strict superlevel sets are Borel inside the measurable set `S` has a measurable
indicator `S.indicator f`. -/
theorem measurable_indicator_of_superlevel {α : Type*} [MeasurableSpace α] {S : Set α} (hS : MeasurableSet S)
    {f : α → ℝ} (hf : ∀ c : ℝ, MeasurableSet ({q | c < f q} ∩ S)) : Measurable (S.indicator f) := by
  refine measurable_of_Ioi fun c => ?_
  have : S.indicator f ⁻¹' Ioi c = ({q | c < f q} ∩ S) ∪ (Sᶜ ∩ {_q | c < (0 : ℝ)}) := by
    ext q
    by_cases hq : q ∈ S
    · simp [hq]
    · simp [hq]
  rw [this]
  refine (hf c).union (hS.compl.inter ?_)
  by_cases hc : c < 0
  · simp [hc]
  · simp [hc]

/-- Strict sublevel-set form of `measurable_indicator_of_superlevel`. -/
theorem measurable_indicator_of_sublevel {α : Type*} [MeasurableSpace α] {S : Set α} (hS : MeasurableSet S)
    {f : α → ℝ} (hf : ∀ c : ℝ, MeasurableSet ({q | f q < c} ∩ S)) : Measurable (S.indicator f) := by
  refine measurable_of_Iio fun c => ?_
  have : S.indicator f ⁻¹' Iio c = ({q | f q < c} ∩ S) ∪ (Sᶜ ∩ {_q | (0 : ℝ) < c}) := by
    ext q
    by_cases hq : q ∈ S
    · simp [hq]
    · simp [hq]
  rw [this]
  refine (hf c).union (hS.compl.inter ?_)
  by_cases hc : (0 : ℝ) < c
  · simp [hc]
  · simp [hc]

/-- Conversely, a measurable indicator has Borel superlevel sets inside `S`. -/
theorem measurableSet_superlevel_of_indicator {α : Type*} [MeasurableSpace α] {S : Set α} (hS : MeasurableSet S)
    {f : α → ℝ} (hf : Measurable (S.indicator f)) (c : ℝ) : MeasurableSet ({q | c < f q} ∩ S) := by
  have : {q | c < f q} ∩ S = (S.indicator f ⁻¹' Ioi c) ∩ S := by
    ext q
    by_cases hq : q ∈ S
    · simp [hq]
    · simp [hq]
  rw [this]
  exact (hf measurableSet_Ioi).inter hS

end ConformalDimension.Hull
