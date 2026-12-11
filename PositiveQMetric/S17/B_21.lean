import PositiveQMetric.S17.B_Inputs
import Mathlib.Topology.Instances.Rat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SV-17.21: strict finite restoration codes

Lemma 13.26, pp. 75--76, text lines 4015--4044. Costs below are actual
intrinsic costs in the specified open buffers. Endpoint neighborhoods are
open subsets on which the profile is nonpositive; there are no wall or cut
coordinates in this event. This file uses named SV-17.20 inputs only.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S17

variable {S X : Type*} [MeasurableSpace S] [MetricSpace X]

/-- Original time intervals are ordered and nonoverlapping. They lie strictly
inside the path's parameter interval, as do the source's outer gate contacts. -/
def RestorationTimes {n : ℕ} (s t : Fin n → ℝ) : Prop :=
  (∀ i, 0 < s i ∧ s i < t i ∧ t i < 1) ∧
    ∀ i j, i < j → t i ≤ s j

/-- Literal coverage of all original positive visits, including all endpoints
in the complement of the open deleted intervals. -/
def RestorationCoverage {n : ℕ} (f : X → ℝ) (P : C(unitInterval, X))
    (s t : Fin n → ℝ) : Prop :=
  ∀ u : unitInterval, (∀ i, ¬ (s i < (u : ℝ) ∧ (u : ℝ) < t i)) → f (P u) ≤ 0

/-- The open nonpositive endpoint region. Equivalently the endpoint has an
open neighborhood in the connection buffer on which the profile is ≤ 0. -/
def restorationSafe (f : X → ℝ) (U : Set X) : Set X :=
  interior (U ∩ {x | f x ≤ 0})

/-- The safe endpoint test is the literal existence of an open nonpositive
neighborhood inside the specified connection buffer. -/
lemma mem_restorationSafe_iff {f : X → ℝ} {U : Set X} {x : X} :
    x ∈ restorationSafe f U ↔ ∃ O : Set X,
      IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∀ y ∈ O, f y ≤ 0 := by
  constructor
  · intro hx
    exact ⟨restorationSafe f U, isOpen_interior, hx,
      interior_subset.trans inter_subset_left,
      fun y hy => (interior_subset hy).2⟩
  · rintro ⟨O, hO, hx, hOU, hOf⟩
    apply mem_interior_iff_mem_nhds.mpr
    exact mem_of_superset (hO.mem_nhds hx) (fun y hy => ⟨hOU hy, hOf y hy⟩)

/-- One finite deletion ledger, with the original cost in each allowed buffer.
The strict budget is the one used by the corrected blueprint. -/
def RestorationTest {n : ℕ} (E : ExtMetric X) (f : X → ℝ)
    (buffers : ℕ → Set X) (r : ℝ≥0∞) (P : C(unitInterval, X))
    (s t : Fin n → ℝ) (labels : Fin n → ℕ) : Prop :=
  RestorationTimes s t ∧ RestorationCoverage f P s t ∧
    (∀ i, IccExtend zero_le_one P (s i) ∈ restorationSafe f (buffers (labels i)) ∧
      IccExtend zero_le_one P (t i) ∈ restorationSafe f (buffers (labels i))) ∧
    (∑ i, restorationEndpointCost E (buffers (labels i))
      (IccExtend zero_le_one P (s i)) (IccExtend zero_le_one P (t i))) < r

/-- Existence of a strict finite restoration, with real original contact times.
Local admissibility is imposed separately on the ambient code domain. -/
def StrictRestoration (E : ExtMetric X) (f : X → ℝ) (buffers : ℕ → Set X)
    (r : ℝ≥0∞) (P : C(unitInterval, X)) : Prop :=
  ∃ n, ∃ s t : Fin n → ℝ, ∃ labels : Fin n → ℕ,
    RestorationTest E f buffers r P s t labels

/-- The countable rational interval test, with unchanged literal coverage. -/
def RationalStrictRestoration (E : ExtMetric X) (f : X → ℝ) (buffers : ℕ → Set X)
    (r : ℝ≥0∞) (P : C(unitInterval, X)) : Prop :=
  ∃ n, ∃ s t : Fin n → ℚ, ∃ labels : Fin n → ℕ,
    RestorationTest E f buffers r P (fun i => (s i : ℝ)) (fun i => (t i : ℝ)) labels

/-- For a fixed rational list coverage is a closed condition. This proof also
works for any fixed real list, including the empty deletion list. -/
theorem isClosed_restorationCoverage {n : ℕ} {f : X → ℝ} (hf : Continuous f)
    (s t : Fin n → ℝ) :
    IsClosed {P : C(unitInterval, X) | RestorationCoverage f P s t} := by
  simp only [RestorationCoverage, ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_le (hf.comp (continuous_eval_const u)) continuous_const

/-- Rational times can approach any real time strictly from the right. -/
lemma exists_rational_times_from_right (a : ℝ) :
    ∃ q : ℕ → ℚ, (∀ k, a < (q k : ℝ)) ∧
      Tendsto (fun k => (q k : ℝ)) atTop (𝓝 a) := by
  have hp (k : ℕ) : a < a + 1 / (k + 1 : ℝ) :=
    lt_add_of_pos_right a (by positivity)
  choose q hqa haq using fun k => exists_rat_btwn (hp k)
  refine ⟨q, hqa, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) atTop (𝓝 0))))
    (fun k => (hqa k).le) (fun k => (haq k).le)

/-- Rational times can approach any real time strictly from the left. -/
lemma exists_rational_times_from_left (a : ℝ) :
    ∃ q : ℕ → ℚ, (∀ k, (q k : ℝ) < a) ∧
      Tendsto (fun k => (q k : ℝ)) atTop (𝓝 a) := by
  obtain ⟨q, hq, hlim⟩ := exists_rational_times_from_right (-a)
  refine ⟨fun k => -q k, fun k => ?_, ?_⟩
  · simpa only [Rat.cast_neg, neg_lt] using hq k
  · simpa only [Rat.cast_neg, neg_neg] using hlim.neg

/-- A nonpositive open endpoint neighborhood controls the whole short segment
between the old and new time, not just its new endpoint. -/
lemma eventually_safe_endpoint_segments (f : X → ℝ) (P : C(unitInterval, X))
    (U : Set X) {a : ℝ} (ha : IccExtend zero_le_one P a ∈ restorationSafe f U)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 a)) :
    ∀ᶠ k in atTop, ∀ u ∈ uIcc a (q k),
      IccExtend zero_le_one P u ∈ restorationSafe f U := by
  have hn : (IccExtend zero_le_one P) ⁻¹' restorationSafe f U ∈ 𝓝 a :=
    (isOpen_interior.preimage P.continuous.Icc_extend').mem_nhds ha
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [hq (Metric.ball_mem_nhds a hε)] with k hk u hu
  apply hball
  have hq' := abs_lt.mp (show |q k - a| < ε by simpa [Real.dist_eq] using hk)
  rw [mem_uIcc] at hu
  rcases hu with hu | hu
  · have : |u - a| < ε := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa [Metric.mem_ball, Real.dist_eq] using this
  · have : |u - a| < ε := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa [Metric.mem_ball, Real.dist_eq] using this

/-- Shrinking deleted intervals only discards nonpositive endpoint pieces, so
it preserves literal coverage of every original positive visit. -/
lemma restorationCoverage_shrink {n : ℕ} {f : X → ℝ} {P : C(unitInterval, X)}
    {s t s' t' : Fin n → ℝ} (hcov : RestorationCoverage f P s t)
    (hsafe : ∀ i u, u ∈ Icc (s i) (s' i) →
      f (IccExtend zero_le_one P u) ≤ 0)
    (htsafe : ∀ i u, u ∈ Icc (t' i) (t i) →
      f (IccExtend zero_le_one P u) ≤ 0) :
    RestorationCoverage f P s' t' := by
  intro u hu
  by_contra h
  have hpos : 0 < f (P u) := lt_of_not_ge h
  have hex : ∃ i, s i < (u : ℝ) ∧ (u : ℝ) < t i := by
    by_contra hn
    exact (not_le_of_gt hpos) (hcov u (not_exists.mp hn))
  obtain ⟨i, hi⟩ := hex
  have hu' := hu i
  by_cases hs' : (u : ℝ) ≤ s' i
  · have := hsafe i u ⟨hi.1.le, hs'⟩
    rw [IccExtend_of_mem _ _ u.2] at this
    exact (not_le_of_gt hpos) this
  · have ht' : t' i ≤ (u : ℝ) := by
      by_contra hn
      exact hu' ⟨lt_of_not_ge hs', lt_of_not_ge hn⟩
    have := htsafe i u ⟨ht', hi.2.le⟩
    rw [IccExtend_of_mem _ _ u.2] at this
    exact (not_le_of_gt hpos) this

omit [MeasurableSpace S] in
/-- SV-17.21 rationalization. Move left endpoints from the right and right
endpoints from the left, entirely within nonpositive endpoint neighborhoods.
Thus touching intervals and retained-original-piece boundaries cause no extra
condition. Only the earlier local endpoint-continuity conclusion is used. -/
theorem strictRestoration_iff_rational
    {E : S → ExtMetric X} {buffers : ℕ → Set X}
    {admissible : Set (S × C(unitInterval, X))}
    (hcont : LocalEndpointContinuityInput E buffers admissible)
    {z : S × C(unitInterval, X)} (hz : z ∈ admissible)
    {f : X → ℝ} {r : ℝ≥0∞} :
    StrictRestoration (E z.1) f buffers r z.2 ↔
      RationalStrictRestoration (E z.1) f buffers r z.2 := by
  constructor
  · rintro ⟨n, s, t, labels, htimes, hcov, hsafe, hcost⟩
    choose qs hqs hslim using fun i : Fin n => exists_rational_times_from_right (s i)
    choose qt hqt htlim using fun i : Fin n => exists_rational_times_from_left (t i)
    have hsum : Tendsto (fun k => ∑ i, restorationEndpointCost (E z.1)
        (buffers (labels i)) (IccExtend zero_le_one z.2 (qs i k : ℝ))
        (IccExtend zero_le_one z.2 (qt i k : ℝ))) atTop
        (𝓝 (∑ i, restorationEndpointCost (E z.1) (buffers (labels i))
          (IccExtend zero_le_one z.2 (s i)) (IccExtend zero_le_one z.2 (t i)))) := by
      apply tendsto_finsetSum
      intro i _
      have hi := hcont z hz (labels i) (s i) (t i)
        ⟨(htimes.1 i).1, (htimes.1 i).2.1.trans (htimes.1 i).2.2⟩
        ⟨(htimes.1 i).1.trans (htimes.1 i).2.1, (htimes.1 i).2.2⟩
        (interior_subset (hsafe i).1).1 (interior_subset (hsafe i).2).1
      have hpair : Tendsto (fun k => ((qs i k : ℝ), (qt i k : ℝ))) atTop
          (𝓝 (s i, t i)) := (hslim i).prodMk_nhds (htlim i)
      simpa only [Function.comp_def] using hi.tendsto.comp hpair
    have hsmall : ∀ᶠ k in atTop,
        (∑ i, restorationEndpointCost (E z.1) (buffers (labels i))
          (IccExtend zero_le_one z.2 (qs i k : ℝ))
          (IccExtend zero_le_one z.2 (qt i k : ℝ))) < r :=
      hsum.eventually (gt_mem_nhds hcost)
    have hordered : ∀ᶠ k in atTop, ∀ i, (qs i k : ℝ) < (qt i k : ℝ) :=
      eventually_all.mpr fun i =>
        ((hslim i).eventually_lt (htlim i) (htimes.1 i).2.1)
    have hleft : ∀ᶠ k in atTop, ∀ i u,
        u ∈ uIcc (s i) (qs i k : ℝ) →
          IccExtend zero_le_one z.2 u ∈ restorationSafe f (buffers (labels i)) :=
      eventually_all.mpr fun i =>
        eventually_safe_endpoint_segments f z.2 _ (hsafe i).1 (hslim i)
    have hright : ∀ᶠ k in atTop, ∀ i u,
        u ∈ uIcc (t i) (qt i k : ℝ) →
          IccExtend zero_le_one z.2 u ∈ restorationSafe f (buffers (labels i)) :=
      eventually_all.mpr fun i =>
        eventually_safe_endpoint_segments f z.2 _ (hsafe i).2 (htlim i)
    obtain ⟨k, hkcost, hkorder, hkleft, hkright⟩ :=
      (hsmall.and (hordered.and (hleft.and hright))).exists
    refine ⟨n, fun i => qs i k, fun i => qt i k, labels, ?_, ?_, ?_, hkcost⟩
    · constructor
      · intro i
        exact ⟨(htimes.1 i).1.trans (hqs i k), hkorder i,
          (hqt i k).trans (htimes.1 i).2.2⟩
      · intro i j hij
        exact (hqt i k).le.trans ((htimes.2 i j hij).trans (hqs j k).le)
    · apply restorationCoverage_shrink hcov
      · intro i u hu
        exact (interior_subset (hkleft i u (Icc_subset_uIcc hu))).2
      · intro i u hu
        exact (interior_subset (hkright i u
          (by rw [uIcc_comm]; exact Icc_subset_uIcc hu))).2
    · intro i
      exact ⟨hkleft i _ (right_mem_uIcc), hkright i _ (right_mem_uIcc)⟩
  · rintro ⟨n, s, t, labels, ht⟩
    exact ⟨n, fun i => (s i : ℝ), fun i => (t i : ℝ), labels, ht⟩

section Borel

variable [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace C(unitInterval, X)] [BorelSpace C(unitInterval, X)]

omit [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace C(unitInterval, X)] [BorelSpace C(unitInterval, X)] in
/-- Fixed-time evaluation of a curve's canonical extension is continuous. -/
lemma continuous_restoration_eval (a : ℝ) :
    Continuous (fun P : C(unitInterval, X) => IccExtend zero_le_one P a) :=
  continuous_eval_const (projIcc 0 1 zero_le_one a)

/-- One fixed finite list has a Borel coverage, endpoint and strict-cost test. -/
theorem measurableSet_restorationTest {n : ℕ} (E : S → ExtMetric X)
    {f : X → ℝ} (hf : Continuous f) (buffers : ℕ → Set X)
    (heval : LocalIntrinsicEvaluationInput E buffers) (r : ℝ≥0∞)
    (s t : Fin n → ℝ) (labels : Fin n → ℕ) :
    MeasurableSet {z : S × C(unitInterval, X) |
      RestorationTest (E z.1) f buffers r z.2 s t labels} := by
  have htimes : MeasurableSet {z : S × C(unitInterval, X) | RestorationTimes s t} := by
    by_cases h : RestorationTimes s t <;> simp [h]
  have hcov : MeasurableSet {z : S × C(unitInterval, X) |
      RestorationCoverage f z.2 s t} :=
    (isClosed_restorationCoverage hf s t).measurableSet.preimage measurable_snd
  have hsafe : MeasurableSet {z : S × C(unitInterval, X) |
      ∀ i, IccExtend zero_le_one z.2 (s i) ∈ restorationSafe f (buffers (labels i)) ∧
        IccExtend zero_le_one z.2 (t i) ∈ restorationSafe f (buffers (labels i))} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact ((isOpen_interior.preimage (continuous_restoration_eval (s i))).measurableSet.preimage
      measurable_snd).inter
      ((isOpen_interior.preimage (continuous_restoration_eval (t i))).measurableSet.preimage
        measurable_snd)
  have hcost (i : Fin n) : Measurable (fun z : S × C(unitInterval, X) =>
      restorationEndpointCost (E z.1) (buffers (labels i))
        (IccExtend zero_le_one z.2 (s i)) (IccExtend zero_le_one z.2 (t i))) :=
    (heval (labels i)).comp (measurable_fst.prodMk
      (((continuous_restoration_eval (s i)).measurable.comp measurable_snd).prodMk
        ((continuous_restoration_eval (t i)).measurable.comp measurable_snd)))
  exact htimes.inter (hcov.inter (hsafe.inter
    (measurableSet_lt (Finset.measurable_sum _ fun i _ => hcost i) measurable_const)))

/-- The rational interval event is Borel before any outer universal path
quantifier. All finite lengths, time lists and buffer labels form countable
unions. The empty list is included. -/
theorem measurableSet_rationalStrictRestoration (E : S → ExtMetric X)
    {f : X → ℝ} (hf : Continuous f) (buffers : ℕ → Set X)
    (heval : LocalIntrinsicEvaluationInput E buffers) (r : ℝ≥0∞) :
    MeasurableSet {z : S × C(unitInterval, X) |
      RationalStrictRestoration (E z.1) f buffers r z.2} := by
  simp only [RationalStrictRestoration, ofPred_exists]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun s =>
    MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun labels =>
      measurableSet_restorationTest E hf buffers heval r _ _ labels

/-- SV-17.21 on its required locally admissible domain. The real-time
existential is proved equivalent to the countable rational code; it is not
defined by a measurable substitute. -/
theorem measurableSet_strictRestoration (E : S → ExtMetric X)
    {f : X → ℝ} (hf : Continuous f) (buffers : ℕ → Set X)
    (heval : LocalIntrinsicEvaluationInput E buffers)
    {admissible : Set (S × C(unitInterval, X))}
    (hadm : LocalAdmissibilityBorelInput admissible)
    (hcont : LocalEndpointContinuityInput E buffers admissible) (r : ℝ≥0∞) :
    MeasurableSet {z : S × C(unitInterval, X) | z ∈ admissible ∧
      StrictRestoration (E z.1) f buffers r z.2} := by
  convert hadm.inter (measurableSet_rationalStrictRestoration E hf buffers heval r) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff]
  exact and_congr_right fun hz => strictRestoration_iff_rational hcont hz

end Borel

/-- Finitely many independent infima have actual competitors below any strict
budget. Empty competitor types and the empty finite ledger are both included. -/
theorem exists_finite_choices_of_sum_iInf_lt {n : ℕ} (A : Fin n → Type*)
    (cost : (i : Fin n) → A i → ℝ≥0∞) {r : ℝ≥0∞}
    (h : (∑ i, ⨅ a, cost i a) < r) :
    ∃ a : (i : Fin n) → A i, (∑ i, cost i (a i)) < r := by
  induction n generalizing r with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, by simpa using h⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨r₀, hr₀, r₁, hr₁, hsum⟩ := ENNReal.exists_add_lt_of_add_lt h
    obtain ⟨a₀, ha₀⟩ := iInf_lt_iff.mp hr₀
    obtain ⟨a₁, ha₁⟩ := ih (fun i => A i.succ) (fun i => cost i.succ) hr₁
    refine ⟨Fin.cons a₀ a₁, ?_⟩
    rw [Fin.sum_univ_succ]
    exact (add_le_add ha₀.le ha₁.le).trans_lt hsum

omit [MetricSpace X] in
/-- Strict endpoint-infimum budgets are equivalent to actual finite lists of
metric-continuous restoration paths in the specified buffers. No minimizing
path or attainment assumption is used. -/
theorem sum_restorationEndpointCost_lt_iff {n : ℕ} (E : ExtMetric X)
    (U : Fin n → Set X) (x y : Fin n → X) (r : ℝ≥0∞) :
    (∑ i, restorationEndpointCost E (U i) (x i) (y i)) < r ↔
      ∃ γ : (i : Fin n) → {γ : Path (E.pt (x i)) (E.pt (y i)) //
        ∀ t, γ t ∈ E.pt '' U i},
        (∑ i, LQGMetric.MetricGeometry.pathLength (γ i).1) < r := by
  constructor
  · exact exists_finite_choices_of_sum_iInf_lt _ _
  · rintro ⟨γ, hγ⟩
    apply lt_of_le_of_lt _ hγ
    exact Finset.sum_le_sum fun i _ => iInf_le _ (γ i)

omit [MetricSpace X] in
/-- On endpoints in a buffer the cost is definitionally the shared actual
internal metric, rather than the restriction of the two-point distance. -/
@[simp] theorem restorationEndpointCost_eq_internal (E : ExtMetric X) (U : Set X)
    (x y : U) : restorationEndpointCost E U x y = E.internal U (x, y) := rfl

end PositiveQMetric.S17


/-!
# SV-17.21: finite hybrid codes and strict restoration

Lemma 13.26, p. 76, text lines 4035--4044. A code records the original
curve, its retained parameter intervals, and the inserted curves. It also
records the assembled continuous curve, with literal closed equalities on
every original and inserted slot. Thus no existential quantifier over a
gluing curve or a restoration path is hidden in the Borel test.

The assembled clock gives an equivalent rational-time test. Endpoint buffers
miss every inserted image, so rationalization inside the endpoint's open
buffer stays on an original piece. An inserted block is kept or swallowed
whole. Fixed region lists are parameters; their countably many rational
choices and the number of insertions can subsequently be summed as code sorts.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S17

/-- Finite products of the source's continuous path and real time coordinates.
The first two entries are the assembled curve and the original curve. -/
abbrev FiniteHybridCode (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(unitInterval, X) × C(unitInterval, X) ×
    (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin n → C(unitInterval, X))

abbrev hybridAssembled {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : FiniteHybridCode X n) := c.1
abbrev hybridOriginal {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : FiniteHybridCode X n) := c.2.1
abbrev hybridStart {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : FiniteHybridCode X n) := c.2.2.1
abbrev hybridStop {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : FiniteHybridCode X n) := c.2.2.2.1
abbrev hybridInserted {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : FiniteHybridCode X n) := c.2.2.2.2

/-- Finite hybrid code products are standard Borel whenever the curve space
is. For `Rd d`, the latter is supplied by `polishSpace_continuousMap`. -/
theorem standardBorel_finiteHybridCode {X : Type*} [TopologicalSpace X]
    [MeasurableSpace C(unitInterval, X)] [StandardBorelSpace C(unitInterval, X)] (n : ℕ) :
    StandardBorelSpace (FiniteHybridCode X n) := by infer_instance

/-- Countably many finite product code sorts form one standard-Borel carrier,
ready for the single universal projection in the existing step 22 module. -/
theorem standardBorel_allFiniteHybridCodes {X : Type*} [TopologicalSpace X]
    [MeasurableSpace C(unitInterval, X)] [StandardBorelSpace C(unitInterval, X)] :
    StandardBorelSpace (Σ n : ℕ, FiniteHybridCode X n) := by
  let (n : ℕ) : StandardBorelSpace (FiniteHybridCode X n) :=
    standardBorel_finiteHybridCode n
  let upgrade (n : ℕ) := upgradeStandardBorel (FiniteHybridCode X n)
  let (n : ℕ) : TopologicalSpace (FiniteHybridCode X n) := (upgrade n).toTopologicalSpace
  let (n : ℕ) : BorelSpace (FiniteHybridCode X n) := (upgrade n).toBorelSpace
  let (n : ℕ) : PolishSpace (FiniteHybridCode X n) := (upgrade n).toPolishSpace
  let Z := Σ n : ℕ, FiniteHybridCode X n
  have hle : borel Z ≤ (inferInstance : MeasurableSpace Z) := by
    apply MeasurableSpace.generateFrom_le
    intro A hA
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact (isOpen_sigma_iff.mp hA n).measurableSet
  have hge : (inferInstance : MeasurableSpace Z) ≤ borel Z := by
    intro A hA
    have hsec := MeasurableSpace.measurableSet_iInf.mp hA
    let : MeasurableSpace Z := borel Z
    let : BorelSpace Z := ⟨rfl⟩
    have hmk (n : ℕ) : MeasurableEmbedding (Sigma.mk n : FiniteHybridCode X n → Z) := by
      have ho : Topology.IsOpenEmbedding (Sigma.mk n : FiniteHybridCode X n → Z) :=
        Topology.IsOpenEmbedding.sigmaMk
      exact ho.measurableEmbedding
    have hAeq : A = ⋃ n, Sigma.mk n '' (Sigma.mk n ⁻¹' A) := by
      ext z
      constructor
      · intro hz
        exact mem_iUnion.mpr ⟨z.1, ⟨z.2, hz, rfl⟩⟩
      · intro hz
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        obtain ⟨y, hy, rfl⟩ := hi
        exact hy
    rw [hAeq]
    exact MeasurableSet.iUnion fun n => (hmk n).measurableSet_image.mpr (hsec n)
  let : BorelSpace Z := ⟨le_antisymm hge hle⟩
  change StandardBorelSpace Z
  infer_instance

/-- Ordered retained intervals, endpoint incidences, and the exact assembly
equalities. Original and inserted slots have equal width `1/(2n+1)`. -/
def HybridIncidences {X : Type*} [TopologicalSpace X] {n : ℕ}
    (c : FiniteHybridCode X n) : Prop :=
  (∀ i, 0 ≤ hybridStart c i ∧ hybridStart c i ≤ hybridStop c i ∧
    hybridStop c i ≤ 1) ∧
  hybridStart c 0 = 0 ∧ hybridStop c (Fin.last n) = 1 ∧
  (∀ i : Fin n, hybridStop c i.castSucc ≤ hybridStart c i.succ) ∧
  (∀ i : Fin n,
    hybridInserted c i 0 = IccExtend zero_le_one (hybridOriginal c) (hybridStop c i.castSucc) ∧
    hybridInserted c i 1 = IccExtend zero_le_one (hybridOriginal c) (hybridStart c i.succ)) ∧
  (∀ (i : Fin (n + 1)) (u : unitInterval),
    IccExtend zero_le_one (hybridAssembled c) ((2 * (i : ℝ) + u) / (2 * n + 1 : ℝ)) =
      IccExtend zero_le_one (hybridOriginal c)
        (hybridStart c i + (u : ℝ) * (hybridStop c i - hybridStart c i))) ∧
  (∀ (i : Fin n) (u : unitInterval),
    IccExtend zero_le_one (hybridAssembled c) ((2 * (i : ℝ) + 1 + u) / (2 * n + 1 : ℝ)) =
      hybridInserted c i u)

/-- The inserted images are confined to the specified other working regions. -/
def HybridConfined {X : Type*} [TopologicalSpace X] {n : ℕ}
    (other : Fin n → Set X) (c : FiniteHybridCode X n) : Prop :=
  ∀ i, MapsTo (hybridInserted c i) univ (other i)

section Topology
variable {X : Type*} [MetricSpace X] {n : ℕ}

lemma continuous_hybrid_extended_eval :
    Continuous (fun p : C(unitInterval, X) × ℝ => IccExtend zero_le_one p.1 p.2) :=
  continuous_fst.eval (continuous_projIcc.comp continuous_snd)

/-- All time, incidence and assembly constraints are closed in the actual
finite product of curve spaces and time coordinates. -/
theorem isClosed_hybridIncidences :
    IsClosed {c : FiniteHybridCode X n | HybridIncidences c} := by
  have heval {P : FiniteHybridCode X n → C(unitInterval, X)}
      {t : FiniteHybridCode X n → ℝ} (hP : Continuous P) (ht : Continuous t) :
      Continuous (fun y => IccExtend zero_le_one (P y) (t y)) :=
    continuous_hybrid_extended_eval.comp (hP.prodMk ht)
  unfold HybridIncidences
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => ?_) ?_
  · exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) continuous_const))
  · refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
    refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_iInter fun i => ?_) ?_
    · refine IsClosed.inter ?_ ?_
      · apply isClosed_eq
        · fun_prop
        · apply heval <;> fun_prop
      · apply isClosed_eq
        · fun_prop
        · apply heval <;> fun_prop
    · refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun u => ?_) ?_
      · apply isClosed_eq
        · apply heval <;> fun_prop
        · apply heval <;> fun_prop
      · apply isClosed_iInter
        intro i
        apply isClosed_iInter
        intro u
        apply isClosed_eq
        · apply heval <;> fun_prop
        · fun_prop

/-- Compact inserted images in fixed open regions are Borel constraints. -/
theorem isOpen_hybridConfined {other : Fin n → Set X} (hother : ∀ i, IsOpen (other i)) :
    IsOpen {c : FiniteHybridCode X n | HybridConfined other c} := by
  unfold HybridConfined
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (hother i)).preimage
    (show Continuous (fun c : FiniteHybridCode X n => hybridInserted c i) by fun_prop)

end Topology

section Measurability
variable {S X : Type*} [MeasurableSpace S] [MetricSpace X]
  [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace C(unitInterval, X)] [BorelSpace C(unitInterval, X)]
  {n : ℕ}

/-- The strict hybrid restoration event has the same actual intrinsic costs
and coverage as ordinary restoration, on the literally assembled path. -/
def HybridStrictRestoration (E : S → ExtMetric X) (f : X → ℝ)
    (buffers : ℕ → Set X) (other : Fin n → Set X)
    (admissible : Set (S × C(unitInterval, X))) (r : ℝ≥0∞)
    (z : S × FiniteHybridCode X n) : Prop :=
  HybridIncidences z.2 ∧ HybridConfined other z.2 ∧
    (z.1, hybridAssembled z.2) ∈ admissible ∧
    StrictRestoration (E z.1) f buffers r (hybridAssembled z.2)

/-- SV-17.21: Borel finite hybrid restoration on the explicit product carrier.
There is no extra existential over insertion curves, restoration routes, or
already universally quantified contracts in this per-code event. -/
theorem measurableSet_hybridRestoration (E : S → ExtMetric X)
    {f : X → ℝ} (hf : Continuous f) (buffers : ℕ → Set X)
    (heval : LocalIntrinsicEvaluationInput E buffers)
    {admissible : Set (S × C(unitInterval, X))}
    (hadm : LocalAdmissibilityBorelInput admissible)
    (hcont : LocalEndpointContinuityInput E buffers admissible)
    {other : Fin n → Set X} (hother : ∀ i, IsOpen (other i)) (r : ℝ≥0∞) :
    MeasurableSet {z : S × FiniteHybridCode X n |
      HybridStrictRestoration E f buffers other admissible r z} := by
  exact (isClosed_hybridIncidences.measurableSet.preimage measurable_snd).inter
    (((isOpen_hybridConfined hother).measurableSet.preimage measurable_snd).inter
      ((measurableSet_strictRestoration E hf buffers heval hadm hcont r).preimage
        (measurable_fst.prodMk measurable_snd.fst)))

end Measurability

/-- A restoration endpoint in its target buffer cannot belong to an inserted
image in a disjoint working region. This applies to rationalized endpoints too. -/
theorem safe_endpoint_not_inserted {X : Type*} [MetricSpace X]
    {f : X → ℝ} {U O : Set X} (hdis : Disjoint U O) {x : X}
    (hx : x ∈ restorationSafe f U) {γ : unitInterval → X}
    (hγ : MapsTo γ univ O) : x ∉ range γ := by
  rintro ⟨u, hu⟩
  exact Set.disjoint_left.mp hdis (interior_subset hx).1 (hu ▸ hγ (mem_univ u))

/-- If deletion endpoints avoid a whole inserted time block, that block is
disjoint from the deletion or swallowed whole. No metric length estimate is
applied to the inserted block. -/
theorem insertedBlock_whole_or_disjoint {a b s t : ℝ} (_hab : a ≤ b) (_hst : s < t)
    (hs : s ∉ Icc a b) (ht : t ∉ Icc a b) :
    t < a ∨ b < s ∨ (s < a ∧ b < t) := by
  simp only [mem_Icc, not_and_or, not_le] at hs ht
  rcases hs with hs | hs
  · rcases ht with ht | ht
    · exact Or.inl ht
    · exact Or.inr (Or.inr ⟨hs, ht⟩)
  · exact Or.inr (Or.inl hs)

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.strictRestoration_iff_rational
#print axioms PositiveQMetric.S17.measurableSet_restorationTest
#print axioms PositiveQMetric.S17.measurableSet_strictRestoration
#print axioms PositiveQMetric.S17.sum_restorationEndpointCost_lt_iff
#print axioms PositiveQMetric.S17.standardBorel_allFiniteHybridCodes
#print axioms PositiveQMetric.S17.isClosed_hybridIncidences
#print axioms PositiveQMetric.S17.measurableSet_hybridRestoration
#print axioms PositiveQMetric.S17.safe_endpoint_not_inserted
#print axioms PositiveQMetric.S17.insertedBlock_whole_or_disjoint
