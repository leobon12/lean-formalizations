import PositiveQMetric.S17.PathTests
import PositiveQMetric.S17.B_Inputs

/-!
# Local path tests and the restoration measurability interface

SV-17.20–21; Lemma 13.26, paper pp. 75–76, text lines 4009–4053.
Local rectifiability is tested on actual compact subintervals contained in the
fixed data buffer. Its countable rational formulation is proved equivalent;
there is no metric test on omitted exterior portions of the curve code.
-/

noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric.S17

/-- Literal local rectifiability in the data buffer, with no condition on
portions of the curve outside that buffer. -/
def LocalRectifiableIn {X : Type*} (D : ExtMetric X) (B : Set X) (P : ℝ → X) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) B → D.len P a b < ∞

/-- Countable rational tests for local rectifiability. -/
def RationalLocalRectifiableIn {X : Type*} (D : ExtMetric X) (B : Set X)
    (P : ℝ → X) : Prop :=
  ∀ q r : ℚ, 0 ≤ (q : ℝ) → q ≤ r → (r : ℝ) ≤ 1 →
    MapsTo P (Icc (q : ℝ) r) B → D.len P q r < ∞

/-- A rational left endpoint can be chosen while retaining the whole short
extension in an open endpoint buffer. The endpoint 0 is included literally. -/
lemma exists_rat_left_segment {X : Type*} [TopologicalSpace X] {P : ℝ → X}
    (hP : Continuous P) {B : Set X} (hB : IsOpen B) {a : ℝ}
    (ha : 0 ≤ a) (hPa : P a ∈ B) :
    ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ a ∧ MapsTo P (Icc (q : ℝ) a) B := by
  by_cases ha0 : a = 0
  · subst a
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    intro u hu
    have hu0 : u = 0 := by
      simpa using hu
    simpa only [hu0] using hPa
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hB.preimage hP).mem_nhds hPa)
  have hmax : max 0 (a - δ) < a := max_lt_iff.mpr ⟨ha', by linarith⟩
  obtain ⟨q, hq0, hqa⟩ := exists_rat_btwn hmax
  refine ⟨q, (le_max_left _ _).trans hq0.le, hqa.le, ?_⟩
  intro u hu
  apply hball
  rw [Metric.mem_ball, Real.dist_eq]
  apply abs_lt.mpr
  constructor
  · have := (le_max_right 0 (a - δ)).trans_lt hq0
    linarith [hu.1]
  · linarith [hu.2]

/-- The right-endpoint version, including the endpoint 1. -/
lemma exists_rat_right_segment {X : Type*} [TopologicalSpace X] {P : ℝ → X}
    (hP : Continuous P) {B : Set X} (hB : IsOpen B) {b : ℝ}
    (hb : b ≤ 1) (hPb : P b ∈ B) :
    ∃ r : ℚ, b ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧ MapsTo P (Icc b (r : ℝ)) B := by
  by_cases hb1 : b = 1
  · subst b
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    intro u hu
    have hu1 : u = 1 := by
      simpa using hu
    simpa only [hu1] using hPb
  have hb' : b < 1 := lt_of_le_of_ne hb hb1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hB.preimage hP).mem_nhds hPb)
  have hmin : b < min 1 (b + δ) := lt_min hb' (by linarith)
  obtain ⟨r, hbr, hr1⟩ := exists_rat_btwn hmin
  refine ⟨r, hbr.le, hr1.le.trans (min_le_left _ _), ?_⟩
  intro u hu
  apply hball
  rw [Metric.mem_ball, Real.dist_eq]
  apply abs_lt.mpr
  constructor
  · linarith [hu.1]
  · have := hr1.trans_le (min_le_right 1 (b + δ))
    linarith [hu.2]

/-- Enlarge a compact interval to rational endpoints in the same open data
buffer. This is a source-level confinement statement, without any cost premise. -/
lemma exists_rational_enclosing_interval {X : Type*} [TopologicalSpace X]
    {P : ℝ → X} (hP : Continuous P) {B : Set X} (hB : IsOpen B)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hPB : MapsTo P (Icc a b) B) :
    ∃ q r : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ a ∧ b ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
      MapsTo P (Icc (q : ℝ) r) B := by
  obtain ⟨q, hq0, hqa, hqB⟩ := exists_rat_left_segment hP hB ha
    (hPB (left_mem_Icc.mpr hab))
  obtain ⟨r, hbr, hr1, hrB⟩ := exists_rat_right_segment hP hB hb
    (hPB (right_mem_Icc.mpr hab))
  refine ⟨q, r, hq0, hqa, hbr, hr1, ?_⟩
  intro u hu
  by_cases hua : u ≤ a
  · exact hqB ⟨hu.1, hua⟩
  by_cases hub : u ≤ b
  · exact hPB ⟨(lt_of_not_ge hua).le, hub⟩
  · exact hrB ⟨(lt_of_not_ge hub).le, hu.2⟩

/-- The literal local condition is equivalent to its countable rational tests.
Every real compact interval is dominated by a rational enclosing interval. -/
theorem localRectifiableIn_iff_rational {X : Type*} [TopologicalSpace X]
    (D : ExtMetric X) {B : Set X} (hB : IsOpen B) (P : ℝ → X) (hP : Continuous P) :
    LocalRectifiableIn D B P ↔ RationalLocalRectifiableIn D B P := by
  constructor
  · intro h q r hq hqr hr
    exact h q r hq (by exact_mod_cast hqr) hr
  · intro h a b ha hab hb hPB
    obtain ⟨q, r, hq0, hqa, hbr, hr1, hqrB⟩ :=
      exists_rational_enclosing_interval hP hB ha hab hb hPB
    have hqr : q ≤ r := by exact_mod_cast hqa.trans (hab.trans hbr)
    exact (eVariationOn.mono (D.pt ∘ P) (Icc_subset_Icc hqa hbr)).trans_lt
      (h q r hq0 hqr hr1 hqrB)

section Borel
variable {S X : Type*} [MeasurableSpace S] [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Local rectifiability on the actual epigraph metric-data carrier is Borel,
without any global finiteness test on exterior parts of the path. -/
theorem measurableSet_localRectifiableIn (D : S → LSCMetric X) (hD : Measurable D)
    {B : Set X} (hB : IsOpen B) :
    MeasurableSet {z : S × C(unitInterval, X) |
      LocalRectifiableIn (D z.1).toExtMetric B (IccExtend zero_le_one z.2)} := by
  have hrat : MeasurableSet {z : S × C(unitInterval, X) |
      RationalLocalRectifiableIn (D z.1).toExtMetric B (IccExtend zero_le_one z.2)} := by
    unfold RationalLocalRectifiableIn
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro q
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro r
    have hdata : Measurable (fun z : S × C(unitInterval, X) => (D z.1, z.2)) :=
      (hD.comp measurable_fst).prodMk measurable_snd
    have hlen : Measurable (fun z : S × C(unitInterval, X) =>
        (D z.1).toExtMetric.len (IccExtend zero_le_one z.2) q r) := by
      change Measurable ((fun z : LSCMetric X × C(unitInterval, X) =>
        z.1.toExtMetric.len (IccExtend zero_le_one z.2) q r) ∘
        (fun z : S × C(unitInterval, X) => (D z.1, z.2)))
      exact (measurable_pathLength q r).comp hdata
    exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp
      ((MeasurableSet.const _).imp
        (((isOpen_pathImageIn hB q r).measurableSet.preimage measurable_snd).imp
          (measurableSet_lt hlen measurable_const))))
  convert hrat using 1
  ext z
  exact localRectifiableIn_iff_rational (D z.1).toExtMetric hB _ z.2.continuous.Icc_extend'

end Borel

/-- The actual unweighted intrinsic endpoint cost is the unit-weight member of
our shared weighted metric API, including endpoints outside the buffer. -/
theorem weightedDistOn_one_eq_restorationEndpointCost {X : Type*} (D : ExtMetric X)
    (U : Set X) (x y : X) :
    D.weightedDistOn (fun _ => 1) U (x, y) = restorationEndpointCost D U x y := by
  unfold ExtMetric.weightedDistOn weylDistOn restorationEndpointCost
  rw [← internalWith_edist]
  unfold internalWith
  refine iInf_congr fun P => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => ?_
  rw [curveLengthWith_edist]
  exact le_antisymm
    (by simpa only [Function.comp_def, ENNReal.ofReal_one, one_mul] using (weightedLength_le_ofReal_mul_curveLength (X := D.Space)
      (w := fun _ => 1) (P := P) (a := 0) (b := 1) (M := (1 : ℝ)) (fun _ _ => le_rfl)))
    (by simpa only [Function.comp_def, ENNReal.ofReal_one, one_mul] using (ofReal_mul_curveLength_le_weightedLength (X := D.Space)
      (w := fun _ => 1) (P := P) (a := 0) (b := 1) (m := (1 : ℝ)) zero_le_one (fun _ _ => le_rfl)))

/-- This discharges the earlier-step intrinsic Borel interface using exactly
the source's named intrinsic-evaluation input, with no assumed restoration set. -/
theorem localIntrinsicEvaluation_of_weighted {S X : Type*} [MeasurableSpace S]
    [TopologicalSpace X] [MeasurableSpace X] (E : S → LSCMetric X)
    (buffers : ℕ → Set X)
    (hE : ∀ k, WeightedInternalEvaluationInput E (fun _ => 1) (buffers k)) :
    LocalIntrinsicEvaluationInput (fun s => (E s).toExtMetric) buffers := by
  intro k
  have hh := hE k
  unfold WeightedInternalEvaluationInput at hh
  convert hh using 1
  funext z
  exact (weightedDistOn_one_eq_restorationEndpointCost
    (E z.1).toExtMetric (buffers k) z.2.1 z.2.2).symm

/-- A local finite-length path admits a continuous extension in the actual
internal metric of an open endpoint neighborhood. No metric test is made on
the rest of the path. -/
theorem exists_localInternal_extension {X : Type*} [MetricSpace X]
    (E : LSCMetric X) (P : ℝ → X) (hP : Continuous P)
    {B U : Set X} (hLocal : LocalRectifiableIn E.toExtMetric B P)
    (hU : IsOpen U) (hUB : U ⊆ B) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hPa : P a ∈ U) :
    ∃ Q : C(ℝ, (E.toExtMetric.internalMetric U).Space), ∃ ε > 0,
      ∀ v, |v - a| < ε → ∃ hv : P v ∈ U,
        Q v = (E.toExtMetric.internalMetric U).pt ⟨P v, hv⟩ := by
  have hopen : IsOpen (P ⁻¹' U ∩ Ioo (0 : ℝ) 1) :=
    (hU.preimage hP).inter isOpen_Ioo
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hPa, ha⟩)
  let l := a - δ / 2
  let u := a + δ / 2
  have hlu : l ≤ u := by dsimp [l, u]; linarith
  have hwindow : ∀ v ∈ Icc l u, P v ∈ U ∧ v ∈ Ioo (0 : ℝ) 1 := by
    intro v hv
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    apply abs_lt.mpr
    dsimp [l, u] at hv
    constructor <;> linarith [hv.1, hv.2]
  have hPU : MapsTo P (Icc l u) U := fun v hv => (hwindow v hv).1
  have hfin : E.toExtMetric.len P l u < ∞ := hLocal l u
    (hwindow l (left_mem_Icc.mpr hlu)).2.1.le hlu
    (hwindow u (right_mem_Icc.mpr hlu)).2.2.le (fun v hv => hUB (hPU hv))
  have hPE := E.continuousOn_of_finite_len hP.continuousOn hfin
  let Q0 : C(Icc l u, (E.toExtMetric.internalMetric U).Space) :=
    ⟨fun t => (E.toExtMetric.internalMetric U).pt ⟨P t, hPU t.2⟩,
      continuous_into_internal_of_finite_len E.toExtMetric hlu hPE hfin.ne U hPU⟩
  refine ⟨⟨IccExtend hlu Q0, Q0.continuous.Icc_extend'⟩, δ / 2, by linarith, ?_⟩
  intro v hv
  have hvI : v ∈ Icc l u := by
    dsimp [l, u]
    rcases abs_lt.mp hv with ⟨h1, h2⟩
    constructor <;> linarith
  refine ⟨hPU hvI, ?_⟩
  exact IccExtend_of_mem hlu Q0 hvI

/-- SV-17.20: actual intrinsic endpoint costs are continuous along local
finite-length original pieces. The two endpoint neighborhoods are independent;
the intervening portion of the original path need not lie in `U`. -/
theorem continuousAt_restorationEndpointCost_of_localRectifiable
    {X : Type*} [MetricSpace X] (E : LSCMetric X) (P : ℝ → X) (hP : Continuous P)
    {B U : Set X} (hLocal : LocalRectifiableIn E.toExtMetric B P)
    (hU : IsOpen U) (hUB : U ⊆ B) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hPs : P s ∈ U) (hPt : P t ∈ U) :
    ContinuousAt (fun st : ℝ × ℝ => restorationEndpointCost E.toExtMetric U
      (P st.1) (P st.2)) (s, t) := by
  obtain ⟨Q, ε, hε, hQ⟩ := exists_localInternal_extension E P hP hLocal hU hUB hs hPs
  obtain ⟨R, δ, hδ, hR⟩ := exists_localInternal_extension E P hP hLocal hU hUB ht hPt
  have hcont : Continuous (fun st : ℝ × ℝ => edist (Q st.1) (R st.2)) :=
    (Q.continuous.comp continuous_fst).edist (R.continuous.comp continuous_snd)
  have heq : (fun st : ℝ × ℝ => edist (Q st.1) (R st.2)) =ᶠ[𝓝 (s, t)]
      (fun st => restorationEndpointCost E.toExtMetric U (P st.1) (P st.2)) := by
    have hleft : ∀ᶠ st : ℝ × ℝ in 𝓝 (s, t), |st.1 - s| < ε :=
      ((continuous_fst.sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (by simpa using hε)))
    have hright : ∀ᶠ st : ℝ × ℝ in 𝓝 (s, t), |st.2 - t| < δ :=
      ((continuous_snd.sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (by simpa using hδ)))
    filter_upwards [hleft, hright] with st hst1 hst2
    obtain ⟨h1, hQ1⟩ := hQ st.1 hst1
    obtain ⟨h2, hR2⟩ := hR st.2 hst2
    rw [hQ1, hR2]
    rfl
  exact hcont.continuousAt.congr_of_eventuallyEq heq.symm

/-- The endpoint-continuity placeholder used by the rational restoration
module is proved for every domain of locally rectifiable curve codes. -/
theorem localEndpointContinuity_of_localRectifiable {S X : Type*}
    [MetricSpace X] (E : S → LSCMetric X) (B : Set X) (buffers : ℕ → Set X)
    (hopen : ∀ k, IsOpen (buffers k)) (hsub : ∀ k, buffers k ⊆ B)
    (admissible : Set (S × C(unitInterval, X)))
    (hlocal : ∀ z ∈ admissible,
      LocalRectifiableIn (E z.1).toExtMetric B (IccExtend zero_le_one z.2)) :
    LocalEndpointContinuityInput (fun s => (E s).toExtMetric) buffers admissible := by
  intro z hz k s t hs ht hPs hPt
  exact continuousAt_restorationEndpointCost_of_localRectifiable (E z.1)
    (IccExtend zero_le_one z.2) z.2.continuous.Icc_extend' (hlocal z hz)
    (hopen k) (hsub k) hs ht hPs hPt

/-- Actual-internal length identity in ambient coordinates, for a path
contained in the constraint. This includes infinite lengths. -/
theorem curveLengthWith_restorationEndpointCost {X : Type*} (D : ExtMetric X)
    (B : Set X) (P : ℝ → X) {a b : ℝ}
    (hP : ContinuousOn (D.pt ∘ P) (Icc a b)) (hB : MapsTo P (Icc a b) B) :
    curveLengthWith (restorationEndpointCost D B) P a b = D.len P a b := by
  apply le_antisymm
  · refine partitionSup_le fun p => ?_
    calc p.sum (fun u v => restorationEndpointCost D B (P u) (P v))
        ≤ ∑ i ∈ Finset.range p.n, D.len P (p.t i) (p.t (i + 1)) := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨h1, h2, h3⟩ := p.step (Finset.mem_range.mp hi)
          have hsub : Icc (p.t i) (p.t (i + 1)) ⊆ Icc a b := Icc_subset_Icc h1 h3
          exact internalEDist_le_curveLength h2 (hP.mono hsub)
            (fun t ht => ⟨P t, hB (hsub ht), rfl⟩)
      _ = D.len P (p.t 0) (p.t p.n) := by
          have hmono : Monotone (fun i => p.t (min i p.n)) := fun i j hij =>
            p.le_t (min_le_min_right p.n hij) (min_le_right _ _)
          have h := sum_curveLength_eq (D.pt ∘ P) hmono p.n
          simp only [min_self, Nat.zero_min] at h
          rw [ExtMetric.len, ← h]
          apply Finset.sum_congr rfl
          intro i hi
          have hin := Finset.mem_range.mp hi
          rw [min_eq_left hin.le, min_eq_left (by omega)]
          rfl
      _ = D.len P a b := by rw [p.zero, p.last]
  · rw [D.len_eq_curveLengthWith]
    exact curveLengthWith_mono fun u v _ _ _ =>
      edist_le_internalEDist (D.pt '' B) (D.pt (P u)) (D.pt (P v))

/-- Weighted actual-internal length identity. Thus local budget terms are the
original weighted lengths, while depending only on intrinsic data in `B`. -/
theorem weightedLengthWith_restorationEndpointCost {X : Type*} (D : ExtMetric X)
    (B : Set X) (w : X → ℝ) (P : ℝ → X) {a b : ℝ}
    (hP : ContinuousOn (D.pt ∘ P) (Icc a b)) (hB : MapsTo P (Icc a b) B) :
    weightedLengthWith (restorationEndpointCost D B) w P a b = D.weightedLen w P a b := by
  unfold weightedLengthWith ExtMetric.weightedLen weightedLength
  apply partitionSup_congr
  intro u v hau huv hvb
  change infAlong w P u v * curveLengthWith (restorationEndpointCost D B) P u v =
    infAlong w P u v * D.len P u v
  rw [curveLengthWith_restorationEndpointCost D B P
    (hP.mono (Icc_subset_Icc hau hvb)) (hB.mono_left (Icc_subset_Icc hau hvb))]

/-- Allowed finite ordered disjoint rational intervals in the local data and
working buffers. Empty and degenerate intervals contribute zero. -/
def LocalIntervalList {X : Type*} (B W : Set X) (P : ℝ → X)
    (l : List (ℚ × ℚ)) : Prop :=
  l.Pairwise (fun p q => p.2 ≤ q.1) ∧
  ∀ p ∈ l, 0 ≤ (p.1 : ℝ) ∧ p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 1 ∧
    MapsTo P (Icc (p.1 : ℝ) p.2) (B ∩ W)

/-- SV-17.20: the literal local budget is the supremum of the finite sums of
weighted actual-internal `D[B]` lengths, on exactly the allowed rational lists. -/
def LocalBudget {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (B W : Set X) (P : ℝ → X) : ℝ≥0∞ :=
  ⨆ l : List (ℚ × ℚ), ⨆ (_ : LocalIntervalList B W P l),
    (l.map (fun p => weightedLengthWith (restorationEndpointCost D B) w P p.1 p.2)).sum

/-- On locally rectifiable codes, the intrinsic budget is the countable
supremum of the same actual original-path weighted lengths. -/
theorem localBudget_eq_original {X : Type*} [TopologicalSpace X]
    (D : LSCMetric X) (w : X → ℝ) (B W : Set X) (P : ℝ → X)
    (hP : Continuous P) (hlocal : LocalRectifiableIn D.toExtMetric B P) :
    LocalBudget D.toExtMetric w B W P =
      ⨆ l : List (ℚ × ℚ), ⨆ (_ : LocalIntervalList B W P l),
        (l.map (fun p => D.toExtMetric.weightedLen w P p.1 p.2)).sum := by
  apply iSup_congr
  intro l
  apply iSup_congr
  intro hl
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨hp0, hpord, hp1, hpBW⟩ := hl.2 p hp
  have hpB : MapsTo P (Icc (p.1 : ℝ) p.2) B := fun t ht => (hpBW ht).1
  have hpord' : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hpord
  exact weightedLengthWith_restorationEndpointCost D.toExtMetric B w P
    (D.continuousOn_of_finite_len hP.continuousOn
      (hlocal p.1 p.2 hp0 hpord' hp1 hpB)) hpB

/-- The source's local code class: local rectifiability, the actual intrinsic
budget, and the two exterior endpoint conditions. -/
def LocalPathAdmissible {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (B W : Set X) (A : ℝ) (P : ℝ → X) : Prop :=
  LocalRectifiableIn D B P ∧ LocalBudget D w B W P ≤ ENNReal.ofReal A ∧
    P 0 ∉ W ∧ P 1 ∉ W

/-- A rational local piece is one of the actual intrinsic budget terms. -/
theorem weightedLen_le_localBudget_rational {X : Type*} [TopologicalSpace X]
    (D : LSCMetric X) (w : X → ℝ) (B W : Set X) (P : ℝ → X)
    (hP : Continuous P) (hlocal : LocalRectifiableIn D.toExtMetric B P)
    {q r : ℚ} (hq : 0 ≤ (q : ℝ)) (hqr : q ≤ r) (hr : (r : ℝ) ≤ 1)
    (hBW : MapsTo P (Icc (q : ℝ) r) (B ∩ W)) :
    D.toExtMetric.weightedLen w P q r ≤ LocalBudget D.toExtMetric w B W P := by
  rw [localBudget_eq_original D w B W P hP hlocal]
  apply le_iSup_of_le [(q, r)]
  have hlist : LocalIntervalList B W P [(q, r)] := by
    constructor
    · simp
    · intro p hp
      have hp' : p = (q, r) := by simpa using hp
      subst p
      exact ⟨hq, hqr, hr, hBW⟩
  apply le_iSup_of_le hlist
  simp

private def originalLocalBudget {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (B W : Set X) (P : ℝ → X) : ℝ≥0∞ :=
  ⨆ l : List (ℚ × ℚ), ⨆ (_ : LocalIntervalList B W P l),
    (l.map (fun p => D.weightedLen w P p.1 p.2)).sum

section BudgetBorel
variable {S X : Type*} [MeasurableSpace S] [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The admissibility of one fixed rational list uses only open compact-image
containment and fixed ordering inequalities. -/
theorem measurableSet_localIntervalList {B W : Set X} (hB : IsOpen B) (hW : IsOpen W)
    (l : List (ℚ × ℚ)) :
    MeasurableSet {P : C(unitInterval, X) |
      LocalIntervalList B W (IccExtend zero_le_one P) l} := by
  unfold LocalIntervalList
  rw [ofPred_and]
  apply MeasurableSet.inter (MeasurableSet.const _)
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro p
  exact (MeasurableSet.const _).imp
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter
        (isOpen_pathImageIn (hB.inter hW) p.1 p.2).measurableSet)))

private theorem measurable_originalLocalBudget (D : S → LSCMetric X) (hD : Measurable D)
    (w : C(X, ℝ)) {B W : Set X} (hB : IsOpen B) (hW : IsOpen W) :
    Measurable (fun z : S × C(unitInterval, X) =>
      originalLocalBudget (D z.1).toExtMetric w B W (IccExtend zero_le_one z.2)) := by
  classical
  unfold originalLocalBudget
  apply Measurable.iSup
  intro l
  have hallowed := (measurableSet_localIntervalList hB hW l).preimage
    (measurable_snd : Measurable (Prod.snd : S × C(unitInterval, X) → _))
  have hcost : Measurable (fun z : S × C(unitInterval, X) =>
      (l.map (fun p => (D z.1).toExtMetric.weightedLen w
        (IccExtend zero_le_one z.2) p.1 p.2)).sum) := by
    clear hallowed
    induction l with
    | nil => simpa using (measurable_const : Measurable (fun _ : S × C(unitInterval, X) => (0 : ℝ≥0∞)))
    | cons p l ih =>
      have hdata : Measurable (fun z : S × C(unitInterval, X) => (D z.1, z.2)) :=
        (hD.comp measurable_fst).prodMk measurable_snd
      have hlen : Measurable (fun z : S × C(unitInterval, X) =>
          (D z.1).toExtMetric.weightedLen w (IccExtend zero_le_one z.2) p.1 p.2) := by
        change Measurable ((fun z : LSCMetric X × C(unitInterval, X) =>
          z.1.toExtMetric.weightedLen w (IccExtend zero_le_one z.2) p.1 p.2) ∘
          (fun z : S × C(unitInterval, X) => (D z.1, z.2)))
        exact (measurable_weightedPathLength w p.1 p.2).comp hdata
      simp only [List.map_cons, List.sum_cons]
      exact hlen.add ih
  have heq (z : S × C(unitInterval, X)) :
      (⨆ (_ : LocalIntervalList B W (IccExtend zero_le_one z.2) l),
        (l.map (fun p => (D z.1).toExtMetric.weightedLen w
          (IccExtend zero_le_one z.2) p.1 p.2)).sum) =
      if LocalIntervalList B W (IccExtend zero_le_one z.2) l then
        (l.map (fun p => (D z.1).toExtMetric.weightedLen w
          (IccExtend zero_le_one z.2) p.1 p.2)).sum else 0 := by
    split_ifs with h <;> simp [h]
  simp_rw [heq]
  exact hcost.ite hallowed measurable_const

/-- SV-17.20: literal local admissibility, including its intrinsic local
budget, is Borel. Only compact intervals in `B` are evaluated by its tests. -/
theorem measurableSet_localPathAdmissible (D : S → LSCMetric X) (hD : Measurable D)
    (w : C(X, ℝ)) {B W : Set X} (hB : IsOpen B) (hW : IsOpen W) (A : ℝ) :
    MeasurableSet {z : S × C(unitInterval, X) | LocalPathAdmissible (D z.1).toExtMetric
      w B W A (IccExtend zero_le_one z.2)} := by
  have hlocal := measurableSet_localRectifiableIn D hD hB
  have hbudget := measurableSet_le (measurable_originalLocalBudget D hD w hB hW)
    (measurable_const : Measurable (fun _ : S × C(unitInterval, X) => ENNReal.ofReal A))
  have hend (t : ℝ) : MeasurableSet {z : S × C(unitInterval, X) |
      IccExtend zero_le_one z.2 t ∉ W} :=
    hW.measurableSet.compl.preimage
      ((continuous_eval_const (projIcc 0 1 zero_le_one t)).measurable.comp measurable_snd)
  convert hlocal.inter (hbudget.inter ((hend 0).inter (hend 1))) using 1
  ext z
  by_cases hl : LocalRectifiableIn (D z.1).toExtMetric B (IccExtend zero_le_one z.2)
  · simp only [mem_ofPred_eq, mem_inter_iff, LocalPathAdmissible, hl, true_and]
    rw [localBudget_eq_original (D z.1) w B W _ z.2.continuous.Icc_extend' hl]
    rfl
  · simp only [mem_ofPred_eq, mem_inter_iff, LocalPathAdmissible, hl, false_and]

end BudgetBorel

/-- SV-17.20 in its required local form: rational activity uses only the
finite variation of the original witnessing interval in the data buffer. -/
theorem active_interval_iff_rational_local {X : Type*} [TopologicalSpace X]
    (D E : LSCMetric X) (w : X → ℝ)
    (hwD : Continuous (w ∘ D.toExtMetric.val))
    (hwE : Continuous (w ∘ E.toExtMetric.val)) (hpos : ∀ x, 0 < w x)
    (B U : Set X) (hUB : U ⊆ B) (b c1 : ℝ) (P : ℝ → X) (hP : Continuous P)
    (hlocalD : LocalRectifiableIn D.toExtMetric B P)
    (hlocalE : LocalRectifiableIn E.toExtMetric B P) :
    ActiveInterval D.toExtMetric E.toExtMetric w U b c1 P ↔
      RationalActiveInterval D.toExtMetric E.toExtMetric w U b c1 P := by
  constructor
  · rintro ⟨s, t, hs0, hst, ht1, hU, hlarge, hratio⟩
    have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0 ht1
    have hsJ : s ∈ Icc s t := left_mem_Icc.mpr hst.le
    have htJ : t ∈ Icc s t := right_mem_Icc.mpr hst.le
    have hDfin := hlocalD s t hs0 hst.le ht1 (hU.mono_right hUB)
    have hEfin := hlocalE s t hs0 hst.le ht1 (hU.mono_right hUB)
    have hPD := D.continuousOn_of_finite_len hP.continuousOn hDfin
    have hPE := E.continuousOn_of_finite_len hP.continuousOn hEfin
    let F := D.toExtMetric.weighted w hwD hpos
    let G := E.toExtMetric.weighted w hwE hpos
    obtain ⟨hPF, hFfin⟩ :=
      (D.toExtMetric.rectifiable_weighted_iff w hwD hpos hst.le).mpr ⟨hPD, hDfin.ne⟩
    obtain ⟨hPG, hGfin⟩ :=
      (E.toExtMetric.rectifiable_weighted_iff w hwE hpos hst.le).mpr ⟨hPE, hEfin.ne⟩
    let σ : ℝ → ℝ := variationOnFromTo (F.pt ∘ P) (Icc s t) s
    have hσ : ContinuousOn σ (Icc s t) := continuousOn_variationOnFromTo hst.le hPF hFfin
    have hInto := continuous_into_internal_of_finite_len G hst.le hPG hGfin U hU
    obtain ⟨q, _, hq, hqlim⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt
      (show Monotone ((↑) : ℚ → ℝ) from Rat.cast_strictMono.monotone) hst
    obtain ⟨r, _, hr, hrlim⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
      (show Monotone ((↑) : ℚ → ℝ) from Rat.cast_strictMono.monotone) hst
    have hqJ (n : ℕ) : (q n : ℝ) ∈ Icc s t := Ioo_subset_Icc_self (hq n)
    have hrJ (n : ℕ) : (r n : ℝ) ∈ Icc s t := Ioo_subset_Icc_self (hr n)
    have hqσ : Tendsto (fun n => σ (q n)) atTop (𝓝 (σ s)) :=
      (hσ s hsJ).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hqlim, Eventually.of_forall hqJ⟩)
    have hrσ : Tendsto (fun n => σ (r n)) atTop (𝓝 (σ t)) :=
      (hσ t htJ).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hrlim, Eventually.of_forall hrJ⟩)
    have horder : ∀ᶠ n in atTop, (q n : ℝ) < r n := hqlim.eventually_lt hrlim hst
    have hlenlim : Tendsto (fun n => D.toExtMetric.weightedLen w P (q n) (r n)) atTop
        (𝓝 (D.toExtMetric.weightedLen w P s t)) := by
      have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrσ.sub hqσ)
      have hslen : D.toExtMetric.weightedLen w P s t = ENNReal.ofReal (σ t - σ s) := by
        rw [← D.toExtMetric.len_weighted w hwD hpos hPD]
        exact len_eq_clock_increment F hFfin hsJ htJ hst.le
      rw [hslen]
      apply hlim.congr'
      filter_upwards [horder] with n hn
      have hnsub : Icc (q n : ℝ) (r n) ⊆ Icc s t := Icc_subset_Icc (hqJ n).1 (hrJ n).2
      rw [← D.toExtMetric.len_weighted w hwD hpos (hPD.mono hnsub)]
      exact (len_eq_clock_increment F hFfin (hqJ n) (hrJ n) hn.le).symm
    have hqInto : Tendsto (fun n => (⟨(q n : ℝ), hqJ n⟩ : Icc s t))
        atTop (𝓝 ⟨s, hsJ⟩) := tendsto_subtype_rng.mpr hqlim
    have hrInto : Tendsto (fun n => (⟨(r n : ℝ), hrJ n⟩ : Icc s t))
        atTop (𝓝 ⟨t, htJ⟩) := tendsto_subtype_rng.mpr hrlim
    have hcostlim : Tendsto (fun n => E.toExtMetric.weightedDistOn w U (P (q n), P (r n)))
        atTop (𝓝 (E.toExtMetric.weightedDistOn w U (P s, P t))) := by
      have hlim := ((hInto.tendsto _).comp hqInto).edist ((hInto.tendsto _).comp hrInto)
      change Tendsto (fun n => G.internal U
        (⟨P (q n), hU (hqJ n)⟩, ⟨P (r n), hU (hrJ n)⟩)) atTop
        (𝓝 (G.internal U (⟨P s, hU hsJ⟩, ⟨P t, hU htJ⟩))) at hlim
      simpa only [G, E.toExtMetric.internal_weighted w hwE hpos] using hlim
    have hratioev := hcostlim.eventually_lt
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hlenlim) hratio
    obtain ⟨n, hnord, hnlarge, hnratio⟩ :=
      (horder.and ((hlenlim.eventually (lt_mem_nhds hlarge)).and hratioev)).exists
    refine ⟨q n, r n, (hsub (hqJ n)).1, ?_, (hsub (hrJ n)).2, ?_, hnlarge, hnratio⟩
    · exact_mod_cast hnord
    · exact hU.mono_left (Icc_subset_Icc (hqJ n).1 (hrJ n).2)
  · rintro ⟨q, r, hq, hqr, hr, hU, hlarge, hratio⟩
    exact ⟨q, r, hq, by exact_mod_cast hqr, hr, hU, hlarge, hratio⟩

end PositiveQMetric.S17
