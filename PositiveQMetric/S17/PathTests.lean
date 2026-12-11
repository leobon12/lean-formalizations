import PositiveQMetric.S17.Comparison
import PositiveQMetric.S01.Epigraph
import PositiveQMetric.S17.Inputs
import PositiveQMetric.Appendix.A9
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Literal activity and Borel path tests

SV-17.20; Lemma 13.26, paper pp. 75–76, text lines 4009–4028. All lengths
below use the existing extended metric partition/Darboux calculus. Curve codes
are actual continuous maps on the unit interval; their canonical `IccExtend`
is used to feed the shared real-parameter API. No Hölder modulus is imposed.
-/

noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLQGMetric LQGMetric.MetricGeometry

namespace PositiveQMetric.S17

/-- Literal active interval: the weighted original-path length exceeds `b`,
and the actual weighted internal E-distance in `U` gives the strict `c1`
shortcut. The entire intervening interval stays inside `U`. -/
def ActiveInterval {X : Type*} (D E : ExtMetric X) (w : X → ℝ)
    (U : Set X) (b c1 : ℝ) (P : ℝ → X) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ MapsTo P (Icc s t) U ∧
    ENNReal.ofReal b < D.weightedLen w P s t ∧
    E.weightedDistOn w U (P s, P t) < ENNReal.ofReal c1 * D.weightedLen w P s t

/-- A fixed countable dense time family containing both endpoints. Clamping a
rational outside the unit interval only repeats an endpoint. -/
def rationalTime (q : ℚ) : unitInterval := projIcc 0 1 zero_le_one (q : ℝ)

lemma denseRange_rationalTime : DenseRange rationalTime := by
  have hs : Function.Surjective (projIcc (0 : ℝ) 1 zero_le_one) := by
    intro t
    exact ⟨t, projIcc_of_mem _ t.2⟩
  exact hs.denseRange.comp Rat.denseRange_cast continuous_projIcc

section BorelLengths
variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Joint evaluation on the actual metric carrier induced from Appendix A.4. -/
theorem measurable_lscMetric_eval :
    Measurable (fun p : LSCMetric X × (X × X) => p.1 p.2) := by
  apply LowerSemicontinuous.measurable
  exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
    (LSCMetric.isEmbedding_toEpigraph.continuous.prodMap continuous_id)

/-- SV-17.20: ordinary extended length is Borel jointly in the metric's actual
epigraph coordinates and the continuous Euclidean curve code. -/
theorem measurable_pathLength (a b : ℝ) :
    Measurable (fun z : LSCMetric X × C(unitInterval, X) =>
      z.1.toExtMetric.len (IccExtend zero_le_one z.2) a b) := by
  simp_rw [ExtMetric.len_eq_curveLengthWith]
  change Measurable (fun z : LSCMetric X × C(unitInterval, X) =>
    curveLengthWith (fun x y => z.1 (x, y)) (IccExtend zero_le_one z.2) a b)
  apply Appendix.measurable_curveLength (Z := LSCMetric X × C(unitInterval, X)) (X := X)
    (fun z x y => z.1 (x, y)) (fun z => IccExtend zero_le_one z.2) a b
  · intro z; exact z.1.lowerSemicontinuous
  · exact measurable_lscMetric_eval.comp
      (measurable_fst.fst.prodMk measurable_snd)
  · intro z; exact z.2.continuous.Icc_extend'
  · intro t
    exact (show Continuous (fun P : C(unitInterval, X) => P (projIcc 0 1 zero_le_one t))
      from continuous_eval_const _).measurable.comp
      measurable_snd

/-- The shared Darboux weighted length equals the generic distance-coordinate
formula. This is an adapter, not a separate weighted-length definition. -/
theorem weightedLen_eq_weightedLengthWith (D : ExtMetric X) (w : X → ℝ)
    (P : ℝ → X) (a b : ℝ) :
    D.weightedLen w P a b = weightedLengthWith (fun x y => D (x, y)) w P a b := by
  unfold ExtMetric.weightedLen weightedLength weightedLengthWith
  apply partitionSup_congr
  intro s t _ _ _
  change infAlong w P s t * D.len P s t = _
  rw [D.len_eq_curveLengthWith]

/-- SV-17.20: weighted extended length is Borel, with the prescribed fixed
continuous profile weight. All infinite values are retained. -/
theorem measurable_weightedPathLength (w : C(X, ℝ)) (a b : ℝ) :
    Measurable (fun z : LSCMetric X × C(unitInterval, X) =>
      z.1.toExtMetric.weightedLen w (IccExtend zero_le_one z.2) a b) := by
  simp_rw [weightedLen_eq_weightedLengthWith]
  change Measurable (fun z : LSCMetric X × C(unitInterval, X) =>
    weightedLengthWith (fun x y => z.1 (x, y)) w (IccExtend zero_le_one z.2) a b)
  apply Appendix.measurable_weightedLength (Z := LSCMetric X × C(unitInterval, X)) (X := X)
    (fun z x y => z.1 (x, y)) (fun _ => w) (fun z => IccExtend zero_le_one z.2) a b
  · intro z; exact z.1.lowerSemicontinuous
  · exact measurable_lscMetric_eval.comp
      (measurable_fst.fst.prodMk measurable_snd)
  · intro z; exact z.2.continuous.Icc_extend'
  · intro t
    exact (show Continuous (fun P : C(unitInterval, X) => P (projIcc 0 1 zero_le_one t))
      from continuous_eval_const _).measurable.comp
      measurable_snd
  · intro z; exact w.continuous.comp z.2.continuous.Icc_extend'
  · intro t
    exact w.continuous.measurable.comp
      ((show Continuous (fun P : C(unitInterval, X) => P (projIcc 0 1 zero_le_one t))
      from continuous_eval_const _).measurable.comp
        measurable_snd)

/-- Finite rectifiability of an ambient continuous curve code is a Borel test.
The finite-length bridge of SV-17.1 supplies its metric continuity. -/
theorem measurableSet_finitePathLength :
    MeasurableSet {z : LSCMetric X × C(unitInterval, X) |
      z.1.toExtMetric.len (IccExtend zero_le_one z.2) 0 1 < ∞} :=
  measurableSet_lt (measurable_pathLength 0 1) measurable_const

/-- The code interpretation really gives a metric-continuous rectifiable path. -/
theorem finitePathCode_metricContinuous (D : LSCMetric X) (P : C(unitInterval, X))
    (h : D.toExtMetric.len (IccExtend zero_le_one P) 0 1 < ∞) :
    D.toExtMetric.IsCurve (IccExtend zero_le_one P) 0 1 :=
  ⟨zero_le_one, D.continuousOn_of_finite_len P.continuous.Icc_extend'.continuousOn h⟩

/-- Finite real length-clock bounds, used in the countable union of code caps,
are jointly Borel. -/
theorem measurableSet_pathLengthClock :
    MeasurableSet {z : (LSCMetric X × C(unitInterval, X)) × ℝ |
      0 ≤ z.2 ∧ z.1.1.toExtMetric.len (IccExtend zero_le_one z.1.2) 0 1 ≤
        ENNReal.ofReal z.2} :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le ((measurable_pathLength 0 1).comp measurable_fst)
      measurable_snd.ennreal_ofReal)

end BorelLengths

section Clock
variable {X : Type*} (D : ExtMetric X) {P : ℝ → X} {a b : ℝ}

/-- Length on a subinterval is the increment of the ordinary continuous
arclength clock. The finite-variation assumption is explicit. -/
theorem len_eq_clock_increment (hfin : D.len P a b ≠ ∞)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    D.len P s t = ENNReal.ofReal
      (variationOnFromTo (D.pt ∘ P) (Icc a b) a t -
        variationOnFromTo (D.pt ∘ P) (Icc a b) a s) := by
  have hBV : BoundedVariationOn (D.pt ∘ P) (Icc a b) := hfin
  have hab : a ≤ b := hs.1.trans hs.2
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hfinst : D.len P s t ≠ ∞ := ne_top_of_le_ne_top hfin
    (eVariationOn.mono (D.pt ∘ P) hsub)
  rw [variationOnFromTo.sub_right hBV.locallyBoundedVariationOn
    (left_mem_Icc.mpr hab) ht hs,
    variationOnFromTo.eq_of_le _ _ hst, inter_eq_right.mpr hsub]
  exact (ENNReal.ofReal_toReal hfinst).symm

/-- A finite metric-continuous path with image in a constraint is continuous
for that actual internal metric. No length-space or openness premise is used. -/
theorem continuous_into_internal_of_finite_len (hab : a ≤ b)
    (hP : ContinuousOn (D.pt ∘ P) (Icc a b)) (hfin : D.len P a b ≠ ∞)
    (U : Set X) (hU : MapsTo P (Icc a b) U) :
    Continuous (fun t : Icc a b => (D.internalMetric U).pt ⟨P t, hU t.2⟩) := by
  let σ : ℝ → ℝ := variationOnFromTo (D.pt ∘ P) (Icc a b) a
  have hσ : Continuous (fun t : Icc a b => σ t) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_variationOnFromTo hab hP hfin)
  have hordered (s t : Icc a b) (hst : (s : ℝ) ≤ t) :
      D.internal U (⟨P s, hU s.2⟩, ⟨P t, hU t.2⟩) ≤ edist (σ s) (σ t) := by
    have hsub : Icc (s : ℝ) t ⊆ Icc a b := Icc_subset_Icc s.2.1 t.2.2
    calc D.internal U (⟨P s, hU s.2⟩, ⟨P t, hU t.2⟩) ≤ D.len P s t :=
        D.internal_le_len U ⟨hst, hP.mono hsub⟩ (fun u hu => hU (hsub hu))
      _ = ENNReal.ofReal (σ t - σ s) := len_eq_clock_increment D hfin s.2 t.2 hst
      _ ≤ edist (σ s) (σ t) := by
        rw [edist_dist, Real.dist_eq, abs_sub_comm]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hbound (s t : Icc a b) :
      D.internal U (⟨P s, hU s.2⟩, ⟨P t, hU t.2⟩) ≤ edist (σ s) (σ t) := by
    rcases le_total (s : ℝ) t with hst | hts
    · exact hordered s t hst
    · rw [D.internal_comm, edist_comm]
      exact hordered t s hts
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_edist_tendsto_0.mpr
  have hσlim := (hσ.tendsto t).edist
    (show Tendsto (fun _ : Icc a b => σ t) (𝓝 t) (𝓝 (σ t)) from tendsto_const_nhds)
  have huplim : Tendsto (fun s : Icc a b => edist (σ s) (σ t)) (𝓝 t) (𝓝 0) := by
    simpa only [edist_self] using hσlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun _ : Icc a b => (0 : ℝ≥0∞)) (𝓝 t) (𝓝 0) from tendsto_const_nhds)
    huplim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun s => hbound s t)

end Clock


/-- On a finite metric-continuous path, weighted lengths converge when ordered
endpoints converge inside the fixed compact parameter interval. This states
atomlessness of the weighted clock without adding it as a hypothesis. -/
theorem weightedLen_tendsto_endpoints {X ι : Type*} {l : Filter ι}
    (D : ExtMetric X) (w : X → ℝ) (hw : Continuous (w ∘ D.val))
    (hpos : ∀ x, 0 < w x) (P : ℝ → X)
    (hP : ContinuousOn (D.pt ∘ P) (Icc 0 1)) (hfin : D.len P 0 1 ≠ ∞)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t)
    (q r : ι → ℝ) (hq : Tendsto q l (𝓝 s)) (hr : Tendsto r l (𝓝 t))
    (hord : ∀ᶠ i in l, q i ∈ Icc (0 : ℝ) 1 ∧ r i ∈ Icc (0 : ℝ) 1 ∧ q i ≤ r i) :
    Tendsto (fun i => D.weightedLen w P (q i) (r i)) l (𝓝 (D.weightedLen w P s t)) := by
  let F := D.weighted w hw hpos
  obtain ⟨hPF, hFfin⟩ := (D.rectifiable_weighted_iff w hw hpos zero_le_one).mpr ⟨hP, hfin⟩
  let σ : ℝ → ℝ := variationOnFromTo (F.pt ∘ P) (Icc 0 1) 0
  have hσ : ContinuousOn σ (Icc 0 1) := continuousOn_variationOnFromTo zero_le_one hPF hFfin
  have hqσ : Tendsto (fun i => σ (q i)) l (𝓝 (σ s)) :=
    (hσ s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hq, hord.mono fun _ h => h.1⟩)
  have hrσ : Tendsto (fun i => σ (r i)) l (𝓝 (σ t)) :=
    (hσ t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hr, hord.mono fun _ h => h.2.1⟩)
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrσ.sub hqσ)
  have hslen : D.weightedLen w P s t = ENNReal.ofReal (σ t - σ s) := by
    rw [← D.len_weighted w hw hpos (hP.mono (Icc_subset_Icc hs.1 ht.2))]
    exact len_eq_clock_increment F hFfin hs ht hst
  rw [hslen]
  apply hlim.congr'
  filter_upwards [hord] with i hi
  rw [← D.len_weighted w hw hpos (hP.mono (Icc_subset_Icc hi.1.1 hi.2.1.2))]
  exact (len_eq_clock_increment F hFfin hi.1 hi.2.1 hi.2.2).symm

/-- The countable rational-time test corresponding to the literal active
interval. Rational endpoints include 0 and 1. -/
def RationalActiveInterval {X : Type*} (D E : ExtMetric X) (w : X → ℝ)
    (U : Set X) (b c1 : ℝ) (P : ℝ → X) : Prop :=
  ∃ q r : ℚ, 0 ≤ (q : ℝ) ∧ q < r ∧ (r : ℝ) ≤ 1 ∧ MapsTo P (Icc (q : ℝ) r) U ∧
    ENNReal.ofReal b < D.weightedLen w P q r ∧
    E.weightedDistOn w U (P q, P r) < ENNReal.ofReal c1 * D.weightedLen w P q r


/-- SV-17.20: strict active intervals can be tested at rational times. The
proof shrinks both endpoints inside the original `U`-contained interval, using
continuous arclength and actual internal endpoint costs along that finite path. -/
theorem active_interval_iff_rational {X : Type*} (D E : ExtMetric X) (w : X → ℝ)
    (hwD : Continuous (w ∘ D.val)) (hwE : Continuous (w ∘ E.val))
    (hpos : ∀ x, 0 < w x) (U : Set X) (b c1 : ℝ) (P : ℝ → X)
    (hPD : ContinuousOn (D.pt ∘ P) (Icc 0 1))
    (hPE : ContinuousOn (E.pt ∘ P) (Icc 0 1))
    (hDfin : D.len P 0 1 ≠ ∞) (hEfin : E.len P 0 1 ≠ ∞) :
    ActiveInterval D E w U b c1 P ↔ RationalActiveInterval D E w U b c1 P := by
  classical
  constructor
  · rintro ⟨s, t, hs0, hst, ht1, hU, hlarge, hratio⟩
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hst.le.trans ht1⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hst.le, ht1⟩
    have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0 ht1
    let F := D.weighted w hwD hpos
    let G := E.weighted w hwE hpos
    obtain ⟨hPF, hFfin⟩ := (D.rectifiable_weighted_iff w hwD hpos zero_le_one).mpr ⟨hPD, hDfin⟩
    obtain ⟨hPG, hGfin⟩ := (E.rectifiable_weighted_iff w hwE hpos zero_le_one).mpr ⟨hPE, hEfin⟩
    let σ : ℝ → ℝ := variationOnFromTo (F.pt ∘ P) (Icc 0 1) 0
    have hσ : ContinuousOn σ (Icc 0 1) := continuousOn_variationOnFromTo zero_le_one hPF hFfin
    have hGfinst : G.len P s t ≠ ∞ := ne_top_of_le_ne_top hGfin
      (eVariationOn.mono (G.pt ∘ P) hsub)
    have hInto := continuous_into_internal_of_finite_len G hst.le
      (hPG.mono hsub) hGfinst U hU
    obtain ⟨q, _, hq, hqlim⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt
      (show Monotone ((↑) : ℚ → ℝ) from Rat.cast_strictMono.monotone) hst
    obtain ⟨r, _, hr, hrlim⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
      (show Monotone ((↑) : ℚ → ℝ) from Rat.cast_strictMono.monotone) hst
    have hqI (n : ℕ) : (q n : ℝ) ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self (hq n))
    have hrI (n : ℕ) : (r n : ℝ) ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self (hr n))
    have hqσ : Tendsto (fun n => σ (q n)) atTop (𝓝 (σ s)) :=
      (hσ s hsI).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hqlim, Eventually.of_forall hqI⟩)
    have hrσ : Tendsto (fun n => σ (r n)) atTop (𝓝 (σ t)) :=
      (hσ t htI).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hrlim, Eventually.of_forall hrI⟩)
    have horder : ∀ᶠ n in atTop, (q n : ℝ) < r n := hqlim.eventually_lt hrlim hst
    have hlenlim : Tendsto (fun n => D.weightedLen w P (q n) (r n)) atTop
        (𝓝 (D.weightedLen w P s t)) := by
      have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrσ.sub hqσ)
      have hslen : D.weightedLen w P s t = ENNReal.ofReal (σ t - σ s) := by
        rw [← D.len_weighted w hwD hpos (hPD.mono hsub)]
        exact len_eq_clock_increment F hFfin hsI htI hst.le
      rw [hslen]
      apply hlim.congr'
      filter_upwards [horder] with n hn
      have hnsub : Icc (q n : ℝ) (r n) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc (hqI n).1 (hrI n).2
      rw [← D.len_weighted w hwD hpos (hPD.mono hnsub)]
      exact (len_eq_clock_increment F hFfin (hqI n) (hrI n) hn.le).symm
    have hqJ : Tendsto (fun n => (⟨(q n : ℝ), Ioo_subset_Icc_self (hq n)⟩ : Icc s t))
        atTop (𝓝 ⟨s, left_mem_Icc.mpr hst.le⟩) := tendsto_subtype_rng.mpr hqlim
    have hrJ : Tendsto (fun n => (⟨(r n : ℝ), Ioo_subset_Icc_self (hr n)⟩ : Icc s t))
        atTop (𝓝 ⟨t, right_mem_Icc.mpr hst.le⟩) := tendsto_subtype_rng.mpr hrlim
    have hcostlim : Tendsto (fun n => E.weightedDistOn w U (P (q n), P (r n))) atTop
        (𝓝 (E.weightedDistOn w U (P s, P t))) := by
      have hlim := ((hInto.tendsto _).comp hqJ).edist ((hInto.tendsto _).comp hrJ)
      change Tendsto (fun n => G.internal U
        (⟨P (q n), hU (Ioo_subset_Icc_self (hq n))⟩,
          ⟨P (r n), hU (Ioo_subset_Icc_self (hr n))⟩)) atTop
        (𝓝 (G.internal U (⟨P s, hU (left_mem_Icc.mpr hst.le)⟩,
          ⟨P t, hU (right_mem_Icc.mpr hst.le)⟩))) at hlim
      simpa only [G, E.internal_weighted w hwE hpos] using hlim
    have hratioev := hcostlim.eventually_lt
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hlenlim) hratio
    obtain ⟨n, hnord, hnlarge, hnratio⟩ :=
      (horder.and ((hlenlim.eventually (lt_mem_nhds hlarge)).and hratioev)).exists
    refine ⟨q n, r n, (hqI n).1, ?_, (hrI n).2, ?_, hnlarge, hnratio⟩
    · exact_mod_cast hnord
    · intro u hu
      exact hU ⟨(hq n).1.le.trans hu.1, hu.2.trans (hr n).2.le⟩
  · rintro ⟨q, r, hq, hqr, hr, hU, hlarge, hratio⟩
    exact ⟨q, r, hq, by exact_mod_cast hqr, hr, hU, hlarge, hratio⟩

/-- The source's first-to-last working-region span, without selecting contacts. -/
def PathSpanBound {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (W : Set X) (A : ℝ) (P : ℝ → X) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ W → P t ∈ W →
    D.weightedLen w P s t ≤ ENNReal.ofReal A

/-- The countable rational-time form of the span bound. -/
def RationalPathSpanBound {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (W : Set X) (A : ℝ) (P : ℝ → X) : Prop :=
  ∀ q r : ℚ, 0 ≤ (q : ℝ) → q ≤ r → (r : ℝ) ≤ 1 → P q ∈ W → P r ∈ W →
    D.weightedLen w P q r ≤ ENNReal.ofReal A


/-- SV-17.20: the full first-to-last span is exactly its rational-time test
for a finite path. Openness retains the endpoint membership tests while the
proved continuous weighted clock retains the cost inequality. -/
theorem pathSpanBound_iff_rational {X : Type*} [TopologicalSpace X]
    (D : ExtMetric X) (w : X → ℝ) (hw : Continuous (w ∘ D.val))
    (hpos : ∀ x, 0 < w x) {W : Set X} (hW : IsOpen W) (A : ℝ) (P : ℝ → X)
    (hPa : ContinuousOn P (Icc 0 1))
    (hP : ContinuousOn (D.pt ∘ P) (Icc 0 1)) (hfin : D.len P 0 1 ≠ ∞) :
    PathSpanBound D w W A P ↔ RationalPathSpanBound D w W A P := by
  constructor
  · intro h q r hq hqr hr
    exact h q r hq (by exact_mod_cast hqr) hr
  · intro h s t hs0 hst ht1 hsW htW
    rcases hst.eq_or_lt with rfl | hst
    · simp only [ExtMetric.weightedLen, weightedLength_self]
      exact bot_le
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hst.le.trans ht1⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hst.le, ht1⟩
    have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0 ht1
    obtain ⟨q, _, hq, hqlim⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt
      (show Monotone ((↑) : ℚ → ℝ) from Rat.cast_strictMono.monotone) hst
    obtain ⟨r, _, hr, hrlim⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
      (show Monotone ((↑) : ℚ → ℝ) from Rat.cast_strictMono.monotone) hst
    have hqI (n : ℕ) : (q n : ℝ) ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self (hq n))
    have hrI (n : ℕ) : (r n : ℝ) ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self (hr n))
    have horder : ∀ᶠ n in atTop, (q n : ℝ) < r n := hqlim.eventually_lt hrlim hst
    have hqP : Tendsto (fun n => P (q n)) atTop (𝓝 (P s)) :=
      (hPa s hsI).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hqlim, Eventually.of_forall hqI⟩)
    have hrP : Tendsto (fun n => P (r n)) atTop (𝓝 (P t)) :=
      (hPa t htI).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hrlim, Eventually.of_forall hrI⟩)
    have hlim := weightedLen_tendsto_endpoints D w hw hpos P hP hfin hsI htI hst.le
      (fun n => (q n : ℝ)) (fun n => (r n : ℝ)) hqlim hrlim
      (horder.mono fun n hn => ⟨hqI n, hrI n, hn.le⟩)
    apply isClosed_Iic.mem_of_tendsto hlim
    filter_upwards [horder, hqP.eventually (hW.mem_nhds hsW),
      hrP.eventually (hW.mem_nhds htW)] with n hn hqn hrn
    exact h (q n) (r n) (hqI n).1 (by exact_mod_cast hn.le) (hrI n).2 hqn hrn

/-- Literal finite-path admissibility for the local wall contracts. -/
def FinitePathAdmissible {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (W : Set X) (A : ℝ) (P : ℝ → X) : Prop :=
  D.len P 0 1 < ∞ ∧ P 0 ∉ W ∧ P 1 ∉ W ∧ PathSpanBound D w W A P

section BorelTests
variable {S X : Type*} [MeasurableSpace S] [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Confinement of a compact curve segment in an open route buffer is open
in the uniform curve topology, hence Borel. -/
theorem isOpen_pathImageIn {U : Set X} (hU : IsOpen U) (a b : ℝ) :
    IsOpen {P : C(unitInterval, X) | MapsTo (IccExtend zero_le_one P) (Icc a b) U} := by
  have h := ContinuousMap.isOpen_setOfPred_mapsTo
    ((isCompact_Icc : IsCompact (Icc a b)).image (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))) hU
  simpa only [mapsTo_image_iff, IccExtend, Function.comp_def] using h

/-- SV-17.20: rational span tests are countable Borel tests of actual weighted
lengths. Their identification with the full span is proved below. -/
theorem measurableSet_rationalPathSpanBound (D : S → LSCMetric X) (hD : Measurable D)
    (w : C(X, ℝ)) {W : Set X} (hW : MeasurableSet W) (A : ℝ) :
    MeasurableSet {z : S × C(unitInterval, X) |
      RationalPathSpanBound (D z.1).toExtMetric w W A (IccExtend zero_le_one z.2)} := by
  unfold RationalPathSpanBound
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro r
  have hev (t : ℝ) : Measurable (fun z : S × C(unitInterval, X) =>
      IccExtend zero_le_one z.2 t) :=
    (show Continuous (fun P : C(unitInterval, X) => P (projIcc 0 1 zero_le_one t))
      from continuous_eval_const _).measurable.comp measurable_snd
  have hlen : Measurable (fun z : S × C(unitInterval, X) =>
      (D z.1).toExtMetric.weightedLen w (IccExtend zero_le_one z.2) q r) :=
    by
      have hdata : Measurable (fun z : S × C(unitInterval, X) => (D z.1, z.2)) :=
        (hD.comp measurable_fst).prodMk measurable_snd
      change Measurable ((fun z : LSCMetric X × C(unitInterval, X) =>
        z.1.toExtMetric.weightedLen w (IccExtend zero_le_one z.2) q r) ∘
        (fun z : S × C(unitInterval, X) => (D z.1, z.2)))
      exact (measurable_weightedPathLength w q r).comp hdata
  exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp
    ((MeasurableSet.const _).imp ((hW.preimage (hev q)).imp
      ((hW.preimage (hev r)).imp (measurableSet_le hlen measurable_const)))))

/-- The rational active predicate is Borel on data and curve codes. The sole
conditional input is the earlier section's joint Borel reconstruction of the
actual weighted internal endpoint cost. Activity itself is never an input. -/
theorem measurableSet_rationalActive (D E : S → LSCMetric X)
    (hD : Measurable D) (w : C(X, ℝ)) {U : Set X} (hU : IsOpen U)
    (hIE : WeightedInternalEvaluationInput E w U) (b c1 : ℝ) :
    MeasurableSet {z : S × C(unitInterval, X) |
      RationalActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric w U b c1
        (IccExtend zero_le_one z.2)} := by
  unfold RationalActiveInterval
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro r
  have hev (t : ℝ) : Measurable (fun z : S × C(unitInterval, X) =>
      IccExtend zero_le_one z.2 t) :=
    (show Continuous (fun P : C(unitInterval, X) => P (projIcc 0 1 zero_le_one t))
      from continuous_eval_const _).measurable.comp measurable_snd
  have hlen : Measurable (fun z : S × C(unitInterval, X) =>
      (D z.1).toExtMetric.weightedLen w (IccExtend zero_le_one z.2) q r) :=
    by
      have hdata : Measurable (fun z : S × C(unitInterval, X) => (D z.1, z.2)) :=
        (hD.comp measurable_fst).prodMk measurable_snd
      change Measurable ((fun z : LSCMetric X × C(unitInterval, X) =>
        z.1.toExtMetric.weightedLen w (IccExtend zero_le_one z.2) q r) ∘
        (fun z : S × C(unitInterval, X) => (D z.1, z.2)))
      exact (measurable_weightedPathLength w q r).comp hdata
  have hcost : Measurable (fun z : S × C(unitInterval, X) =>
      (E z.1).toExtMetric.weightedDistOn w U
        (IccExtend zero_le_one z.2 q, IccExtend zero_le_one z.2 r)) :=
    by
      have hdata : Measurable (fun z : S × C(unitInterval, X) =>
          (z.1, (IccExtend zero_le_one z.2 q, IccExtend zero_le_one z.2 r))) :=
        measurable_fst.prodMk ((hev q).prodMk (hev r))
      change Measurable ((fun p : S × (X × X) =>
        (E p.1).toExtMetric.weightedDistOn w U p.2) ∘
        (fun z : S × C(unitInterval, X) =>
          (z.1, (IccExtend zero_le_one z.2 q, IccExtend zero_le_one z.2 r))))
      exact hIE.comp hdata
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (((isOpen_pathImageIn hU q r).measurableSet.preimage measurable_snd).inter
      ((measurableSet_lt measurable_const hlen).inter
        (measurableSet_lt hcost (measurable_const.mul hlen))))))


/-- SV-17.20: literal finite-path admissibility is Borel on the actual local
data and curve codes. Metric-to-ambient continuity supplies the ambient
continuous weight in each metric topology, as proved upstream from bounded
metric balls. -/
theorem measurableSet_finitePathAdmissible (D : S → LSCMetric X) (hD : Measurable D)
    (w : PositiveWeight X) (hval : ∀ s, Continuous (D s).toExtMetric.val)
    {W : Set X} (hW : IsOpen W) (A : ℝ) :
    MeasurableSet {z : S × C(unitInterval, X) |
      FinitePathAdmissible (D z.1).toExtMetric w W A (IccExtend zero_le_one z.2)} := by
  have hdata : Measurable (fun z : S × C(unitInterval, X) => (D z.1, z.2)) :=
    (hD.comp measurable_fst).prodMk measurable_snd
  have hfin := measurableSet_finitePathLength.preimage hdata
  have hev (t : ℝ) : Measurable (fun z : S × C(unitInterval, X) =>
      IccExtend zero_le_one z.2 t) :=
    (show Continuous (fun P : C(unitInterval, X) => P (projIcc 0 1 zero_le_one t))
      from continuous_eval_const _).measurable.comp measurable_snd
  have hrat := hfin.inter (((hW.measurableSet.preimage (hev 0)).compl).inter
    (((hW.measurableSet.preimage (hev 1)).compl).inter
      (measurableSet_rationalPathSpanBound D hD w.toContinuousMap hW.measurableSet A)))
  convert hrat using 1
  ext z
  change (FinitePathAdmissible (D z.1).toExtMetric w W A
    (IccExtend zero_le_one z.2)) ↔ _
  unfold FinitePathAdmissible
  exact and_congr_right fun hf => and_congr_right fun _ => and_congr_right fun _ =>
    pathSpanBound_iff_rational (D z.1).toExtMetric w (w.continuous.comp (hval z.1))
      w.pos hW A (IccExtend zero_le_one z.2) z.2.continuous.Icc_extend'.continuousOn
      ((D z.1).continuousOn_of_finite_len z.2.continuous.Icc_extend'.continuousOn hf) hf.ne

/-- SV-17.20 on the required finite-path code domain: the literal real-time
active predicate is Borel. Both finiteness tests are explicit; comparability
identifies them in the application. No existential over real times remains. -/
theorem measurableSet_active_on_finite (D E : S → LSCMetric X)
    (hD : Measurable D) (hE : Measurable E) (w : PositiveWeight X)
    (hvalD : ∀ s, Continuous (D s).toExtMetric.val)
    (hvalE : ∀ s, Continuous (E s).toExtMetric.val)
    {U : Set X} (hU : IsOpen U) (hIE : WeightedInternalEvaluationInput E w U)
    (b c1 : ℝ) :
    MeasurableSet {z : S × C(unitInterval, X) |
      (D z.1).toExtMetric.len (IccExtend zero_le_one z.2) 0 1 < ∞ ∧
      (E z.1).toExtMetric.len (IccExtend zero_le_one z.2) 0 1 < ∞ ∧
      ActiveInterval (D z.1).toExtMetric (E z.1).toExtMetric w U b c1
        (IccExtend zero_le_one z.2)} := by
  have hdataD : Measurable (fun z : S × C(unitInterval, X) => (D z.1, z.2)) :=
    (hD.comp measurable_fst).prodMk measurable_snd
  have hdataE : Measurable (fun z : S × C(unitInterval, X) => (E z.1, z.2)) :=
    (hE.comp measurable_fst).prodMk measurable_snd
  have hfinD := measurableSet_finitePathLength.preimage hdataD
  have hfinE := measurableSet_finitePathLength.preimage hdataE
  have hrat := hfinD.inter (hfinE.inter
    (measurableSet_rationalActive D E hD w.toContinuousMap hU hIE b c1))
  convert hrat using 1
  ext z
  exact and_congr_right fun hfD => and_congr_right fun hfE =>
    active_interval_iff_rational (D z.1).toExtMetric (E z.1).toExtMetric w
      (w.continuous.comp (hvalD z.1)) (w.continuous.comp (hvalE z.1)) w.pos U b c1
      (IccExtend zero_le_one z.2)
      ((D z.1).continuousOn_of_finite_len z.2.continuous.Icc_extend'.continuousOn hfD)
      ((E z.1).continuousOn_of_finite_len z.2.continuous.Icc_extend'.continuousOn hfE)
      hfD.ne hfE.ne

end BorelTests
end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.measurable_pathLength
#print axioms PositiveQMetric.S17.measurable_weightedPathLength
#print axioms PositiveQMetric.S17.continuous_into_internal_of_finite_len
#print axioms PositiveQMetric.S17.active_interval_iff_rational
#print axioms PositiveQMetric.S17.pathSpanBound_iff_rational
#print axioms PositiveQMetric.S17.measurableSet_finitePathAdmissible
#print axioms PositiveQMetric.S17.measurableSet_active_on_finite
