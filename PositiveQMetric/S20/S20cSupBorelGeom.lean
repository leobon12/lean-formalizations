import PositiveQMetric.S20.S20cSupBorelBasic
import PositiveQMetric.S18.AssemblyMeasurable

/-!
# S20c-SupBorel, geometric and measurable ingredients

* `s20sb_measurableSet_clear`, `s20sb_measurableSet_ptClear`: the clearance tests of PR-SV-20's
  certificates are relatively open in the code class (from `forbm_usc`/`forbp_usc`/`trace_usc`),
  hence Borel.
* `s20sb_markClear_iff`, `s20sb_disjoint_iff`: the clearance of a continuous mark from a trace and
  the disjointness of a tube from a portion of a mark are read off at rational times.
* `s20sb_adm_tubes`, `s20sb_certCost_le_iff`: admissible certificates may be shrunk to tubes of a
  countable family at arbitrarily small extra cost, so the sublevel test of the certified cost is a
  countable condition.
* `s20sb_internal_eq_intF`, `s20sb_measurable_intF`: for a Borel rule, internal distances in an open
  set are, wherever the metric topology is finer than the Euclidean one, a jointly Borel function of
  the field and the two endpoints (exhaustion by finite unions of closed balls and Lemma A.2,
  `Appendix.lemmaA2_compact_internal_measurable`).
* `s20sb_len_eq`, `s20sb_measurable_gridLen`: mark lengths through uniform grids, jointly Borel.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly

local instance s20sbLSCSecondCountable (d : ℕ) : SecondCountableTopology (LSCMetric (Space d)) :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

/-! ### Clearance tests -/

/-- **The tube clearance test is Borel in the code** (relatively open in the class `Env`, by the
upper semicontinuity of the forbidden traces near the routing region). -/
theorem s20sb_measurableSet_clear {Ob : Type*} [TopologicalSpace Ob] [MeasurableSpace Ob]
    [OpensMeasurableSpace Ob] {d : ℕ} {Env : Set Ob} (hEnv : MeasurableSet Env)
    {Ω : Set (Space d)} {F : Ob → Set (Space d)} {margin : ℝ} (hmargin : 0 < margin)
    (hu : ∀ o ∈ Env, ∀ δ > 0, ∀ᶠ o' in 𝓝[Env] o, ∀ x ∈ F o',
      (∃ y ∈ F o, dist x y < δ) ∨ ∀ z ∈ Ω, margin ≤ dist x z)
    {T : Set (Space d)} (hT : T ⊆ Ω) :
    MeasurableSet {o | o ∈ Env ∧ ∃ δ > 0, ∀ x ∈ T, ∀ y ∈ F o, δ ≤ dist x y} := by
  refine s20sb_measurableSet_of_relOpen hEnv (fun o ho => ho.1) ?_
  rintro o ⟨hoE, δ, hδ, hcl⟩
  have hη : 0 < min δ margin / 2 := half_pos (lt_min hδ hmargin)
  filter_upwards [hu o hoE _ hη, self_mem_nhdsWithin] with o' hu' ho'
  refine ⟨ho', min δ margin / 2, hη, fun x hx y' hy' => ?_⟩
  have h1 : min δ margin ≤ δ := min_le_left _ _
  have h2 : min δ margin ≤ margin := min_le_right _ _
  rcases hu' y' hy' with ⟨y, hy, hyy⟩ | hfar
  · have := hcl x hx y hy
    have htri := dist_triangle x y' y
    linarith
  · have := hfar x (hT hx)
    rw [dist_comm] at this
    linarith

/-- The tube clearance test, guarded by the inclusion of the tube in the routing region. -/
theorem s20sb_measurableSet_clear' {Ob : Type*} [TopologicalSpace Ob] [MeasurableSpace Ob]
    [OpensMeasurableSpace Ob] {d : ℕ} {Env : Set Ob} (hEnv : MeasurableSet Env)
    {Ω : Set (Space d)} {F : Ob → Set (Space d)} {margin : ℝ} (hmargin : 0 < margin)
    (hu : ∀ o ∈ Env, ∀ δ > 0, ∀ᶠ o' in 𝓝[Env] o, ∀ x ∈ F o',
      (∃ y ∈ F o, dist x y < δ) ∨ ∀ z ∈ Ω, margin ≤ dist x z)
    (T : Set (Space d)) :
    MeasurableSet {o | T ⊆ Ω ∧ o ∈ Env ∧ ∃ δ > 0, ∀ x ∈ T, ∀ y ∈ F o, δ ≤ dist x y} := by
  by_cases hT : T ⊆ Ω
  · simpa only [hT, true_and] using s20sb_measurableSet_clear hEnv hmargin hu hT
  · simp only [hT, false_and, ofPred_false, MeasurableSet.empty]

/-- **The point clearance test is jointly Borel** in the point and the code (relatively open in
`Ω × Env`, by the upper semicontinuity of the traces near the routing region). -/
theorem s20sb_measurableSet_ptClear {Ob : Type*} [TopologicalSpace Ob] [MeasurableSpace Ob]
    [OpensMeasurableSpace Ob] [SecondCountableTopology Ob] {d : ℕ} {Env : Set Ob}
    (hEnv : MeasurableSet Env) {Ω : Set (Space d)} (hΩ : IsOpen Ω) {F : Ob → Set (Space d)}
    {margin : ℝ}
    (hu : ∀ o ∈ Env, ∀ δ > 0, ∀ᶠ o' in 𝓝[Env] o, ∀ x ∈ F o',
      (∃ y ∈ F o, dist x y < δ) ∨ ∀ z ∈ Ω, margin ≤ dist x z)
    {δ : ℝ} (hδm : δ < margin) :
    MeasurableSet {w : Space d × Ob | w.1 ∈ Ω ∧ w.2 ∈ Env ∧
      ∃ δ' > δ, ∀ y ∈ F w.2, δ' ≤ dist w.1 y} := by
  refine s20sb_measurableSet_of_relOpen (E := Ω ×ˢ Env) (hΩ.measurableSet.prod hEnv)
    (fun w hw => ⟨hw.1, hw.2.1⟩) ?_
  rintro ⟨x, o⟩ ⟨hx, ho, δ', hδ', hcl⟩
  set η := (min δ' margin - δ) / 3 with hηdef
  have hlt : δ < min δ' margin := lt_min hδ' hδm
  have hη : 0 < η := by rw [hηdef]; linarith
  rw [nhdsWithin_prod_eq]
  have h1 : ∀ᶠ x' in 𝓝[Ω] x, x' ∈ Ω ∧ x' ∈ Metric.ball x η :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hη))
  have h2 : ∀ᶠ o' in 𝓝[Env] o, o' ∈ Env ∧ ∀ y' ∈ F o',
      (∃ y ∈ F o, dist y' y < η) ∨ ∀ z ∈ Ω, margin ≤ dist y' z :=
    eventually_mem_nhdsWithin.and (hu o ho η hη)
  filter_upwards [h1.prod_mk h2] with w hw
  obtain ⟨⟨hx', hxx⟩, ho', hu'⟩ := hw
  rw [Metric.mem_ball] at hxx
  refine ⟨hx', ho', δ + η, by linarith, fun y' hy' => ?_⟩
  have hmin1 : min δ' margin ≤ δ' := min_le_left _ _
  have hmin2 : min δ' margin ≤ margin := min_le_right _ _
  have h3 : min δ' margin = δ + 3 * η := by rw [hηdef]; ring
  rcases hu' y' hy' with ⟨y, hy, hyy⟩ | hfar
  · have := hcl y hy
    have t1 := dist_triangle x w.1 y
    have t2 := dist_triangle w.1 y' y
    rw [dist_comm] at hxx
    linarith
  · have := hfar w.1 hx'
    rw [dist_comm] at this
    linarith

/-- **The clearance of a continuous mark from a trace, at rational times.** -/
theorem s20sb_markClear_iff {d : ℕ} {Ω Tr : Set (Space d)} {m : ℝ → Space d}
    (hm : ContinuousOn m (Icc 0 1)) (hmΩ : m '' Icc 0 1 ⊆ Ω) {margin : ℝ}
    (hmargin : 0 < margin) :
    (∃ δ > 0, ∀ x ∈ m '' Icc 0 1, ∀ y ∈ Tr, δ ≤ dist x y) ↔
      ∃ δ : {δ : ℚ // 0 < (δ : ℝ) ∧ (δ : ℝ) < margin}, ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 1 →
        m q ∈ Ω ∧ ∃ δ' > ((δ : ℚ) : ℝ), ∀ y ∈ Tr, δ' ≤ dist (m q) y := by
  constructor
  · rintro ⟨δ₀, hδ₀, hcl⟩
    obtain ⟨δ, hδ1, hδ2⟩ := exists_rat_btwn (lt_min hδ₀ hmargin)
    refine ⟨⟨δ, hδ1, lt_of_lt_of_le hδ2 (min_le_right _ _)⟩, fun q hq => ?_⟩
    have hmq : m q ∈ m '' Icc 0 1 := ⟨q, Ioo_subset_Icc_self hq, rfl⟩
    exact ⟨hmΩ hmq, δ₀, lt_of_lt_of_le hδ2 (min_le_left _ _), hcl _ hmq⟩
  · intro hex
    obtain ⟨δ, hδq⟩ := hex
    refine ⟨((δ : ℚ) : ℝ), δ.2.1, ?_⟩
    rintro x ⟨t, ht, rfl⟩ y hy
    have hC : IsClosed {x : Space d | ((δ : ℚ) : ℝ) ≤ dist x y} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hrat : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 1 → m q ∈ {x : Space d | ((δ : ℚ) : ℝ) ≤ dist x y} := by
      intro q hq
      obtain ⟨-, δ', hδ', hcl⟩ := hδq q hq
      exact (le_of_lt hδ').trans (hcl y hy)
    exact s20sb_mem_of_rat zero_lt_one hm hC hrat t ht

/-- **Disjointness of an open tube from a portion of a continuous mark, at rational times.** -/
theorem s20sb_disjoint_iff {d : ℕ} {T : Set (Space d)} (hT : IsOpen T) {m : ℝ → Space d}
    {a b : ℝ} (hab : a < b) (hm : ContinuousOn m (Icc a b)) :
    Disjoint T (m '' Icc a b) ↔ ∀ q : ℚ, (q : ℝ) ∈ Ioo a b → m q ∉ T := by
  constructor
  · intro h q hq hmq
    exact disjoint_left.mp h hmq ⟨q, Ioo_subset_Icc_self hq, rfl⟩
  · intro h
    rw [disjoint_comm, disjoint_left]
    rintro x ⟨t, ht, rfl⟩
    exact s20sb_mem_of_rat hab hm hT.isClosed_compl h t ht

/-! ### Countably many tubes suffice -/

/-- A near-optimal path for an internal distance in an open set lies in a tube of the countable
family inside the open set. -/
theorem s20sb_shrink_tube {d : ℕ} (E : ExtMetric (Space d)) (hE : Continuous E.val)
    {T : Set (Space d)} (hT : IsOpen T) {x y : Space d} (hx : x ∈ T) (hy : y ∈ T) {c : ℝ≥0∞}
    (h : E.internal T (⟨x, hx⟩, ⟨y, hy⟩) < c) :
    ∃ s : S20sbTubeIx (Space d), s20sbTube s ⊆ T ∧ ∃ (hx' : x ∈ s20sbTube s)
      (hy' : y ∈ s20sbTube s), E.internal (s20sbTube s) (⟨x, hx'⟩, ⟨y, hy'⟩) < c := by
  obtain ⟨P, hPT, hPlen⟩ := s20_path_of_internal_lt E hx hy h
  have hK : IsCompact (range (E.val ∘ P)) := isCompact_range (hE.comp P.continuous)
  obtain ⟨s, hKs, hsT⟩ := s20sb_exists_tube hK hT (by rintro _ ⟨t, rfl⟩; exact hPT t)
  have hx' : x ∈ s20sbTube s := hKs ⟨0, by simp⟩
  have hy' : y ∈ s20sbTube s := hKs ⟨1, by simp⟩
  refine ⟨s, hsT, hx', hy', lt_of_le_of_lt ?_ hPlen⟩
  exact internalEDist_le_pathLength P fun t => ⟨E.val (P t), hKs ⟨t, rfl⟩, rfl⟩

/-- **An admissible certificate can be shrunk to tubes of the countable family** at an arbitrarily
small extra cost (paper text 4771–4772, "countably many pairs of disjoint rational tubes"). -/
theorem s20sb_adm_tubes {d : ℕ} {E : ExtMetric (Space d)} (hE : Continuous E.val)
    {Ω : Set (Space d)} {Ob : Type*} [TopologicalSpace Ob] {Fib : Set Ob}
    (F : S20ObstacleFamily E Ω Ob Fib) (Mk : S20MarkCatalog E Ω Ob Fib F.Tr)
    {c : F.Cert Mk} {o : Ob} (hc : F.Adm Mk c o) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₁ s₂ : S20sbTubeIx (Space d), F.Adm Mk (c.1, s20sbTube s₁, s20sbTube s₂) o ∧
      F.cost Mk (c.1, s20sbTube s₁, s20sbTube s₂) o < F.cost Mk c o + ε := by
  obtain ⟨hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂, hm₁, hm₂, ⟨δ₁, hδ₁, hcl₁⟩, ⟨δ₂, hδ₂, hcl₂⟩, hcl₃, h₁, h₂,
    h₃, h₄, hf₁, hf₂⟩ := hc
  have he : ENNReal.ofReal (ε / 3) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨s₁, hs₁, ha₁, hb₁, hI₁⟩ := s20sb_shrink_tube E hE hT₁ h₁ h₃
    (ENNReal.lt_add_right hf₁.ne he)
  obtain ⟨s₂, hs₂, ha₂, hb₂, hI₂⟩ := s20sb_shrink_tube E hE hT₂ h₄ h₂
    (ENNReal.lt_add_right hf₂.ne he)
  have hfin : ∀ {a b : ℝ≥0∞}, a < ⊤ → b < a + ENNReal.ofReal (ε / 3) →
      b.toReal ≤ a.toReal + ε / 3 := by
    intro a b ha hb
    have hlt : a + ENNReal.ofReal (ε / 3) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ha.ne, ENNReal.ofReal_ne_top⟩
    have := ENNReal.toReal_mono hlt hb.le
    rwa [ENNReal.toReal_add ha.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨s₁, s₂, ⟨s20sb_isOpen_tube s₁, s20sb_isOpen_tube s₂, hs₁.trans hT₁Ω, hs₂.trans hT₂Ω,
    hT₁₂.mono hs₁ hs₂, hm₁.mono_left hs₁, hm₂.mono_left hs₂,
    ⟨δ₁, hδ₁, fun x hx => hcl₁ x (hs₁ hx)⟩, ⟨δ₂, hδ₂, fun x hx => hcl₂ x (hs₂ hx)⟩, hcl₃,
    ha₁, hb₂, hb₁, ha₂, hI₁.trans ?_, hI₂.trans ?_⟩, ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨hf₁, ENNReal.ofReal_lt_top⟩
  · exact ENNReal.add_lt_top.mpr ⟨hf₂, ENNReal.ofReal_lt_top⟩
  · rw [F.cost_eq Mk _ o ha₁ hb₂ hb₁ ha₂, F.cost_eq Mk c o h₁ h₂ h₃ h₄]
    have t1 := hfin hf₁ hI₁
    have t2 := hfin hf₂ hI₂
    linarith

/-- **The sublevel test of the certified cost is a countable condition.** -/
theorem s20sb_certCost_le_iff {d : ℕ} {E : ExtMetric (Space d)} (hE : Continuous E.val)
    {Ω : Set (Space d)} {Ob : Type*} [TopologicalSpace Ob] {Fib : Set Ob}
    (F : S20ObstacleFamily E Ω Ob Fib) (Mk : S20MarkCatalog E Ω Ob Fib F.Tr) (o : Ob) (K : ℝ) :
    ((∃ c, F.Adm Mk c o) ∧ F.certifiedCost Mk o ≤ K) ↔
      ∀ n : ℕ, ∃ (j : Mk.ι) (s₁ s₂ : S20sbTubeIx (Space d)),
        F.Adm Mk (j, s20sbTube s₁, s20sbTube s₂) o ∧
        F.cost Mk (j, s20sbTube s₁, s20sbTube s₂) o < K + 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨hne, hK⟩ n
    have hε : 0 < 1 / ((n : ℝ) + 1) / 2 := by positivity
    obtain ⟨c, hc, hlt⟩ := s20_exists_cert_lt (cost := F.cost Mk) hne hε
    obtain ⟨s₁, s₂, hadm, hcost⟩ := s20sb_adm_tubes hE F Mk hc hε
    refine ⟨c.1, s₁, s₂, hadm, ?_⟩
    have : s20CertifiedCost (F.Adm Mk) (F.cost Mk) o ≤ K := hK
    linarith
  · intro h
    obtain ⟨j, s₁, s₂, hadm, -⟩ := h 0
    refine ⟨⟨_, hadm⟩, le_of_forall_pos_lt_add fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, s₁, s₂, hadm, hcost⟩ := h n
    have := s20_certifiedCost_le (F.cost_nonneg Mk) hadm
    change s20CertifiedCost (F.Adm Mk) (F.cost Mk) o < K + ε
    linarith

/-! ### Internal distances with moving endpoints -/

/-- The index type of the compact exhausting sets: finite sets of (centre index, rational
radius). -/
abbrev S20sbBallIx := Finset (ℕ × ℚ)

/-- A finite union of closed balls centred on the dense sequence, with rational radii. -/
def s20sbBalls {d : ℕ} (s : S20sbBallIx) : Set (Space d) :=
  ⋃ q ∈ s, Metric.closedBall (TopologicalSpace.denseSeq (Space d) q.1) (q.2 : ℝ)

theorem s20sb_isCompact_balls {d : ℕ} (s : S20sbBallIx) : IsCompact (s20sbBalls (d := d) s) :=
  s.finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

/-- A compact subset of an open set lies in a finite union of such closed balls inside the open
set. -/
theorem s20sb_exists_balls {d : ℕ} {C U : Set (Space d)} (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) : ∃ s : S20sbBallIx, C ⊆ s20sbBalls s ∧ s20sbBalls s ⊆ U := by
  classical
  let ι := {q : ℕ × ℚ //
    Metric.closedBall (TopologicalSpace.denseSeq (Space d) q.1) (q.2 : ℝ) ⊆ U}
  have hcov : C ⊆ ⋃ i : ι,
      Metric.ball (TopologicalSpace.denseSeq (Space d) i.1.1) (i.1.2 : ℝ) := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hCU hx)
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp
      (TopologicalSpace.denseRange_denseSeq (Space d)) x (ε / 4) (by positivity)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    refine mem_iUnion.mpr ⟨⟨(n, r), fun z hz => hball ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      have := dist_triangle z (TopologicalSpace.denseSeq (Space d) n) x
      rw [dist_comm x] at hn
      simp only at hz
      linarith
    · rw [Metric.mem_ball]
      simp only
      linarith
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcov
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨i.1, Finset.mem_image_of_mem _ hi, Metric.ball_subset_closedBall hxi⟩
  · intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    exact i.2 hxq

/-- **Exhaustion**: where the metric topology is finer than the Euclidean one, the internal
distance in an open set is the infimum of the internal distances in the finite unions of closed
balls inside it. -/
theorem s20sb_internal_eq_iInf {d : ℕ} (E : ExtMetric (Space d)) (hE : Continuous E.val)
    {T : Set (Space d)} (hT : IsOpen T) {x y : Space d} (hx : x ∈ T) (hy : y ∈ T) :
    E.internal T (⟨x, hx⟩, ⟨y, hy⟩) =
      ⨅ s : {s : S20sbBallIx // s20sbBalls (d := d) s ⊆ T},
        internalEDist (E.pt '' s20sbBalls s.1) (E.pt x) (E.pt y) := by
  apply le_antisymm
  · exact le_iInf fun s => internalEDist_anti (image_mono s.2) _ _
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨P, hPT, hPlen⟩ := s20_path_of_internal_lt E hx hy hlt
    have hK : IsCompact (range (E.val ∘ P)) := isCompact_range (hE.comp P.continuous)
    obtain ⟨s, hKs, hsT⟩ := s20sb_exists_balls hK hT (by rintro _ ⟨t, rfl⟩; exact hPT t)
    have h1 : internalEDist (E.pt '' s20sbBalls s) (E.pt x) (E.pt y) ≤ pathLength P :=
      internalEDist_le_pathLength P fun t => ⟨E.val (P t), hKs ⟨t, rfl⟩, rfl⟩
    exact lt_irrefl _ ((iInf_le (fun s : {s : S20sbBallIx // s20sbBalls (d := d) s ⊆ T} =>
      internalEDist (E.pt '' s20sbBalls s.1) (E.pt x) (E.pt y)) ⟨s, hsT⟩).trans_lt
        (h1.trans_lt hPlen))

/-- The internal distance read in the tested metric of Lemma A.2. -/
theorem s20sb_internalEDist_eq_tested {d : ℕ} (D : LSCMetric (Space d)) (K : Set (Space d))
    (x y : Space d) :
    internalEDist (D.toExtMetric.pt '' K) (D.toExtMetric.pt x) (D.toExtMetric.pt y) =
      Appendix.testedInternalDistance (lscEMetric D) K x y := by
  unfold Appendix.testedInternalDistance
  have hset : (D.toExtMetric.pt '' K : Set D.toExtMetric.Space) =
      (Appendix.ambientPoint ⁻¹' K : Set (Appendix.TestedMetricSpace (lscEMetric D))) :=
    Set.image_id K
  rw [hset]
  rfl

/-- **The jointly Borel version of the internal distance in a set** (`(g, x, y)`). -/
def s20sbIntF {p : Parameters} (D : Rule p) (T : Set (Space p.d))
    (q : Distribution p.d × Space p.d × Space p.d) : ℝ≥0∞ :=
  ⨅ s : {s : S20sbBallIx // s20sbBalls (d := p.d) s ⊆ T},
    Appendix.testedInternalDistance (lscEMetric (D q.1)) (s20sbBalls s.1) q.2.1 q.2.2

theorem s20sb_measurable_intF {p : Parameters} {D : Rule p} (hD : BorelRule D)
    (T : Set (Space p.d)) : Measurable (s20sbIntF D T) := by
  have hm : LowerSemicontinuous (fun q : LSCMetric (Space p.d) × (Space p.d × Space p.d) =>
      Appendix.testedDistance (lscEMetric q.1) q.2.1 q.2.2) :=
    (s18_lowerSemicontinuous_eval p.d).comp continuous_id
  have hK : ∀ s : {s : S20sbBallIx // s20sbBalls (d := p.d) s ⊆ T},
      Measurable (fun q : Distribution p.d × Space p.d × Space p.d =>
        Appendix.testedInternalDistance (lscEMetric (D q.1)) (s20sbBalls s.1) q.2.1 q.2.2) := by
    intro s
    have h := Appendix.lemmaA2_compact_internal_measurable (S := LSCMetric (Space p.d))
      (X := Space p.d) (fun M => lscEMetric M) hm (s20sb_isCompact_balls (d := p.d) s.1)
    have heq : (fun q : Distribution p.d × Space p.d × Space p.d =>
        Appendix.testedInternalDistance (lscEMetric (D q.1)) (s20sbBalls s.1) q.2.1 q.2.2) =
        (fun r : LSCMetric (Space p.d) × (Space p.d × Space p.d) =>
          Appendix.testedInternalDistance (lscEMetric r.1) (s20sbBalls s.1) r.2.1 r.2.2) ∘
          (fun q : Distribution p.d × Space p.d × Space p.d => (D q.1, q.2)) := rfl
    rw [heq]
    exact h.comp (((s18_measurable_rule hD).comp measurable_fst).prodMk measurable_snd)
  exact Measurable.iInf hK

/-- **Internal distances in an open set, with moving endpoints**, agree with the jointly Borel
version wherever the metric topology is finer than the Euclidean one. -/
theorem s20sb_internal_eq_intF {p : Parameters} (D : Rule p) {g : Distribution p.d}
    (hE : Continuous (D g).toExtMetric.val) {T : Set (Space p.d)} (hT : IsOpen T)
    {x y : Space p.d} (hx : x ∈ T) (hy : y ∈ T) :
    (D g).toExtMetric.internal T (⟨x, hx⟩, ⟨y, hy⟩) = s20sbIntF D T (g, x, y) := by
  rw [s20sb_internal_eq_iInf _ hE hT hx hy]
  unfold s20sbIntF
  exact iInf_congr fun s => s20sb_internalEDist_eq_tested (D g) _ x y

/-! ### Mark lengths -/

/-- The grid length `sup_N ∑_k E(m((k+1)/(N+1)), m(k/(N+1)))` of a curve. -/
def s20sbGridLen {α : Type*} (E : ExtMetric α) (m : ℝ → α) : ℝ≥0∞ :=
  ⨆ N : ℕ, ∑ k ∈ Finset.range (N + 1), E (m (s20sbGrid N (k + 1)), m (s20sbGrid N k))

/-- The length of a curve of an extended metric on `[0, 1]` is its grid length. -/
theorem s20sb_len_eq {α : Type*} (E : ExtMetric α) {m : ℝ → α} (hm : E.IsCurve m 0 1) :
    E.len m 0 1 = s20sbGridLen E m := by
  unfold ExtMetric.len
  rw [s20sb_curveLength_eq_iSup_grid hm.2]
  rfl

/-- The grid length of a jointly Borel family of curves, in a Borel rule, is Borel. -/
theorem s20sb_measurable_gridLen {p : Parameters} {D : Rule p} (hD : BorelRule D)
    {M : Distribution p.d → ℝ → Space p.d}
    (hM : Measurable (fun q : Distribution p.d × ℝ => M q.1 q.2)) :
    Measurable (fun g => s20sbGridLen (D g).toExtMetric (M g)) := by
  have hpt : ∀ t : ℝ, Measurable (fun g => M g t) := fun t =>
    hM.comp (measurable_id.prodMk measurable_const)
  refine Measurable.iSup fun N => Finset.measurable_sum _ fun k _ => ?_
  exact (s18_measurable_eval_rule hD).comp (measurable_id.prodMk ((hpt _).prodMk (hpt _)))

end PositiveQMetric
