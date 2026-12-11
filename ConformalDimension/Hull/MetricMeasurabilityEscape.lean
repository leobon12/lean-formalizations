import ConformalDimension.Hull.MetricMeasurabilityBasic

/-!
# The escape level is a Borel function of `(D, y, p)` (packet PC5, item 1, part 2)

Blueprint C §C.5.1.1, redone for the escape-level hulls of ruling C9. The component characterization of the blueprint
(Lemma M1, Šura-Bura) is not needed: escape levels have a direct countable description.

**Polygonal chains.** For `l = [i₁, …, i_m] : List ℕ`, `polyOK F p l` says that the polygon
`p → q_{i₁} → ⋯ → q_{i_m}` through points of the fixed dense sequence `q = dseq d` lies in `F`; `polyEnd p l` is its
endpoint.

**Characterization** (`mem_escGt_iff`). For a proper `D` and every `c : ℝ`,
`c < e^D_y(p)` iff there are a rational `c' > c`, `n : ℕ` and a list `l` with
* (far) `c' ≤ D(y, z)` whenever `|z − y| ≥ n`,
* (chain) the polygon of `l` from `p` stays in `{c' ≤ D(y, ·)}` and ends at Euclidean distance `≥ n` from `y`.

"⇐" holds for every `D` (`le_escLevel_of_polyOK`: E7(a) at the end of the polygon, then E2 backwards along the
segments). "⇒" uses an escape path `γ` with `lev_y γ > c'' > c'`, the bound (far) from properness, and a clopen
argument on the connected set `γ([0, T])` inside the open set `{c'' < D(y, ·)}` (`mem_escGt_of_lt`).

**Borel structure.** For fixed `c', n, l` the conditions (far) and (chain) are closed in `(D, y, p)` (intersections of
closed conditions `c' ≤ D(y, z)` over `z`, resp. over the points of the segments); `escGt c` is a countable union of
such sets (`measurableSet_escGt`). Hence `(D, y, p) ↦ e^D_y(p)`, set to `0` off the proper metrics, is Borel
(`measurable_escLevelM`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Polygonal chains through the dense sequence -/

/-- The polygon `p → dseq i₁ → ⋯ → dseq i_m` (for `l = [i₁, …, i_m]`) lies in `F`. -/
def polyOK (F : Set (Rd d)) : Rd d → List ℕ → Prop
  | _, [] => True
  | p, i :: l => segment ℝ p (dseq d i) ⊆ F ∧ polyOK F (dseq d i) l

/-- The endpoint of the polygon `p → dseq i₁ → ⋯ → dseq i_m`. -/
def polyEnd : Rd d → List ℕ → Rd d
  | p, [] => p
  | _, i :: l => polyEnd (dseq d i) l

@[simp] theorem polyOK_nil (F : Set (Rd d)) (p : Rd d) : polyOK F p [] := trivial

@[simp] theorem polyOK_cons (F : Set (Rd d)) (p : Rd d) (i : ℕ) (l : List ℕ) :
    polyOK F p (i :: l) ↔ segment ℝ p (dseq d i) ⊆ F ∧ polyOK F (dseq d i) l := Iff.rfl

@[simp] theorem polyEnd_nil (p : Rd d) : polyEnd p [] = p := rfl

@[simp] theorem polyEnd_cons (p : Rd d) (i : ℕ) (l : List ℕ) : polyEnd p (i :: l) = polyEnd (dseq d i) l := rfl

theorem polyOK_mono {F G : Set (Rd d)} (hFG : F ⊆ G) :
    ∀ (l : List ℕ) (p : Rd d), polyOK F p l → polyOK G p l
  | [], _, _ => trivial
  | i :: l, _, ⟨hs, hl⟩ => ⟨hs.trans hFG, polyOK_mono hFG l (dseq d i) hl⟩

theorem polyOK_append_singleton (F : Set (Rd d)) (k : ℕ) :
    ∀ (l : List ℕ) (p : Rd d),
      polyOK F p (l ++ [k]) ↔ polyOK F p l ∧ segment ℝ (polyEnd p l) (dseq d k) ⊆ F
  | [], p => by simp
  | i :: l, p => by
      simp only [List.cons_append, polyOK_cons, polyEnd_cons, polyOK_append_singleton F k l (dseq d i)]
      tauto

theorem polyEnd_append_singleton (k : ℕ) : ∀ (l : List ℕ) (p : Rd d), polyEnd p (l ++ [k]) = dseq d k
  | [], _ => rfl
  | i :: l, _ => polyEnd_append_singleton k l (dseq d i)

/-! ### Soundness: a polygon to the far region bounds the escape level from below (every `D`) -/

/-- The segment path `s ↦ p + s (q − p)`. -/
theorem segment_mem_of_mem_Icc {p q : Rd d} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    p + s • (q - p) ∈ segment ℝ p q := by
  rw [segment_eq_image']; exact ⟨s, hs, rfl⟩

/-- E2 along one segment: if `[p, q] ⊆ {c ≤ D(y, ·)}` and `c ≤ e_y(q)`, then `c ≤ e_y(p)`. -/
theorem le_escLevel_of_segment (D : ContMetric d) (F : Filter (Rd d)) {y p q : Rd d} {c : ℝ}
    (hseg : segment ℝ p q ⊆ {z | c ≤ D.1 (y, z)}) (hq : c ≤ escLevel D F y q) : c ≤ escLevel D F y p := by
  have h := min_le_escLevel_of_continuousOn D F y (π := fun s : ℝ => p + s • (q - p)) zero_le_one
    (by fun_prop : Continuous fun s : ℝ => p + s • (q - p)).continuousOn
    (fun s hs => hseg (segment_mem_of_mem_Icc hs))
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h
  rwa [min_eq_left hq] at h

/-- **Soundness.** If `c ≤ D(y, ·)` on `{|· − y| ≥ n}` and the polygon of `l` from `p` stays in `{c ≤ D(y, ·)}` and
ends in `{|· − y| ≥ n}`, then `c ≤ e^D_y(p)`. No standing hypothesis is needed. -/
theorem le_escLevel_of_polyOK (D : ContMetric d) {y : Rd d} {c n : ℝ}
    (hfar : ∀ z, n ≤ ‖z - y‖ → c ≤ D.1 (y, z)) :
    ∀ (l : List ℕ) (p : Rd d), polyOK {z | c ≤ D.1 (y, z)} p l → n ≤ ‖polyEnd p l - y‖ →
      c ≤ escLevel D (cocompact (Rd d)) y p
  | [], _, _, hn => le_escLevel_cocompact D fun q hq => hfar q (hn.trans hq)
  | i :: l, _, ⟨hseg, hl⟩, hn =>
      le_escLevel_of_segment D _ hseg (le_escLevel_of_polyOK D hfar l (dseq d i) hl hn)

/-! ### The Borel sets `escGt c` -/

/-- The countable description of `{c < e^D_y(p)}` (exact on proper metrics, `mem_escGt_iff`). Points are
`q = (D, y, p)`. -/
def escGt (c : ℝ) : Set (ContMetric d × Rd d × Rd d) :=
  {q | ∃ c' : ℚ, c < c' ∧ ∃ n : ℕ, (∀ z, (n : ℝ) ≤ ‖z - q.2.1‖ → (c' : ℝ) ≤ q.1.1 (q.2.1, z)) ∧
    ∃ l : List ℕ, polyOK {z | (c' : ℝ) ≤ q.1.1 (q.2.1, z)} q.2.2 l ∧ (n : ℝ) ≤ ‖polyEnd q.2.2 l - q.2.1‖}

/-- Soundness: `escGt c ⊆ {c < e}` for every metric. -/
theorem lt_escLevel_of_mem_escGt {D : ContMetric d} {y p : Rd d} {c : ℝ}
    (h : ((D, y, p) : ContMetric d × Rd d × Rd d) ∈ escGt c) : c < escLevel D (cocompact (Rd d)) y p := by
  obtain ⟨c', hcc', n, hfar, l, hl, hn⟩ := h
  exact hcc'.trans_le (le_escLevel_of_polyOK D hfar l p hl hn)

/-- **Completeness** for proper metrics: `{c < e} ⊆ escGt c`. -/
theorem mem_escGt_of_lt (D : ContMetric d) [ProperSpace D.Space] {y p : Rd d} {c : ℝ}
    (h : c < escLevel D (cocompact (Rd d)) y p) : ((D, y, p) : ContMetric d × Rd d × Rd d) ∈ escGt c := by
  rcases lt_or_ge c 0 with hc | hc
  · obtain ⟨c', hcc', hc'0⟩ := exists_rat_btwn hc
    refine ⟨c', hcc', 0, fun z _ => hc'0.le.trans (D.nonneg _ _), [], trivial, by simp⟩
  obtain ⟨c', hcc', hc'e⟩ := exists_rat_btwn h
  obtain ⟨c'', hc'c'', hc''e⟩ := exists_between hc'e
  have hc''0 : 0 ≤ c'' := hc.trans (hcc'.trans hc'c'').le
  obtain ⟨γ, hγ, hlev⟩ := exists_lev_gt D hc''0 hc''e
  obtain ⟨R, hR⟩ := exists_lt_metric_of_norm_ge D y (c' : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ⟨c', hcc', n, fun z hz => (hR z (hn.trans hz)).le, ?_⟩
  -- the open set `O` and the escape path inside it
  set O : Set (Rd d) := {z | c'' < D.1 (y, z)} with hOdef
  have hO : IsOpen O := isOpen_lt continuous_const (D.continuous_apply.comp (continuous_const.prodMk continuous_id))
  have hγO : ∀ t : ℝ, 0 ≤ t → γ t ∈ O := fun t ht => hlev.trans_le (lev_le D ht)
  have hγ0 : γ 0 = p := hγ.1
  -- a time `T ≥ 0` with `|γ T − y| ≥ n + 1`
  have htend := (tendsto_cocompact_iff_norm y).1 hγ.2
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((tendsto_atTop.1 htend) ((n : ℝ) + 1))
  set T := max T₀ 0
  have hT : (n : ℝ) + 1 ≤ ‖γ T - y‖ := hT₀ T (le_max_left _ _)
  -- the reachable set `W`
  set W : Set (Rd d) := {z | ∃ l : List ℕ, polyOK O p l ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    Metric.ball (polyEnd p l) ε ⊆ O ∧ z ∈ Metric.ball (polyEnd p l) ε} with hWdef
  have hW : IsOpen W := by
    refine isOpen_iff_forall_mem_open.2 fun z hz => ?_
    obtain ⟨l, hl, ε, hε, hε1, hball, hz⟩ := hz
    exact ⟨Metric.ball (polyEnd p l) ε, fun w hw => ⟨l, hl, ε, hε, hε1, hball, hw⟩, Metric.isOpen_ball, hz⟩
  have hOW : IsOpen (O \ W) := by
    refine isOpen_iff_forall_mem_open.2 fun z hz => ?_
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO z hz.1
    set ε := min (δ / 2) (1 / 2) with hεdef
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    refine ⟨Metric.ball z ε, fun z' hz' => ⟨hδO (Metric.ball_subset_ball (by
      have := min_le_left (δ / 2) (1 / 2); linarith) hz'), fun hz'W => hz.2 ?_⟩, Metric.isOpen_ball,
      Metric.mem_ball_self hε⟩
    obtain ⟨l, hl, ε', hε', hε'1, hball', hz''⟩ := hz'W
    obtain ⟨k, hk⟩ := exists_dseq_mem (Metric.isOpen_ball.inter Metric.isOpen_ball)
      (⟨z', hz', hz''⟩ : (Metric.ball z ε ∩ Metric.ball (polyEnd p l) ε').Nonempty)
    refine ⟨l ++ [k], (polyOK_append_singleton O k l p).2 ⟨hl, ?_⟩, ε, hε,
      (min_le_right _ _).trans (by norm_num), ?_, ?_⟩
    · exact ((convex_ball _ _).segment_subset (Metric.mem_ball_self hε') hk.2).trans hball'
    · rw [polyEnd_append_singleton]
      intro w hw
      refine hδO ?_
      rw [Metric.mem_ball] at hw ⊢
      have h1 := hk.1
      rw [Metric.mem_ball] at h1
      have := dist_triangle w (dseq d k) z
      have := min_le_left (δ / 2) (1 / 2)
      linarith
    · rw [polyEnd_append_singleton, Metric.mem_ball, dist_comm]
      exact hk.1
  -- the path image is preconnected, inside `O`, and meets `W` at `p`
  set S := γ '' Icc 0 T
  have hS : IsPreconnected S := isPreconnected_Icc.image _ γ.continuous.continuousOn
  have hpW : p ∈ W := by
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO p (hγ0 ▸ hγO 0 le_rfl)
    exact ⟨[], trivial, min ε 1, lt_min hε one_pos, min_le_right _ _,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hεO, Metric.mem_ball_self (lt_min hε one_pos)⟩
  have hSW : S ⊆ W := by
    refine hS.subset_left_of_subset_union hW hOW disjoint_sdiff_right ?_
      ⟨p, ⟨0, ⟨le_rfl, le_max_right _ _⟩, hγ0⟩, hpW⟩
    rintro _ ⟨t, ht, rfl⟩
    by_cases htW : γ t ∈ W
    · exact Or.inl htW
    · exact Or.inr ⟨hγO t ht.1, htW⟩
  obtain ⟨l, hl, ε, hε, hε1, -, hTl⟩ := hSW ⟨T, ⟨le_max_right _ _, le_rfl⟩, rfl⟩
  refine ⟨l, polyOK_mono (fun z hz => (show (c' : ℝ) ≤ c'' from hc'c''.le).trans hz.le) l p hl, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hTl
  have h1 : ‖γ T - y‖ ≤ ‖γ T - polyEnd p l‖ + ‖polyEnd p l - y‖ := by
    have := norm_add_le (γ T - polyEnd p l) (polyEnd p l - y)
    rwa [sub_add_sub_cancel] at this
  linarith

/-- **The characterization** of `{c < e^D_y(p)}` for proper metrics. -/
theorem mem_escGt_iff (D : ContMetric d) [ProperSpace D.Space] (y p : Rd d) (c : ℝ) :
    ((D, y, p) : ContMetric d × Rd d × Rd d) ∈ escGt c ↔ c < escLevel D (cocompact (Rd d)) y p :=
  ⟨lt_escLevel_of_mem_escGt, mem_escGt_of_lt D⟩

/-! ### Closedness of the pieces and Borel measurability -/

/-- (far) is a closed condition. -/
theorem isClosed_far {X : Type*} [TopologicalSpace X] {M : X → ContMetric d} {Y : X → Rd d}
    (hM : Continuous M) (hY : Continuous Y) (n c : ℝ) :
    IsClosed {x | ∀ z, n ≤ ‖z - Y x‖ → c ≤ (M x).1 (Y x, z)} := by
  have : {x | ∀ z, n ≤ ‖z - Y x‖ → c ≤ (M x).1 (Y x, z)} =
      ⋂ w : Rd d, {x | n ≤ ‖w‖ → c ≤ (M x).1 (Y x, Y x + w)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h w hw
      exact h (Y x + w) (by rwa [add_sub_cancel_left])
    · intro h z hz
      have := h (z - Y x) hz
      rwa [add_sub_cancel] at this
  rw [this]
  refine isClosed_iInter fun w => ?_
  by_cases hw : n ≤ ‖w‖
  · simp only [hw, true_imp_iff]
    exact isClosed_le continuous_const (Continuous.metric_eval hM hY (hY.add continuous_const))
  · simp only [hw, false_imp_iff, ofPred_true, isClosed_univ]

/-- (segment) is a closed condition. -/
theorem isClosed_segment_subset {X : Type*} [TopologicalSpace X] {M : X → ContMetric d} {Y g : X → Rd d}
    (hM : Continuous M) (hY : Continuous Y) (hg : Continuous g) (c : ℝ) (q : Rd d) :
    IsClosed {x | segment ℝ (g x) q ⊆ {z | c ≤ (M x).1 (Y x, z)}} := by
  have : {x | segment ℝ (g x) q ⊆ {z | c ≤ (M x).1 (Y x, z)}} =
      ⋂ s ∈ Icc (0 : ℝ) 1, {x | c ≤ (M x).1 (Y x, g x + s • (q - g x))} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, segment_eq_image', image_subset_iff]
    exact ⟨fun h s hs => h hs, fun h s hs => h s hs⟩
  rw [this]
  exact isClosed_biInter fun s _ => isClosed_le continuous_const
    (Continuous.metric_eval hM hY (hg.add ((continuous_const.sub hg).const_smul s)))

/-- (chain) is a closed condition, for every list and every continuous starting point. -/
theorem isClosed_chain {X : Type*} [TopologicalSpace X] {M : X → ContMetric d} {Y : X → Rd d}
    (hM : Continuous M) (hY : Continuous Y) (n c : ℝ) :
    ∀ (l : List ℕ) {g : X → Rd d}, Continuous g →
      IsClosed {x | polyOK {z | c ≤ (M x).1 (Y x, z)} (g x) l ∧ n ≤ ‖polyEnd (g x) l - Y x‖}
  | [], g, hg => by
      simp only [polyOK_nil, polyEnd_nil, true_and]
      exact isClosed_le continuous_const (hg.sub hY).norm
  | i :: l, g, hg => by
      have h1 := isClosed_segment_subset hM hY hg c (dseq d i)
      have h2 := isClosed_chain hM hY n c l (g := fun _ => dseq d i) continuous_const
      have : {x | polyOK {z | c ≤ (M x).1 (Y x, z)} (g x) (i :: l) ∧ n ≤ ‖polyEnd (g x) (i :: l) - Y x‖} =
          {x | segment ℝ (g x) (dseq d i) ⊆ {z | c ≤ (M x).1 (Y x, z)}} ∩
            {x | polyOK {z | c ≤ (M x).1 (Y x, z)} (dseq d i) l ∧ n ≤ ‖polyEnd (dseq d i) l - Y x‖} := by
        ext x; simp only [mem_ofPred_eq, mem_inter_iff, polyOK_cons, polyEnd_cons, and_assoc]
      rw [this]
      exact h1.inter h2

/-- **`escGt c` is Borel** (a countable union of closed sets). -/
theorem measurableSet_escGt (c : ℝ) : MeasurableSet (escGt (d := d) c) := by
  have hM : Continuous fun q : ContMetric d × Rd d × Rd d => q.1 := continuous_fst
  have hY : Continuous fun q : ContMetric d × Rd d × Rd d => q.2.1 := continuous_fst.comp continuous_snd
  have hP : Continuous fun q : ContMetric d × Rd d × Rd d => q.2.2 := continuous_snd.comp continuous_snd
  have : escGt (d := d) c = ⋃ c' : ℚ, ⋃ (_ : c < c'), ⋃ n : ℕ, ⋃ l : List ℕ,
      ({q : ContMetric d × Rd d × Rd d | ∀ z, (n : ℝ) ≤ ‖z - q.2.1‖ → (c' : ℝ) ≤ q.1.1 (q.2.1, z)} ∩
        {q | polyOK {z | (c' : ℝ) ≤ q.1.1 (q.2.1, z)} q.2.2 l ∧ (n : ℝ) ≤ ‖polyEnd q.2.2 l - q.2.1‖}) := by
    ext q
    constructor
    · rintro ⟨c', hc, n, hfar, l, hl, hn⟩
      exact mem_iUnion.2 ⟨c', mem_iUnion.2 ⟨hc, mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨l, hfar, hl, hn⟩⟩⟩⟩
    · intro h
      simp only [mem_iUnion] at h
      obtain ⟨c', hc, n, l, hfar, hl, hn⟩ := h
      exact ⟨c', hc, n, hfar, l, hl, hn⟩
  rw [this]
  refine MeasurableSet.iUnion fun c' => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun l => ?_
  exact ((isClosed_far hM hY (n : ℝ) (c' : ℝ)).inter (isClosed_chain hM hY (n : ℝ) (c' : ℝ) l hP)).measurableSet

/-! ### The escape level as a Borel function -/

/-- The escape level `e^D_y(p)` as a function of `q = (D, y, p)`, set to `0` off the proper metrics. -/
def escLevelM (q : ContMetric d × Rd d × Rd d) : ℝ :=
  (properSet d ×ˢ (univ : Set (Rd d × Rd d))).indicator
    (fun q : ContMetric d × Rd d × Rd d => escLevel q.1 (cocompact (Rd d)) q.2.1 q.2.2) q

theorem escLevelM_eq (D : ContMetric d) [hP : ProperSpace D.Space] (y p : Rd d) :
    escLevelM ((D, y, p) : ContMetric d × Rd d × Rd d) = escLevel D (cocompact (Rd d)) y p :=
  Set.indicator_of_mem (show ((D, y, p) : ContMetric d × Rd d × Rd d) ∈ properSet d ×ˢ univ from ⟨hP, trivial⟩) _

theorem measurableSet_properSet_prod {β : Type*} [MeasurableSpace β] :
    MeasurableSet (properSet d ×ˢ (univ : Set β)) :=
  measurableSet_properSet.prod MeasurableSet.univ

/-- **The escape level is Borel in `(D, y, p)`** on the proper metrics (value `0` elsewhere). -/
theorem measurable_escLevelM : Measurable (escLevelM (d := d)) := by
  refine measurable_indicator_of_superlevel measurableSet_properSet_prod fun c => ?_
  have : {q : ContMetric d × Rd d × Rd d | c < escLevel q.1 (cocompact (Rd d)) q.2.1 q.2.2} ∩
      (properSet d ×ˢ univ) = escGt c ∩ (properSet d ×ˢ univ) := by
    ext ⟨D, y, p⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨h, hP⟩
      have : ProperSpace D.Space := hP
      exact ⟨(mem_escGt_iff D y p c).2 h, hP⟩
    · rintro ⟨h, hP⟩
      exact ⟨lt_escLevel_of_mem_escGt h, hP⟩
  rw [this]
  exact (measurableSet_escGt c).inter measurableSet_properSet_prod

/-- The superlevel sets of `e` inside the proper metrics are Borel. -/
theorem measurableSet_lt_escLevel (c : ℝ) :
    MeasurableSet ({q : ContMetric d × Rd d × Rd d | c < escLevel q.1 (cocompact (Rd d)) q.2.1 q.2.2} ∩
      (properSet d ×ˢ univ)) :=
  measurableSet_superlevel_of_indicator measurableSet_properSet_prod measurable_escLevelM c

/-- **Membership in open hulls** is Borel in `((D, x, p), ρ)` (blueprint C §C.5.1.1, consequence 1), inside the
proper metrics. -/
theorem measurableSet_mem_hullOpen :
    MeasurableSet ({w : (ContMetric d × Rd d × Rd d) × ℝ | w.1.2.2 ∈ hullOpen w.1.1 w.1.2.1 w.2} ∩
      {w | w.1.1 ∈ properSet d}) := by
  have : {w : (ContMetric d × Rd d × Rd d) × ℝ | w.1.2.2 ∈ hullOpen w.1.1 w.1.2.1 w.2} ∩
      {w | w.1.1 ∈ properSet d} = {w | escLevelM w.1 < w.2} ∩ {w | w.1.1 ∈ properSet d} := by
    ext ⟨⟨D, x, p⟩, ρ⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_hullOpen]
    constructor
    · rintro ⟨h, hP⟩
      have : ProperSpace D.Space := hP
      exact ⟨by rwa [escLevelM_eq], hP⟩
    · rintro ⟨h, hP⟩
      have : ProperSpace D.Space := hP
      exact ⟨by rwa [escLevelM_eq] at h, hP⟩
  rw [this]
  exact (measurableSet_lt (measurable_escLevelM.comp measurable_fst) measurable_snd).inter
    (measurableSet_properSet.preimage (measurable_fst.comp measurable_fst))

/-- **Membership in closed hulls** is Borel in `((D, x, p), ρ)` (blueprint C §C.5.1.1, consequence 2), inside the
proper metrics. -/
theorem measurableSet_mem_hullClosed :
    MeasurableSet ({w : (ContMetric d × Rd d × Rd d) × ℝ | w.1.2.2 ∈ hullClosed w.1.1 w.1.2.1 w.2} ∩
      {w | w.1.1 ∈ properSet d}) := by
  have : {w : (ContMetric d × Rd d × Rd d) × ℝ | w.1.2.2 ∈ hullClosed w.1.1 w.1.2.1 w.2} ∩
      {w | w.1.1 ∈ properSet d} = {w | escLevelM w.1 ≤ w.2} ∩ {w | w.1.1 ∈ properSet d} := by
    ext ⟨⟨D, x, p⟩, ρ⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_hullClosed]
    constructor
    · rintro ⟨h, hP⟩
      have : ProperSpace D.Space := hP
      exact ⟨by rwa [escLevelM_eq], hP⟩
    · rintro ⟨h, hP⟩
      have : ProperSpace D.Space := hP
      exact ⟨by rwa [escLevelM_eq] at h, hP⟩
  rw [this]
  exact (measurableSet_le (measurable_escLevelM.comp measurable_fst) measurable_snd).inter
    (measurableSet_properSet.preimage (measurable_fst.comp measurable_fst))

/-- The escape-distance condition of the localization event (blueprint C §C.7.3.3):
`{(D, x) : c ≤ D(x, w) for all |w − x| = ρ}` is closed. -/
theorem isClosed_sphere_le (ρ c : ℝ) :
    IsClosed {q : ContMetric d × Rd d | ∀ w, ‖w - q.2‖ = ρ → c ≤ q.1.1 (q.2, w)} := by
  have : {q : ContMetric d × Rd d | ∀ w, ‖w - q.2‖ = ρ → c ≤ q.1.1 (q.2, w)} =
      ⋂ u : Rd d, {q : ContMetric d × Rd d | ‖u‖ = ρ → c ≤ q.1.1 (q.2, q.2 + u)} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h u hu
      exact h (q.2 + u) (by rwa [add_sub_cancel_left])
    · intro h w hw
      have := h (w - q.2) hw
      rwa [add_sub_cancel] at this
  rw [this]
  refine isClosed_iInter fun u => ?_
  by_cases hu : ‖u‖ = ρ
  · simp only [hu, true_imp_iff]
    exact isClosed_le continuous_const
      (Continuous.metric_eval continuous_fst continuous_snd (continuous_snd.add continuous_const))
  · simp only [hu, false_imp_iff, ofPred_true, isClosed_univ]

end ConformalDimension.Hull
