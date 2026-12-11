import PositiveQMetric.S11.Networks

/-!+# Reduction of finite rectifiable marked networks

SV-11.21, Lemma 12.9, paper §12.4 pp. 44–45 (text lines 2392–2396).
The local connection predicate below means an actual metric-continuous path
inside the prescribed set, with its genuine partition length. Its budget is
summed once over unoriented graph edges.
-/

noncomputable section
open Set Finset
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

/-- An actual path in `K` whose length is bounded by the assigned edge budget. -/
def NetworkConnection {α : Type*} (D : ExtMetric α) (K : Set α)
    (x y : α) (c : ℝ≥0∞) : Prop :=
  ∃ γ : Path (D.pt x) (D.pt y),
    (∀ t, D.val (γ t) ∈ K) ∧ pathLength γ ≤ c

theorem NetworkConnection.symm {α : Type*} {D : ExtMetric α} {K : Set α}
    {x y : α} {c : ℝ≥0∞} (h : NetworkConnection D K x y c) :
    NetworkConnection D K y x c := by
  obtain ⟨γ, hK, hlen⟩ := h
  exact ⟨γ.symm, fun t => hK _, by simpa [pathLength_symm] using hlen⟩

theorem NetworkConnection.trans {α : Type*} {D : ExtMetric α} {K : Set α}
    {x y z : α} {c d : ℝ≥0∞} (h : NetworkConnection D K x y c)
    (h' : NetworkConnection D K y z d) : NetworkConnection D K x z (c + d) := by
  obtain ⟨γ, hK, hlen⟩ := h
  obtain ⟨γ', hK', hlen'⟩ := h'
  refine ⟨γ.trans γ', ?_, ?_⟩
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hK _
    · exact hK' _
  · rw [pathLength_trans]
    exact add_le_add hlen hlen'

/-- Transport graph connectivity when an edge is replaced by a finite chain,
allowing a contracted edge to become a single vertex. -/
theorem reachable_map_chains {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ x y, G.Adj x y → H.Reachable (f x) (f y))
    {x y : V} (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons hxy p ih => exact (hf _ _ hxy).trans ih

/-- The graph after suppressing `v` between its two neighbors. -/
def suppressVertex {V : Type*} (G : SimpleGraph V) (v a b : V) : SimpleGraph V :=
  G.deleteIncidenceSet v ⊔ SimpleGraph.fromEdgeSet {s(a, b)}

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v a b : V) : DecidableRel (suppressVertex G v a b).Adj := by
  unfold suppressVertex
  infer_instance

theorem suppressVertex_adj {V : Type*} (G : SimpleGraph V) (v a b x y : V)
    (hab : a ≠ b) :
    (suppressVertex G v a b).Adj x y ↔
      (G.Adj x y ∧ x ≠ v ∧ y ≠ v) ∨
        (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [suppressVertex, SimpleGraph.sup_adj,
    SimpleGraph.deleteIncidenceSet_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  aesop

/-- A degree-two suppression preserves reachability between all other vertices. -/
theorem reachable_suppressVertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {v a b x y : V} (hab : a ≠ b)
    (hav : a ≠ v) (hbv : b ≠ v)
    (hneighbors : ∀ z, G.Adj v z → z = a ∨ z = b)
    (hx : x ≠ v) (hy : y ≠ v) (hxy : G.Reachable x y) :
    (suppressVertex G v a b).Reachable x y := by
  let f : V → V := fun z => if z = v then a else z
  have hf : ∀ u w, G.Adj u w →
      (suppressVertex G v a b).Reachable (f u) (f w) := by
    intro u w huw
    by_cases hu : u = v
    · subst u
      rcases hneighbors w huw with hw | hw
      · subst w
        simp only [f, ite_eq_left rfl, ite_eq_right hav]
        exact SimpleGraph.Reachable.rfl
      · subst w
        simp only [f, ite_eq_left rfl, ite_eq_right hbv]
        exact SimpleGraph.Adj.reachable
          ((suppressVertex_adj G v a b a b hab).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · by_cases hw : w = v
      · subst w
        rcases hneighbors u huw.symm with hu' | hu'
        · subst u
          simp only [f, ite_eq_left rfl, ite_eq_right hav]
          exact SimpleGraph.Reachable.rfl
        · subst u
          simp only [f, ite_eq_left rfl, ite_eq_right hbv]
          exact SimpleGraph.Adj.reachable
            ((suppressVertex_adj G v a b b a hab).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · simp only [f, ite_eq_right hu, ite_eq_right hw]
        exact SimpleGraph.Adj.reachable
          ((suppressVertex_adj G v a b u w hab).mpr (Or.inl ⟨huw, hu, hw⟩))
  simpa only [f, ite_eq_right hx, ite_eq_right hy] using reachable_map_chains f hf hxy

/-- A two-neighbor vertex has exactly the corresponding two incident edges. -/
theorem incidenceFinset_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b)
    (hneighbors : ∀ z, G.Adj v z → z = a ∨ z = b) :
    G.incidenceFinset v = {s(v, a), s(v, b)} := by
  ext e
  induction e using Sym2.inductionOn with
  | hf x y =>
    simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff,
      Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hxy, hvx | hvy⟩
      · subst x
        rcases hneighbors y hxy with rfl | rfl <;> simp
      · subst y
        rcases hneighbors x hxy.symm with rfl | rfl <;> simp [Sym2.eq_swap]
    · rintro (h | h)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨ha.symm, Or.inr rfl⟩
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hb, Or.inl rfl⟩
        · exact ⟨hb.symm, Or.inr rfl⟩

/-- Suppression assigns the sum of the two removed edge budgets to the new
edge. This is a single sum, even if the new edge already existed. -/
def suppressedWeight {V : Type*} [DecidableEq V] (w : Sym2 V → ℝ≥0∞)
    (v a b : V) (e : Sym2 V) : ℝ≥0∞ :=
  if e = s(a, b) then w s(a, v) + w s(v, b) else w e

/-- SV-11.21: suppressing an unmarked degree-two vertex never increases the
total edge budget. In particular it does not charge the original mass twice. -/
theorem sum_suppressedWeight_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ≥0∞)
    {v a b : V} (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b)
    (hneighbors : ∀ z, G.Adj v z → z = a ∨ z = b) :
    ∑ e ∈ (suppressVertex G v a b).edgeFinset, suppressedWeight w v a b e ≤
      ∑ e ∈ G.edgeFinset, w e := by
  classical
  let F := (G.deleteIncidenceSet v).edgeFinset
  have hav : a ≠ v := ha.ne.symm
  have hbv : b ≠ v := hb.ne.symm
  have he : s(v, a) ≠ s(v, b) := by
    intro heq
    exact hab (Sym2.congr_right.mp heq)
  have htotal : (∑ e ∈ F, w e) + (w s(a, v) + w s(v, b)) =
      ∑ e ∈ G.edgeFinset, w e := by
    have hi := Finset.sum_sdiff (G.incidenceFinset_subset v) (f := w)
    rw [← G.edgeFinset_deleteIncidenceSet_eq_sdiff,
      incidenceFinset_eq_pair G ha hb hneighbors] at hi
    simpa [F, Finset.sum_pair he, Sym2.eq_swap] using hi
  have hnew : (suppressVertex G v a b).edgeFinset = insert s(a, b) F := by
    ext e
    induction e using Sym2.inductionOn with
    | hf x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        suppressVertex_adj G v a b x y hab,
        Finset.mem_insert, F, SimpleGraph.deleteIncidenceSet_adj]
      simp only [Sym2.eq_iff]
      tauto
  rw [hnew]
  have hsum : ∑ e ∈ insert s(a, b) F, suppressedWeight w v a b e =
      (w s(a, v) + w s(v, b)) + ∑ e ∈ F.erase s(a, b), w e := by
    rw [← Finset.insert_erase_eq_insert (s := F) (a := s(a, b)),
      Finset.sum_insert (Finset.notMem_erase _ _)]
    simp only [suppressedWeight]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    exact ite_eq_right (Finset.mem_erase.mp he).1
  rw [hsum]
  calc
    _ ≤ (w s(a, v) + w s(v, b)) + ∑ e ∈ F, w e := by
      gcongr
      exact Finset.erase_subset _ _
    _ = ∑ e ∈ G.edgeFinset, w e := by simpa [add_comm] using htotal

/-- The new shortcut is the concatenation of the two original metric paths. -/
theorem connections_suppressVertex {V α : Type*} [DecidableEq V]
    (D : ExtMetric α) (K : Set α) (loc : V → α) (G : SimpleGraph V)
    (w : Sym2 V → ℝ≥0∞) {v a b : V} (hab : a ≠ b)
    (ha : G.Adj v a) (hb : G.Adj v b)
    (hpaths : ∀ x y, G.Adj x y → NetworkConnection D K (loc x) (loc y) (w s(x, y))) :
    ∀ x y, (suppressVertex G v a b).Adj x y →
      NetworkConnection D K (loc x) (loc y) (suppressedWeight w v a b s(x, y)) := by
  have hnew := (hpaths a v ha.symm).trans (hpaths v b hb)
  intro x y hxy
  by_cases he : s(x, y) = s(a, b)
  · rw [suppressedWeight, ite_eq_left he]
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnew
    · exact hnew.symm
  · rw [suppressedWeight, ite_eq_right he]
    rcases (suppressVertex_adj G v a b x y hab).mp hxy with h | h | h
    · exact hpaths x y h.1
    · obtain ⟨rfl, rfl⟩ := h
      exact (he rfl).elim
    · obtain ⟨rfl, rfl⟩ := h
      exact (he Sym2.eq_swap).elim

/-- A finite graph realized by rectifiable paths. `weight` is an upper budget
for the corresponding actual edge length; the final realization can choose
each edge path at most this budget. Only active vertices are part of the graph. -/
structure FinitePathNetwork {α V : Type*} (D : ExtMetric α) (K : Set α)
    (loc : V → α) where
  vertices : Finset V
  graph : SimpleGraph V
  weight : Sym2 V → ℝ≥0∞
  support_subset : graph.support ⊆ (vertices : Set V)
  joined : ∀ x ∈ vertices, ∀ y ∈ vertices, graph.Reachable x y
  vertex_mem : ∀ v ∈ vertices, loc v ∈ K
  connection : ∀ x y, graph.Adj x y → NetworkConnection D K (loc x) (loc y) (weight s(x, y))

namespace FinitePathNetwork
variable {α V : Type*} [Fintype V] [DecidableEq V]
variable {D : ExtMetric α} {K : Set α} {loc : V → α}

/-- The sum of unoriented edge budgets: each edge is charged once. -/
def total (N : FinitePathNetwork D K loc) : ℝ≥0∞ := by
  classical
  exact ∑ e ∈ N.graph.edgeFinset, N.weight e

/-- The ordinary graph degree, with classical decidability kept internal. -/
def degree (N : FinitePathNetwork D K loc) (v : V) : ℕ := by
  classical
  exact N.graph.degree v

/-- Number of unoriented edges, without exposing decidability choices. -/
def edgeCount (N : FinitePathNetwork D K loc) : ℕ := Nat.card N.graph.edgeSet

/-- Delete a spanning collection of edges, retaining exactly the active vertices. -/
def subnetwork (N : FinitePathNetwork D K loc) (F : SimpleGraph V)
    (hle : F ≤ N.graph) (hreach : F.Reachable = N.graph.Reachable) :
    FinitePathNetwork D K loc where
  vertices := N.vertices
  graph := F
  weight := N.weight
  support_subset := (SimpleGraph.support_mono hle).trans N.support_subset
  joined := by simpa only [hreach] using N.joined
  vertex_mem := N.vertex_mem
  connection := fun x y h => N.connection x y (hle h)

theorem subnetwork_total_le (N : FinitePathNetwork D K loc) (F : SimpleGraph V)
    (hle : F ≤ N.graph) (hreach : F.Reachable = N.graph.Reachable) :
    (N.subnetwork F hle hreach).total ≤ N.total := by
  classical
  simp only [total, subnetwork]
  apply Finset.sum_le_sum_of_subset_of_nonneg (f := N.weight)
  · intro e he
    exact SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp he))
  · intro _ _ _
    exact zero_le

/-- Removing an unmarked leaf preserves every remaining connection. -/
theorem reachable_delete_leaf (G : SimpleGraph V) {v a x y : V}
    (hav : a ≠ v) (hneighbors : ∀ z, G.Adj v z → z = a)
    (hx : x ≠ v) (hy : y ≠ v) (hxy : G.Reachable x y) :
    (G.deleteIncidenceSet v).Reachable x y := by
  let f : V → V := fun z => if z = v then a else z
  have hf : ∀ u w, G.Adj u w →
      (G.deleteIncidenceSet v).Reachable (f u) (f w) := by
    intro u w huw
    by_cases hu : u = v
    · subst u
      have hw := hneighbors w huw
      subst w
      simp only [f, ite_eq_left rfl, ite_eq_right hav]
      exact SimpleGraph.Reachable.rfl
    · by_cases hw : w = v
      · subst w
        have hu' := hneighbors u huw.symm
        subst u
        simp only [f, ite_eq_left rfl, ite_eq_right hav]
        exact SimpleGraph.Reachable.rfl
      · simp only [f, ite_eq_right hu, ite_eq_right hw]
        exact ((SimpleGraph.deleteIncidenceSet_adj).mpr ⟨huw, hu, hw⟩).reachable
  simpa only [f, ite_eq_right hx, ite_eq_right hy] using reachable_map_chains f hf hxy

/-- Leaf pruning retains all other active vertices and their actual paths. -/
def pruneLeaf (N : FinitePathNetwork D K loc) {v a : V} (ha : N.graph.Adj v a)
    (hneighbors : ∀ z, N.graph.Adj v z → z = a) : FinitePathNetwork D K loc where
  vertices := N.vertices.erase v
  graph := N.graph.deleteIncidenceSet v
  weight := N.weight
  support_subset := by
    intro x hx
    obtain ⟨hxG, hxv⟩ := N.graph.support_deleteIncidenceSet_subset v hx
    exact Finset.mem_erase.mpr ⟨by simpa using hxv, N.support_subset hxG⟩
  joined := by
    intro x hx y hy
    obtain ⟨hxv, hxS⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyv, hyS⟩ := Finset.mem_erase.mp hy
    exact reachable_delete_leaf N.graph ha.ne.symm hneighbors hxv hyv (N.joined x hxS y hyS)
  vertex_mem := fun x hx => N.vertex_mem x (Finset.mem_erase.mp hx).2
  connection := fun x y h => N.connection x y (SimpleGraph.deleteIncidenceSet_adj.mp h).1

theorem pruneLeaf_total_le (N : FinitePathNetwork D K loc) {v a : V}
    (ha : N.graph.Adj v a) (hneighbors : ∀ z, N.graph.Adj v z → z = a) :
    (N.pruneLeaf ha hneighbors).total ≤ N.total := by
  classical
  have ht : (N.pruneLeaf ha hneighbors).total =
      ∑ e ∈ (N.graph.deleteIncidenceSet v).edgeFinset, N.weight e := by
    unfold total
    apply Finset.sum_congr
    · ext e
      simp only [SimpleGraph.mem_edgeFinset]
      rfl
    · intro e _
      rfl
  rw [ht]
  apply Finset.sum_le_sum_of_subset_of_nonneg (f := N.weight)
  · intro e he
    exact SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono (N.graph.deleteIncidenceSet_le v)
        (SimpleGraph.mem_edgeFinset.mp he))
  · intro _ _ _
    exact zero_le

/-- Suppression keeps all contacts different from `v` and replaces the two
incident paths by their concatenation. -/
def suppress (N : FinitePathNetwork D K loc) {v a b : V} (hab : a ≠ b)
    (ha : N.graph.Adj v a) (hb : N.graph.Adj v b)
    (hneighbors : ∀ z, N.graph.Adj v z → z = a ∨ z = b) :
    FinitePathNetwork D K loc where
  vertices := N.vertices.erase v
  graph := suppressVertex N.graph v a b
  weight := suppressedWeight N.weight v a b
  support_subset := by
    intro x hx
    obtain ⟨y, hxy⟩ := (SimpleGraph.mem_support _).mp hx
    rcases (suppressVertex_adj N.graph v a b x y hab).mp hxy with h | h | h
    · exact Finset.mem_erase.mpr ⟨h.2.1, N.support_subset h.1.mem_support_left⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact Finset.mem_erase.mpr ⟨ha.ne.symm, N.support_subset ha.mem_support_right⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact Finset.mem_erase.mpr ⟨hb.ne.symm, N.support_subset hb.mem_support_right⟩
  joined := by
    intro x hx y hy
    obtain ⟨hxv, hxS⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyv, hyS⟩ := Finset.mem_erase.mp hy
    exact reachable_suppressVertex N.graph hab ha.ne.symm hb.ne.symm hneighbors
      hxv hyv (N.joined x hxS y hyS)
  vertex_mem := fun x hx => N.vertex_mem x (Finset.mem_erase.mp hx).2
  connection := connections_suppressVertex D K loc N.graph N.weight hab ha hb N.connection

theorem suppress_total_le (N : FinitePathNetwork D K loc) {v a b : V} (hab : a ≠ b)
    (ha : N.graph.Adj v a) (hb : N.graph.Adj v b)
    (hneighbors : ∀ z, N.graph.Adj v z → z = a ∨ z = b) :
    (N.suppress hab ha hb hneighbors).total ≤ N.total := by
  classical
  have ht : (N.suppress hab ha hb hneighbors).total =
      ∑ e ∈ (suppressVertex N.graph v a b).edgeFinset,
        suppressedWeight N.weight v a b e := by
    unfold total
    apply Finset.sum_congr
    · ext e
      simp only [SimpleGraph.mem_edgeFinset]
      rfl
    · intro e _
      rfl
  rw [ht]
  exact sum_suppressedWeight_le N.graph N.weight hab ha hb hneighbors

/-- SV-11.21: prune all unmarked leaves and suppress all unmarked vertices of
degree two. Minimality of the active vertex count makes these operations
terminate. A spanning forest removes all irrelevant cycles first. -/
theorem exists_reduced (N : FinitePathNetwork D K loc) {k : ℕ} (hk : 0 < k)
    (contact : Fin k → V) (hcontact : ∀ i, contact i ∈ N.vertices) :
    ∃ R : FinitePathNetwork D K loc,
      (∀ i, contact i ∈ R.vertices) ∧ R.total ≤ N.total ∧ R.graph.IsAcyclic ∧
      ∀ v ∈ R.vertices, (∀ i, contact i ≠ v) → 3 ≤ R.degree v := by
  classical
  let P : ℕ → Prop := fun n => ∃ R : FinitePathNetwork D K loc,
    (∀ i, contact i ∈ R.vertices) ∧ R.total ≤ N.total ∧ R.vertices.card = n
  have hex : ∃ n, P n := ⟨N.vertices.card, N, hcontact, le_rfl, rfl⟩
  obtain ⟨R, hRcontact, hRtotal, hRcard⟩ := Nat.find_spec hex
  have hmin (A : FinitePathNetwork D K loc) (hAc : ∀ i, contact i ∈ A.vertices)
      (hAt : A.total ≤ N.total) : R.vertices.card ≤ A.vertices.card := by
    rw [hRcard]
    exact Nat.find_min' hex ⟨A, hAc, hAt, rfl⟩
  obtain ⟨F, hFle, hFac, hFreach⟩ := R.graph.exists_isAcyclic_reachable_eq_le
  let A := R.subnetwork F hFle hFreach
  have hAcontact : ∀ i, contact i ∈ A.vertices := hRcontact
  have hAtotal : A.total ≤ N.total := (R.subnetwork_total_le F hFle hFreach).trans hRtotal
  have hAmin (B : FinitePathNetwork D K loc) (hBc : ∀ i, contact i ∈ B.vertices)
      (hBt : B.total ≤ A.total) : A.vertices.card ≤ B.vertices.card :=
    hmin B hBc (hBt.trans hAtotal)
  refine ⟨A, hAcontact, hAtotal, hFac, ?_⟩
  intro v hv hnot
  have hdegpos : 0 < A.graph.degree v := by
    let i : Fin k := ⟨0, hk⟩
    exact SimpleGraph.Reachable.degree_pos_left (hnot i).symm
      (A.joined v hv (contact i) (hAcontact i))
  by_contra hbad
  have hle : A.graph.degree v ≤ 2 := by
    change ¬3 ≤ A.graph.degree v at hbad
    omega
  have hcases : A.graph.degree v = 1 ∨ A.graph.degree v = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨a, ha, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h1
    let B := A.pruneLeaf ha huniq
    have hBc : ∀ i, contact i ∈ B.vertices := by
      intro i
      exact Finset.mem_erase.mpr ⟨hnot i, hAcontact i⟩
    have hc := hAmin B hBc (A.pruneLeaf_total_le ha huniq)
    change A.vertices.card ≤ (A.vertices.erase v).card at hc
    rw [Finset.card_erase_of_mem hv] at hc
    have hp := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  · have hc2 : (A.graph.neighborFinset v).card = 2 := h2
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hc2
    have ha : A.graph.Adj v a := by
      apply (A.graph.mem_neighborFinset v a).mp
      rw [hpair]
      simp
    have hb : A.graph.Adj v b := by
      apply (A.graph.mem_neighborFinset v b).mp
      rw [hpair]
      simp
    have hneighbors : ∀ z, A.graph.Adj v z → z = a ∨ z = b := by
      intro z hz
      have hmem := (A.graph.mem_neighborFinset v z).mpr hz
      rw [hpair] at hmem
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    let B := A.suppress hab ha hb hneighbors
    have hBc : ∀ i, contact i ∈ B.vertices := by
      intro i
      exact Finset.mem_erase.mpr ⟨hnot i, hAcontact i⟩
    have hc := hAmin B hBc (A.suppress_total_le hab ha hb hneighbors)
    change A.vertices.card ≤ (A.vertices.erase v).card at hc
    rw [Finset.card_erase_of_mem hv] at hc
    have hp := Finset.card_pos.mpr ⟨v, hv⟩
    omega

/-- The graph whose carrier consists exactly of the active vertices. -/
abbrev activeGraph (N : FinitePathNetwork D K loc) : SimpleGraph N.vertices :=
  N.graph.induce (N.vertices : Set V)

theorem activeGraph_isTree (N : FinitePathNetwork D K loc)
    (hne : N.vertices.Nonempty) (hac : N.graph.IsAcyclic) : N.activeGraph.IsTree := by
  classical
  obtain ⟨p, hp⟩ := hne
  let p' : N.vertices := ⟨p, hp⟩
  refine ⟨{ preconnected := ?_, nonempty := ⟨p'⟩ }, hac.induce _⟩
  intro x y
  let f : V → N.vertices := fun z => if hz : z ∈ N.vertices then ⟨z, hz⟩ else p'
  have hf : ∀ u w, N.graph.Adj u w → N.activeGraph.Reachable (f u) (f w) := by
    intro u w huw
    have hu := N.support_subset huw.mem_support_left
    have hw := N.support_subset huw.mem_support_right
    change u ∈ N.vertices at hu
    change w ∈ N.vertices at hw
    simp only [f, dite_eq_left hu, dite_eq_left hw]
    exact SimpleGraph.Adj.reachable huw
  simpa only [f, dite_eq_left x.prop, dite_eq_left y.prop] using
    reachable_map_chains f hf (N.joined x x.prop y y.prop)

theorem activeGraph_edgeCount (N : FinitePathNetwork D K loc) :
    Nat.card N.activeGraph.edgeSet = N.edgeCount := by
  classical
  let f : N.activeGraph ↪g N.graph := {
    toEmbedding := Function.Embedding.subtype fun x => x ∈ N.vertices
    map_rel_iff' := by intro a b; rfl }
  have hsurj : Function.Surjective f.mapEdgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hxy : N.graph.Adj x y := he
      let x' : N.vertices := ⟨x, N.support_subset hxy.mem_support_left⟩
      let y' : N.vertices := ⟨y, N.support_subset hxy.mem_support_right⟩
      let e' : N.activeGraph.edgeSet := ⟨s(x', y'), hxy⟩
      exact ⟨e', Subtype.ext rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f.mapEdgeSet ⟨f.mapEdgeSet.injective, hsurj⟩)

/-- All three quantitative bounds, including the one-distinct-contact case. -/
theorem reduced_counts (N : FinitePathNetwork D K loc) {k : ℕ} (hk : 2 ≤ k)
    (contact : Fin k → V) (hc : ∀ i, contact i ∈ N.vertices)
    (hac : N.graph.IsAcyclic)
    (hdegree : ∀ v ∈ N.vertices, (∀ i, contact i ≠ v) → 3 ≤ N.degree v) :
    N.vertices.card - (Finset.univ.image contact).card ≤ k - 2 ∧
      N.vertices.card ≤ 2 * k - 2 ∧
      N.edgeCount ≤ 2 * k - 3 := by
  classical
  let i : Fin k := ⟨0, by omega⟩
  let c : Fin k → N.vertices := fun i => ⟨contact i, hc i⟩
  have hne : N.vertices.Nonempty := ⟨contact i, hc i⟩
  have hT := N.activeGraph_isTree hne hac
  have heq : Nat.card N.activeGraph.edgeSet = N.edgeCount := N.activeGraph_edgeCount
  have hcard : Fintype.card N.vertices = N.vertices.card := Fintype.card_coe _
  have hmarks : (Finset.univ.image c).card = (Finset.univ.image contact).card := by
    have himg : (Finset.univ.image c).image Subtype.val = Finset.univ.image contact := by
      simp only [Finset.image_image]
      rfl
    rw [← himg]
    exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
  rcases subsingleton_or_nontrivial N.vertices with hs | hn
  · letI := hs
    have hv : N.vertices.card ≤ 1 := by
      rw [← hcard]
      exact Fintype.card_le_one_iff_subsingleton.mpr hs
    have hm : 1 ≤ (Finset.univ.image contact).card :=
      Finset.card_pos.mpr ⟨contact i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have he : Nat.card N.activeGraph.edgeSet + 1 = N.vertices.card := by
      have h := hT.card_edgeFinset
      simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at h
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h
    rw [heq] at he
    omega
  · letI := hn
    have hd : ∀ v : N.vertices, v ∉ Finset.univ.image c →
        3 ≤ N.activeGraph.degree v := by
      intro v hv
      have hdEq : N.activeGraph.degree v = N.degree v.val := by
        have h := N.graph.degree_induce_of_support_subset N.support_subset v
        simpa only [degree, ← SimpleGraph.ncard_neighborSet] using h
      rw [hdEq]
      apply hdegree v v.prop
      intro j he
      apply hv
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_univ _, Subtype.ext he⟩
    obtain ⟨hb, hv, he⟩ := reduced_labelled_tree_bounds N.activeGraph hT c hd
    rw [hcard, hmarks] at hb
    rw [hcard] at hv
    have he' : Nat.card N.activeGraph.edgeSet ≤ 2 * k - 3 := by
      simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using he
    rw [heq] at he'
    exact ⟨hb, hv, he'⟩

/-- SV-11.21: the complete reduction, retaining coincident contact labels,
with the exact branch, vertex and edge bounds and one total edge budget. -/
theorem reduce_marked_rectifiable_network (N : FinitePathNetwork D K loc)
    {k : ℕ} (hk : 2 ≤ k) (contact : Fin k → V)
    (hcontact : ∀ i, contact i ∈ N.vertices) :
    ∃ R : FinitePathNetwork D K loc,
      (∀ i, contact i ∈ R.vertices) ∧ R.total ≤ N.total ∧ R.activeGraph.IsTree ∧
      R.vertices.card - (Finset.univ.image contact).card ≤ k - 2 ∧
      R.vertices.card ≤ 2 * k - 2 ∧ R.edgeCount ≤ 2 * k - 3 ∧
      ∀ v ∈ R.vertices, (∀ i, contact i ≠ v) → 3 ≤ R.degree v := by
  classical
  obtain ⟨R, hc, ht, ha, hd⟩ := N.exists_reduced (by omega) contact hcontact
  have hne : R.vertices.Nonempty := ⟨contact ⟨0, by omega⟩, hc _⟩
  obtain ⟨hb, hv, he⟩ := R.reduced_counts hk contact hc ha hd
  exact ⟨R, hc, ht, R.activeGraph_isTree hne ha, hb, hv, he, hd⟩

/-- Each unoriented edge has a chosen orientation, used only to display its
actual realizing path. -/
theorem realize_edges (N : FinitePathNetwork D K loc) :
    ∃ γ : (e : N.graph.edgeSet) →
        Path (D.pt (loc e.val.out.1)) (D.pt (loc e.val.out.2)),
      (∀ e t, D.val (γ e t) ∈ K) ∧
      (∑' e, pathLength (γ e)) ≤ N.total := by
  classical
  have hpaths (e : N.graph.edgeSet) :
      ∃ γ : Path (D.pt (loc e.val.out.1)) (D.pt (loc e.val.out.2)),
        (∀ t, D.val (γ t) ∈ K) ∧ pathLength γ ≤ N.weight e := by
    have heq : s(e.val.out.1, e.val.out.2) = e.val := by
      exact e.val.out_eq
    have hadj : N.graph.Adj e.val.out.1 e.val.out.2 := by
      rw [← SimpleGraph.mem_edgeSet, heq]
      exact e.prop
    simpa only [NetworkConnection, heq] using N.connection _ _ hadj
  choose γ hK hlen using hpaths
  refine ⟨γ, hK, ?_⟩
  rw [tsum_fintype]
  calc
    ∑ e : N.graph.edgeSet, pathLength (γ e) ≤ ∑ e : N.graph.edgeSet, N.weight e :=
      Finset.sum_le_sum fun e _ => hlen e
    _ = N.total := by
      unfold total SimpleGraph.edgeFinset
      exact (Finset.sum_toFinset_eq_subtype _ _).symm

/-- The zero-contact network is empty; its connectivity condition is vacuous. -/
def empty : FinitePathNetwork D K loc where
  vertices := ∅
  graph := ⊥
  weight := fun _ => 0
  support_subset := by simp
  joined := by simp
  vertex_mem := by simp
  connection := by simp

@[simp] theorem empty_total : (empty (D := D) (K := K) (loc := loc)).total = 0 := by
  classical
  simp [total, empty]

/-- One contact, including any number of coincident labels, needs no edges. -/
def singleton (v : V) (hv : loc v ∈ K) : FinitePathNetwork D K loc where
  vertices := {v}
  graph := ⊥
  weight := fun _ => 0
  support_subset := by simp
  joined := by
    intro x hx y hy
    simp only [Finset.mem_singleton] at hx hy
    subst x
    subst y
    exact SimpleGraph.Reachable.rfl
  vertex_mem := by
    intro x hx
    simpa only [Finset.mem_singleton.mp hx] using hv
  connection := by simp

@[simp] theorem singleton_total (v : V) (hv : loc v ∈ K) :
    (singleton (D := D) (loc := loc) v hv).total = 0 := by
  classical
  simp [total, singleton]

theorem singleton_retains_coincident_labels {k : ℕ} (v : V) (hv : loc v ∈ K)
    (contact : Fin k → V) (hcontact : ∀ i, contact i = v) :
    (∀ i, contact i ∈ (singleton (D := D) (loc := loc) v hv).vertices) ∧
      (singleton (D := D) (loc := loc) v hv).total = 0 := by
  exact ⟨fun i => by simpa only [singleton, Finset.mem_singleton] using hcontact i,
    singleton_total v hv⟩

/-- Relabeling the active vertices places every bounded network in the finite
abstract-type list, with all contact labels preserved. -/
theorem mem_bounded_type_list (N : FinitePathNetwork D K loc) {k : ℕ}
    (hk : 2 ≤ k) (contact : Fin k → V) (hc : ∀ i, contact i ∈ N.vertices)
    (hbound : N.vertices.card ≤ 2 * k - 2) :
    ∃ τ : BoundedMarkedNetworkType k,
      ∃ e : N.activeGraph ≃g τ.2.1,
        ∀ i, e ⟨contact i, hc i⟩ = τ.2.2 i := by
  classical
  have hcard : Fintype.card N.vertices < 2 * k - 1 := by
    rw [Fintype.card_coe]
    omega
  let n : Fin (2 * k - 1) := ⟨Fintype.card N.vertices, hcard⟩
  let e : N.vertices ≃ Fin n.val := Fintype.equivFin N.vertices
  let T : SimpleGraph (Fin n.val) := N.activeGraph.map e
  let τ : BoundedMarkedNetworkType k :=
    ⟨n, T, fun i => e ⟨contact i, hc i⟩⟩
  exact ⟨τ, SimpleGraph.Iso.map e N.activeGraph, fun _ => rfl⟩

end FinitePathNetwork

end PositiveQMetric.S11
