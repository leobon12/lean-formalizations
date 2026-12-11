import PositiveQMetric.S08.Mass
import PositiveQMetric.S06.Network

/-!
# Realized graphs and the one-core replacement network as exact §6 polygonal graphs

SV-08.1, SV-08.7 and SV-08.13; Proposition 8.2 and (8.2), paper text lines 1674–1690 and
1711–1719 (PDF pp. 31–32).

* `PolygonalTrace.unionFinset`: the union of finitely many polygonal presentations is again a
  `PolygonalTrace` (the exact §6 finite polygonal graph); its trace is the union of the traces and
  its literal Hausdorff mass is at most the sum of the masses (overlaps are paid once in the union,
  so this is only an upper bound — no equality with an edge sum is claimed).
* `realizedGraph_connected` (SV-08.7): if a finite abstract graph (edge set `S`) connects a vertex
  set `V₀` with at least two points, and every abstract edge is realized by a polygonal
  presentation with connected trace containing both endpoint images (e.g. a fine near-minimizer or a
  straight lattice segment), then the union trace is connected and contains every vertex image.
  Repeated lattice edges are realized once (the edge set is a `Finset`), so the mass is at most the
  edge-realization sum — there is no factor equal to the number of arms.
* `oneCore_network` (SV-08.13): adjoining one attachment presentation per arm to a single connected
  core gives a connected exact polygonal network that contains the core and meets every arm, whose
  mass is at most `relative · ∑_j len_j + coreBudget` — the core mass is charged **once**,
  including for the empty family.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

namespace PolygonalTrace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The empty presentation. -/
def s08Empty : PolygonalTrace E where
  edgeCount := 0
  start := Fin.elim0
  finish := Fin.elim0
  nondegenerate := fun i => Fin.elim0 i

@[simp] theorem s08_trace_empty : (s08Empty : PolygonalTrace E).trace = ∅ := by
  simp [trace, s08Empty]

/-- Concatenation of a list of presentations. -/
def unionList : List (PolygonalTrace E) → PolygonalTrace E
  | [] => s08Empty
  | A :: l => A.append (unionList l)

theorem trace_unionList (l : List (PolygonalTrace E)) :
    (unionList l).trace = ⋃ A ∈ l, A.trace := by
  induction l with
  | nil => simp [unionList]
  | cons A l ih =>
    rw [unionList, trace_append, ih]
    ext x
    simp

/-- The union of a finite family of presentations. -/
def unionFinset (S : Finset X) (T : X → PolygonalTrace E) : PolygonalTrace E :=
  unionList (S.toList.map T)

theorem trace_unionFinset (S : Finset X) (T : X → PolygonalTrace E) :
    (unionFinset S T).trace = ⋃ x ∈ S, (T x).trace := by
  rw [unionFinset, trace_unionList]
  ext y
  simp

variable [MeasurableSpace E] [BorelSpace E]

/-- Union mass is at most the sum of the masses. -/
theorem mass_unionFinset_le (S : Finset X) (T : X → PolygonalTrace E) (w : E → ℝ≥0∞) :
    (unionFinset S T).mass w ≤ ∑ x ∈ S, (T x).mass w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [mass, trace_unionFinset]
  | @insert a S ha ih =>
    have htr : (unionFinset (insert a S) T).trace =
        (T a).trace ∪ (unionFinset S T).trace := by
      rw [trace_unionFinset, trace_unionFinset, Finset.set_biUnion_insert]
    calc (unionFinset (insert a S) T).mass w
        = ∫⁻ x in (T a).trace ∪ (unionFinset S T).trace, w x ∂(Measure.hausdorffMeasure 1) := by
          rw [mass, htr]
      _ ≤ (T a).mass w + (unionFinset S T).mass w := lintegral_union_le w _ _
      _ ≤ (T a).mass w + ∑ x ∈ S, (T x).mass w := add_le_add le_rfl ih
      _ = ∑ x ∈ insert a S, (T x).mass w := by rw [Finset.sum_insert ha]

/-- Mass of an appended presentation is at most the sum of the masses. -/
theorem mass_append_le (A B : PolygonalTrace E) (w : E → ℝ≥0∞) :
    (A.append B).mass w ≤ A.mass w + B.mass w := by
  rw [mass, trace_append]
  exact lintegral_union_le w _ _

end PolygonalTrace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chains of realized edges give connected subsets of the union trace. -/
theorem realizedGraph_chain (S : Finset (X × X)) (T : X × X → PolygonalTrace E) (pt : X → E)
    (hreal : ∀ p ∈ S, IsConnected (T p).trace ∧ pt p.1 ∈ (T p).trace ∧ pt p.2 ∈ (T p).trace)
    {x y : X} (hxy : Relation.ReflTransGen (fun a b => (a, b) ∈ S) x y) :
    ∃ t ⊆ (PolygonalTrace.unionFinset S T).trace ∪ {pt x},
      pt x ∈ t ∧ pt y ∈ t ∧ IsConnected t := by
  induction hxy with
  | refl => exact ⟨{pt x}, subset_union_right, rfl, rfl, isConnected_singleton⟩
  | @tail b c _ hbc ih =>
    obtain ⟨t, ht, hxt, hbt, htc⟩ := ih
    obtain ⟨hTc, hb, hc⟩ := hreal (b, c) hbc
    refine ⟨t ∪ (T (b, c)).trace, ?_, Or.inl hxt, Or.inr hc,
      IsConnected.union ⟨pt b, hbt, hb⟩ htc hTc⟩
    apply union_subset ht
    intro z hz
    left
    rw [PolygonalTrace.trace_unionFinset]
    exact mem_iUnion₂.mpr ⟨(b, c), hbc, hz⟩

/-- **SV-08.7, connectivity of the realized core.** -/
theorem realizedGraph_connected (S : Finset (X × X)) (T : X × X → PolygonalTrace E)
    (pt : X → E) (V₀ : Set X)
    (hreal : ∀ p ∈ S, IsConnected (T p).trace ∧ pt p.1 ∈ (T p).trace ∧ pt p.2 ∈ (T p).trace)
    (hS : ∀ p ∈ S, p.1 ∈ V₀)
    (hconn : ∀ x ∈ V₀, ∀ y ∈ V₀, Relation.ReflTransGen (fun a b => (a, b) ∈ S) x y)
    {x₀ x₁ : X} (hx₀ : x₀ ∈ V₀) (hx₁ : x₁ ∈ V₀) (hne : x₀ ≠ x₁) :
    (∀ x ∈ V₀, pt x ∈ (PolygonalTrace.unionFinset S T).trace) ∧
      IsConnected (PolygonalTrace.unionFinset S T).trace := by
  have hvert : ∀ x ∈ V₀, pt x ∈ (PolygonalTrace.unionFinset S T).trace := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ V₀, y ≠ x := by
      by_cases h : x = x₀
      · exact ⟨x₁, hx₁, by rw [h]; exact hne.symm⟩
      · exact ⟨x₀, hx₀, fun h' => h h'.symm⟩
    rcases Relation.ReflTransGen.cases_head (hconn x hx y hy) with h0 | ⟨u, hxu, -⟩
    · exact absurd h0.symm hyx
    · rw [PolygonalTrace.trace_unionFinset]
      exact mem_iUnion₂.mpr ⟨(x, u), hxu, (hreal (x, u) hxu).2.1⟩
  refine ⟨hvert, ⟨pt x₀, hvert x₀ hx₀⟩, ?_⟩
  apply isPreconnected_of_forall (pt x₀)
  intro y hy
  have hy' := hy
  rw [PolygonalTrace.trace_unionFinset] at hy'
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hy'
  obtain ⟨t, ht, hx0t, hpt, htc⟩ := realizedGraph_chain S T pt hreal (hconn x₀ hx₀ p.1 (hS p hp))
  refine ⟨t ∪ (T p).trace, ?_, Or.inl hx0t, Or.inr hyp,
    (IsConnected.union ⟨pt p.1, hpt, (hreal p hp).2.1⟩ htc (hreal p hp).1).isPreconnected⟩
  apply union_subset
  · intro z hz
    rcases ht hz with hz | hz
    · exact hz
    · rw [mem_singleton_iff.mp hz]; exact hvert x₀ hx₀
  · intro z hz
    rw [PolygonalTrace.trace_unionFinset]
    exact mem_iUnion₂.mpr ⟨p, hp, hz⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- **SV-08.7, mass of the realized core.** Each abstract edge is realized once; the union mass is
at most the sum of the realization masses, hence at most `#S · c` if each costs at most `c`. -/
theorem realizedGraph_mass_le (S : Finset (X × X)) (T : X × X → PolygonalTrace E)
    (w : E → ℝ≥0∞) (c : ℝ≥0∞) (hc : ∀ p ∈ S, (T p).mass w ≤ c) :
    (PolygonalTrace.unionFinset S T).mass w ≤ (S.card : ℝ≥0∞) * c := by
  calc (PolygonalTrace.unionFinset S T).mass w ≤ ∑ p ∈ S, (T p).mass w :=
        PolygonalTrace.mass_unionFinset_le S T w
    _ ≤ ∑ _p ∈ S, c := Finset.sum_le_sum hc
    _ = (S.card : ℝ≥0∞) * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **SV-08.13, the one-core replacement network.** Given one connected core presentation `G` and,
for each of finitely many arms, an attachment presentation `A j` whose trace is connected, meets the
core trace and meets the arm's image `arm j`, the network `G ∪ ⋃ A j` is an exact polygonal network
that is connected, contains the core, meets every arm, and has mass at most
`relative · ∑ len_j + coreBudget`. The core is charged once; `k = 0` is allowed. -/
theorem oneCore_network {k : ℕ} (G : PolygonalTrace E) (A : Fin k → PolygonalTrace E)
    (arm : Fin k → Set E) (w : E → ℝ≥0∞) (relative coreBudget : ℝ≥0∞) (len : Fin k → ℝ≥0∞)
    (hG : IsConnected G.trace) (hA : ∀ j, IsConnected (A j).trace)
    (hmeet : ∀ j, (G.trace ∩ (A j).trace).Nonempty)
    (harm : ∀ j, ((A j).trace ∩ arm j).Nonempty)
    (hcore : G.mass w ≤ coreBudget) (hattach : ∀ j, (A j).mass w ≤ relative * len j) :
    let net := G.append (PolygonalTrace.unionFinset Finset.univ A)
    IsConnected net.trace ∧ G.trace ⊆ net.trace ∧ (∀ j, (net.trace ∩ arm j).Nonempty) ∧
      net.mass w ≤ relative * ∑ j, len j + coreBudget := by
  intro net
  have htr : net.trace = G.trace ∪ ⋃ j, (A j).trace := by
    simp only [net, PolygonalTrace.trace_append, PolygonalTrace.trace_unionFinset,
      Finset.mem_univ, iUnion_true]
  refine ⟨?_, ?_, fun j => ?_, ?_⟩
  · rw [htr]
    exact isConnected_core_union_paths G A hG hA hmeet
  · rw [htr]; exact subset_union_left
  · obtain ⟨x, hxA, hxarm⟩ := harm j
    refine ⟨x, ?_, hxarm⟩
    rw [htr]
    exact Or.inr (mem_iUnion.mpr ⟨j, hxA⟩)
  · have h := finiteFamily_coreMass_le G A w relative coreBudget len hcore hattach
    rw [PolygonalTrace.mass, htr]
    exact h

end PositiveQMetric

#print axioms PositiveQMetric.realizedGraph_connected
#print axioms PositiveQMetric.realizedGraph_mass_le
#print axioms PositiveQMetric.oneCore_network
