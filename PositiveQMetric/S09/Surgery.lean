import PositiveQMetric.S09.GraphRouting

/-!
# Exterior-preserving surgery of a finite polygonal graph (SV-09.7)

Blueprint step SV-09.7; paper Lemma 9.2 and (9.4), PDF p. 34, text lines
1806–1833 ("Truncate the old graph across the buffer band ... attach, by
Proposition 8.2, to the same connected core").

Everything here is deterministic and concerns the actual §6 polygonal traces
(`PolygonalTrace`, union mass counting a common edge once). The cut is made
at the closed sup-norm box `obox v r₀`ᶜ; the components of the remaining old
graph that reach outside `obox v r₁` are retained in full (so every old point
outside `obox v r₁` survives), each retained component contributes one crossing
arm of the closed test band `cbox v r₁ \ obox v r₀`, and every arm is attached
to one common connected core. Distinct retained components are disjoint, so
the arm masses add up to at most the old mass in the test band: the core is
paid once, whatever the number of components.

The per-outcome content of Proposition 8.2 enters only as the hypothesis
`hattach` (a connected core `K` and, for every crossing arm of the test band,
an attaching polygonal path of relative cost `coef`), never as a conclusion.
-/

noncomputable section

open Set MeasureTheory Topology
open HigherDimLFPP.DGZ
open scoped ENNReal

namespace PositiveQMetric

/-! ### Finite polygonal presentations -/

namespace PolygonalTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polygonal trace whose edges are the nondegenerate members of a finite
family of endpoint pairs. -/
def ofFamily {ι : Type*} [Finite ι] (a b : ι → E) : PolygonalTrace E where
  edgeCount := Nat.card {i // a i ≠ b i}
  start k := a ((Finite.equivFin {i // a i ≠ b i}).symm k).1
  finish k := b ((Finite.equivFin {i // a i ≠ b i}).symm k).1
  nondegenerate k := ((Finite.equivFin {i // a i ≠ b i}).symm k).2

theorem trace_ofFamily {ι : Type*} [Finite ι] (a b : ι → E) :
    (ofFamily a b).trace = ⋃ i, ⋃ (_ : a i ≠ b i), segment ℝ (a i) (b i) := by
  ext x
  simp only [trace, ofFamily, mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, ((Finite.equivFin {i // a i ≠ b i}).symm k).2, hk⟩
  · rintro ⟨i, hi, hx⟩
    refine ⟨Finite.equivFin {i // a i ≠ b i} ⟨i, hi⟩, ?_⟩
    simpa using hx

/-- The empty polygonal trace. -/
def empty : PolygonalTrace E where
  edgeCount := 0
  start := Fin.elim0
  finish := Fin.elim0
  nondegenerate := fun k => Fin.elim0 k

theorem trace_empty : (empty : PolygonalTrace E).trace = ∅ := by
  ext x
  simp [trace, empty]

/-- The union of finitely many polygonal traces is polygonal. -/
def iUnionFamily {ι : Type*} [Finite ι] (A : ι → PolygonalTrace E) : PolygonalTrace E :=
  ofFamily (ι := Σ i, Fin (A i).edgeCount)
    (fun p => (A p.1).start p.2) (fun p => (A p.1).finish p.2)

theorem trace_iUnionFamily {ι : Type*} [Finite ι] (A : ι → PolygonalTrace E) :
    (iUnionFamily A).trace = ⋃ i, (A i).trace := by
  rw [iUnionFamily, trace_ofFamily]
  ext x
  simp only [mem_iUnion, trace, Sigma.exists]
  constructor
  · rintro ⟨i, k, _, hx⟩
    exact ⟨i, k, hx⟩
  · rintro ⟨i, k, hx⟩
    exact ⟨i, k, (A i).nondegenerate k, hx⟩

end PolygonalTrace

/-! ### Topology of finite unions of closed pieces -/

/-- In a connected finite union of closed pieces with at least two points,
the pieces reduced to a point are redundant. -/
theorem iUnion_eq_iUnion_nontrivial {X ι : Type*} [TopologicalSpace X] [T1Space X]
    [Finite ι] (A : ι → Set X) (hA : ∀ i, IsClosed (A i))
    (hconn : IsPreconnected (⋃ i, A i)) (hnt : (⋃ i, A i).Nontrivial) :
    (⋃ i, A i) = ⋃ i, ⋃ (_ : (A i).Nontrivial), A i := by
  refine Subset.antisymm ?_ (iUnion_mono fun i => iUnion_subset fun _ => Subset.rfl)
  intro x hx
  by_contra hno
  have hsub : ∀ i, x ∈ A i → (A i).Subsingleton := by
    intro i hi
    by_contra hns
    exact hno (mem_iUnion.mpr ⟨i, mem_iUnion.mpr
      ⟨Set.not_subsingleton_iff.mp hns, hi⟩⟩)
  let R : Set X := ⋃ i, ⋃ (_ : x ∉ A i), A i
  have hRc : IsClosed R := isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun _ => hA i
  have hcover : (⋃ i, A i) ⊆ {x} ∪ R := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    by_cases hxi : x ∈ A i
    · exact Or.inl (hsub i hxi hi hxi)
    · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hxi, hi⟩⟩)
  obtain ⟨y, hy, z, hz, hyz⟩ := hnt
  have hRne : ((⋃ i, A i) ∩ R).Nonempty := by
    by_cases hyx : y = x
    · have hzR : z ∈ R := by
        rcases hcover hz with h | h
        · exact absurd (hyx.trans (mem_singleton_iff.mp h).symm) hyz
        · exact h
      exact ⟨z, hz, hzR⟩
    · rcases hcover hy with h | h
      · exact absurd (mem_singleton_iff.mp h) hyx
      · exact ⟨y, hy, h⟩
  obtain ⟨u, _, hu1, hu2⟩ := isPreconnected_closed_iff.mp hconn {x} R isClosed_singleton
    hRc hcover ⟨x, hx, rfl⟩ hRne
  rw [mem_singleton_iff] at hu1
  subst hu1
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu2
  obtain ⟨hxi, hxA⟩ := mem_iUnion.mp hi
  exact hxi hxA

/-- **Boundary bumping for finite unions of pieces.** If a closed connected
set `Y` meets an open set `B`, and `Y \ B` is a finite union of closed
preconnected pieces, then every component of `Y \ B` meets `closure B`. -/
theorem connectedComponentIn_diff_meets_closure {X ι : Type*} [TopologicalSpace X]
    [Finite ι] (A : ι → Set X) (hAc : ∀ i, IsClosed (A i))
    (hAp : ∀ i, IsPreconnected (A i)) {Y B : Set X}
    (hYconn : IsPreconnected Y) (hYB : Y \ B = ⋃ i, A i)
    (hmeet : (Y ∩ B).Nonempty) {x : X} (hx : x ∈ Y \ B) :
    (connectedComponentIn (Y \ B) x ∩ closure B).Nonempty := by
  by_contra hno
  rw [not_nonempty_iff_eq_empty] at hno
  set C := connectedComponentIn (Y \ B) x with hCdef
  have hCeq := connectedComponentIn_eq_union_pieces A hAp x
  rw [← hYB] at hCeq
  have hCc : IsClosed C := by
    rw [hCdef, hCeq]
    exact (Set.toFinite _).isClosed_biUnion fun i _ => hAc i
  -- pieces meeting `C` lie in `C`
  have hpiece : ∀ i, (A i ∩ C).Nonempty → A i ⊆ C := by
    rintro i ⟨y, hyi, hyC⟩
    have hsub : A i ⊆ connectedComponentIn (Y \ B) y :=
      (hAp i).subset_connectedComponentIn hyi (hYB ▸ subset_iUnion A i)
    rwa [← connectedComponentIn_eq hyC] at hsub
  let R : Set X := ⋃ i, ⋃ (_ : ¬ A i ⊆ C), A i
  have hRc : IsClosed R := isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun _ => hAc i
  have hRC : R ∩ C = ∅ := by
    ext y
    simp only [R, mem_inter_iff, mem_iUnion, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨i, hi, hyi⟩ hyC
    exact hi (hpiece i ⟨y, hyi, hyC⟩)
  let T : Set X := R ∪ closure B
  have hTc : IsClosed T := hRc.union isClosed_closure
  have hcover : Y ⊆ C ∪ T := by
    intro y hy
    by_cases hyB : y ∈ closure B
    · exact Or.inr (Or.inr hyB)
    · have hy' : y ∈ ⋃ i, A i := hYB ▸ ⟨hy, fun h => hyB (subset_closure h)⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy'
      by_cases hAC : A i ⊆ C
      · exact Or.inl (hAC hi)
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hAC, hi⟩⟩))
  have hxC : x ∈ C := mem_connectedComponentIn hx
  obtain ⟨b, hbY, hbB⟩ := hmeet
  obtain ⟨u, _, huC, huT⟩ := isPreconnected_closed_iff.mp hYconn C T hCc hTc hcover
    ⟨x, hx.1, hxC⟩ ⟨b, hbY, Or.inr (subset_closure hbB)⟩
  rcases huT with huR | huB
  · have : u ∈ R ∩ C := ⟨huR, huC⟩
    rw [hRC] at this
    exact this
  · have : u ∈ C ∩ closure B := ⟨huC, huB⟩
    rw [hno] at this
    exact this

/-- A connected finite union of compact convex pieces of segments, with at
least two points, is the trace of a finite polygonal graph. -/
theorem exists_polygonalTrace_eq_iUnion {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] (A : ι → Set E) (hAc : ∀ i, IsCompact (A i))
    (hAv : ∀ i, Convex ℝ (A i)) (hAseg : ∀ i, ∃ a b : E, A i ⊆ segment ℝ a b)
    (hconn : IsPreconnected (⋃ i, A i)) (hnt : (⋃ i, A i).Nontrivial) :
    ∃ P : PolygonalTrace E, P.trace = ⋃ i, A i := by
  classical
  have hrep : ∀ i, ∃ p : E × E, A i = segment ℝ p.1 p.2 ∨ (A i = ∅ ∧ p.1 = p.2) := by
    intro i
    rcases (A i).eq_empty_or_nonempty with he | hne
    · exact ⟨(0, 0), Or.inr ⟨he, rfl⟩⟩
    · obtain ⟨a, b, hab⟩ := hAseg i
      obtain ⟨p, q, hpq⟩ := compact_convex_subset_segment_eq (hAc i) (hAv i) hne hab
      exact ⟨(p, q), Or.inl hpq⟩
  choose p hp using hrep
  refine ⟨PolygonalTrace.ofFamily (fun i => (p i).1) (fun i => (p i).2), ?_⟩
  rw [PolygonalTrace.trace_ofFamily,
    iUnion_eq_iUnion_nontrivial A (fun i => (hAc i).isClosed) hconn hnt]
  apply iUnion_congr
  intro i
  rcases hp i with h | ⟨he, heq⟩
  · rw [h]
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hne, hx⟩
      exact ⟨⟨(p i).1, left_mem_segment ℝ _ _, (p i).2, right_mem_segment ℝ _ _, hne⟩, hx⟩
    · rintro ⟨hnt', hx⟩
      refine ⟨fun heq => ?_, hx⟩
      rw [heq, segment_same] at hnt'
      exact not_nontrivial_singleton hnt'
  · rw [he]
    ext x
    simp [heq]

/-- The closed sup-norm box is convex. -/
theorem convex_cbox' {d : ℕ} (c : Space d) (r : ℝ) : Convex ℝ (cbox c r) := by
  intro x hx y hy u v hu hv huv j
  change |u * x j + v * y j - c j| ≤ r
  calc
    _ = |u * (x j - c j) + v * (y j - c j)| := by
      congr 1
      calc
        _ = u * x j + v * y j - (u + v) * c j := by rw [huv, one_mul]
        _ = _ := by ring
    _ ≤ |u * (x j - c j)| + |v * (y j - c j)| := abs_add_le _ _
    _ = u * |x j - c j| + v * |y j - c j| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ u * r + v * r :=
      add_le_add (mul_le_mul_of_nonneg_left (hx j) hu) (mul_le_mul_of_nonneg_left (hy j) hv)
    _ = r := by rw [← add_mul, huv, one_mul]

theorem cbox_subset_obox_of_lt {d : ℕ} (c : Space d) {r s : ℝ} (hrs : r < s) :
    cbox c r ⊆ obox c s := fun _ hx i => (hx i).trans_lt hrs

theorem obox_subset_obox_of_le {d : ℕ} (c : Space d) {r s : ℝ} (hrs : r ≤ s) :
    obox c r ⊆ obox c s := fun _ hx i => (hx i).trans_le hrs

/-- The closure of the open box is inside the closed box. -/
theorem s09_closure_obox_subset_cbox {d : ℕ} (c : Space d) (r : ℝ) :
    closure (obox c r) ⊆ cbox c r :=
  closure_minimal (obox_subset_cbox c r) (isClosed_cbox c r)

/-- The closure of the exterior of a closed box avoids the open box. -/
theorem closure_compl_cbox_subset {d : ℕ} (c : Space d) (r : ℝ) :
    closure (cbox c r)ᶜ ⊆ (obox c r)ᶜ :=
  closure_minimal (compl_subset_compl.mpr (obox_subset_cbox c r))
    (isOpen_obox c r).isClosed_compl

/-! ### The surgery -/

/-- A crossing arm of the closed test band `cbox v r₁ \ obox v r₀`: a connected
finite polygonal trace inside the band meeting the inner and the outer
boundary spheres (Proposition 8.2's arms, in trace form). -/
def IsBandCrossing {d : ℕ} (v : Space d) (r₀ r₁ : ℝ) (P : PolygonalTrace (Space d)) : Prop :=
  IsConnected P.trace ∧ P.trace ⊆ cbox v r₁ \ obox v r₀ ∧
    (P.trace ∩ (cbox v r₀ \ obox v r₀)).Nonempty ∧
    (P.trace ∩ (cbox v r₁ \ obox v r₁)).Nonempty

/-- The per-outcome content of Proposition 8.2 consumed by the surgery: one
connected core `K` in the working region `A`, and for every crossing arm of the
test band an attaching polygonal path in `A`, meeting the arm and the core, of
mass at most `coef` times the arm's mass. -/
def CoreAttaches {d : ℕ} (w : Space d → ℝ≥0∞) (v : Space d) (r₀ r₁ : ℝ)
    (A : Set (Space d)) (K : PolygonalTrace (Space d)) (coef : ℝ≥0∞) : Prop :=
  IsConnected K.trace ∧ K.trace ⊆ A ∧
    ∀ P : PolygonalTrace (Space d), IsBandCrossing v r₀ r₁ P →
      ∃ γ : PolygonalTrace (Space d), IsConnected γ.trace ∧ γ.trace ⊆ A ∧
        (γ.trace ∩ P.trace).Nonempty ∧ (γ.trace ∩ K.trace).Nonempty ∧
        γ.mass w ≤ coef * P.mass w

/-- The component of a finite union of preconnected pieces, as a union over
the pieces it contains. -/
theorem connectedComponentIn_eq_iUnion_subtype {X ι : Type*} [TopologicalSpace X]
    (A : ι → Set X) (hA : ∀ i, IsPreconnected (A i)) (x : X) :
    connectedComponentIn (⋃ i, A i) x =
      ⋃ i : {i | A i ⊆ connectedComponentIn (⋃ j, A j) x}, A i.1 := by
  have h := connectedComponentIn_eq_union_pieces A hA x
  rw [biUnion_eq_iUnion] at h
  exact h

/-- Data attached to one retained exterior component `C` of the old graph:
`C` is itself a finite polygonal trace, and it contains a crossing arm of the
test band. -/
theorem exists_component_trace_and_arm {d : ℕ} (G : PolygonalTrace (Space d))
    (hG : IsConnected G.trace) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    (hmeet : (G.trace ∩ obox v r₀).Nonempty) {x : Space d}
    (hx : x ∈ G.trace \ obox v r₀)
    (hout : ¬ connectedComponentIn (G.trace \ obox v r₀) x ⊆ obox v r₁) :
    ∃ Ctr P : PolygonalTrace (Space d),
      Ctr.trace = connectedComponentIn (G.trace \ obox v r₀) x ∧
      P.trace ⊆ connectedComponentIn (G.trace \ obox v r₀) x ∧
      IsBandCrossing v r₀ r₁ P := by
  classical
  set Y' := G.trace \ obox v r₀ with hY'
  set C := connectedComponentIn Y' x with hCdef
  let piece : Fin G.edgeCount × Fin d × Bool → Set (Space d) := exteriorEdgePiece G v r₀
  have hunion : Y' = ⋃ u, piece u := (union_exteriorEdgePiece G v r₀).symm
  have hpc : ∀ u, IsCompact (piece u) := isCompact_exteriorEdgePiece G v r₀
  have hpv : ∀ u, Convex ℝ (piece u) := convex_exteriorEdgePiece G v r₀
  have hpseg : ∀ u, ∃ a b : Space d, piece u ⊆ segment ℝ a b :=
    fun u => ⟨_, _, inter_subset_left⟩
  -- the component as a union of its pieces
  have hCeq : C = ⋃ u : {u | piece u ⊆ C}, piece u.1 := by
    have h := connectedComponentIn_eq_iUnion_subtype piece
      (fun u => (hpv u).isPreconnected) x
    rw [← hunion] at h
    exact h
  have hCsub : C ⊆ Y' := connectedComponentIn_subset _ _
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  -- an inner boundary point, by boundary bumping
  obtain ⟨p₀, hp₀C, hp₀cl⟩ := connectedComponentIn_diff_meets_closure piece
    (fun u => (hpc u).isClosed) (fun u => (hpv u).isPreconnected) hG.isPreconnected
    hunion hmeet hx
  have hp₀in : p₀ ∈ cbox v r₀ \ obox v r₀ :=
    ⟨s09_closure_obox_subset_cbox v r₀ hp₀cl, (hCsub hp₀C).2⟩
  obtain ⟨q, hqC, hqout⟩ := not_subset.mp hout
  have hp₀q : p₀ ≠ q := by
    rintro rfl
    exact hqout (cbox_subset_obox_of_lt v hr hp₀in.1)
  -- the component is a polygonal trace
  obtain ⟨Ctr, hCtr⟩ := exists_polygonalTrace_eq_iUnion (fun u : {u | piece u ⊆ C} => piece u.1)
    (fun u => hpc u.1) (fun u => hpv u.1) (fun u => hpseg u.1)
    (hCeq ▸ hCpre) (hCeq ▸ ⟨p₀, hp₀C, q, hqC, hp₀q⟩)
  -- the arm: the component of `C ∩ cbox v r₁` through `p₀`
  let piece' : {u | piece u ⊆ C} → Set (Space d) := fun u => piece u.1 ∩ cbox v r₁
  have hCcap : C ∩ cbox v r₁ = ⋃ u, piece' u := by
    conv_lhs => rw [hCeq]
    exact iUnion_inter _ _
  have hp'c : ∀ u, IsCompact (piece' u) := fun u => (hpc u.1).inter_right (isClosed_cbox v r₁)
  have hp'v : ∀ u, Convex ℝ (piece' u) := fun u => (hpv u.1).inter (convex_cbox' v r₁)
  set P := connectedComponentIn (C ∩ cbox v r₁) p₀ with hPdef
  have hp₀cap : p₀ ∈ C ∩ cbox v r₁ :=
    ⟨hp₀C, (cbox_subset_obox_of_lt v hr hp₀in.1) |> obox_subset_cbox v r₁⟩
  have hPsub : P ⊆ C ∩ cbox v r₁ := connectedComponentIn_subset _ _
  have hp₀P : p₀ ∈ P := mem_connectedComponentIn hp₀cap
  have hPpre : IsPreconnected P := isPreconnected_connectedComponentIn
  -- the arm reaches the outer sphere
  have hPout : (P ∩ (cbox v r₁ \ obox v r₁)).Nonempty := by
    by_cases hCin : C ⊆ cbox v r₁
    · have hCP : C ⊆ P := hCpre.subset_connectedComponentIn hp₀C
        (subset_inter Subset.rfl hCin)
      exact ⟨q, hCP hqC, hCin hqC, hqout⟩
    · obtain ⟨y, hyC, hyout⟩ := not_subset.mp hCin
      have hdiff : C \ (cbox v r₁)ᶜ = ⋃ u, piece' u := by
        rw [sdiff_compl]; exact hCcap
      obtain ⟨z, hzP, hzcl⟩ := connectedComponentIn_diff_meets_closure piece'
        (fun u => (hp'c u).isClosed) (fun u => (hp'v u).isPreconnected) hCpre hdiff
        ⟨y, hyC, hyout⟩ (show p₀ ∈ C \ (cbox v r₁)ᶜ by rw [sdiff_compl]; exact hp₀cap)
      have hzP' : z ∈ P := by
        rw [hPdef, ← sdiff_compl]
        exact hzP
      exact ⟨z, hzP', (hPsub hzP').2, closure_compl_cbox_subset v r₁ hzcl⟩
  obtain ⟨z, hzP, hzsph⟩ := hPout
  have hp₀z : p₀ ≠ z := by
    rintro rfl
    exact hzsph.2 (cbox_subset_obox_of_lt v hr hp₀in.1)
  -- the arm is a polygonal trace
  have hPeq : P = ⋃ u : {u | piece' u ⊆ P}, piece' u.1 := by
    have h := connectedComponentIn_eq_iUnion_subtype piece'
      (fun u => (hp'v u).isPreconnected) p₀
    rw [← hCcap] at h
    exact h
  obtain ⟨Ptr, hPtr⟩ := exists_polygonalTrace_eq_iUnion
    (fun u : {u | piece' u ⊆ P} => piece' u.1) (fun u => hp'c u.1) (fun u => hp'v u.1)
    (fun u => let ⟨a, b, h⟩ := hpseg u.1.1; ⟨a, b, inter_subset_left.trans h⟩)
    (hPeq ▸ hPpre) (hPeq ▸ ⟨p₀, hp₀P, z, hzP, hp₀z⟩)
  have hPtrP : Ptr.trace = P := hPtr.trans hPeq.symm
  refine ⟨Ctr, Ptr, hCtr.trans hCeq.symm, ?_, ?_⟩
  · rw [hPtrP]; exact hPsub.trans inter_subset_left
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hPtrP]; exact ⟨⟨p₀, hp₀P⟩, hPpre⟩
    · rw [hPtrP]
      intro y hy
      exact ⟨(hPsub hy).2, (hCsub (hPsub hy).1).2⟩
    · rw [hPtrP]; exact ⟨p₀, hp₀P, hp₀in⟩
    · rw [hPtrP]; exact ⟨z, hzP, hzsph⟩

/-- **SV-09.7, global exterior-preserving surgery.** Given the core data of
Proposition 8.2 for the test band `cbox v r₁ \ obox v r₀`, a connected finite
polygonal graph `G` has a connected polygonal replacement `G'` which

* contains every connected part of the old exterior `G \ obox v r₀` that leaves
  `obox v r₁` (in particular every old point outside `obox v r₁`),
* consists of old exterior points, the core, and new attaching paths `Γ` in the
  working region `A` (so it avoids any forbidden set inside `obox v r₀` that `A`
  avoids),
* is the old graph itself if that never entered `obox v r₀`, and otherwise contains the core,
* and pays the core once plus `coef` times the old mass in the test band. -/
theorem global_exterior_surgery {d : ℕ} (G : PolygonalTrace (Space d))
    (hG : IsConnected G.trace) (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    (w : Space d → ℝ≥0∞) {A : Set (Space d)} {K : PolygonalTrace (Space d)}
    {coef : ℝ≥0∞} (hcore : CoreAttaches w v r₀ r₁ A K coef) :
    ∃ G' Γ : PolygonalTrace (Space d),
      IsConnected G'.trace ∧
      (∀ S : Set (Space d), IsPreconnected S → S ⊆ G.trace \ obox v r₀ →
        ¬ S ⊆ obox v r₁ → S ⊆ G'.trace) ∧
      G'.trace ⊆ (G.trace \ obox v r₀) ∪ K.trace ∪ Γ.trace ∧
      ((G.trace ∩ obox v r₀ = ∅ ∧ G'.trace = G.trace) ∨ K.trace ⊆ G'.trace) ∧
      Γ.trace ⊆ A ∧
      Γ.mass w ≤ coef *
        ∫⁻ x in G.trace ∩ (cbox v r₁ \ obox v r₀), w x ∂(Measure.hausdorffMeasure 1) := by
  classical
  by_cases hmeet : (G.trace ∩ obox v r₀).Nonempty
  swap
  · -- nothing to cut
    rw [not_nonempty_iff_eq_empty] at hmeet
    have hGdiff : G.trace \ obox v r₀ = G.trace := by
      ext y
      refine ⟨fun h => h.1, fun hy => ⟨hy, fun h => ?_⟩⟩
      have : y ∈ G.trace ∩ obox v r₀ := ⟨hy, h⟩
      rw [hmeet] at this
      exact this
    refine ⟨G, PolygonalTrace.empty, hG, fun S _ hS _ => hS.trans (fun _ h => h.1), ?_,
      Or.inl ⟨hmeet, rfl⟩, ?_, ?_⟩
    · rw [hGdiff]; exact subset_union_left.trans subset_union_left
    · rw [PolygonalTrace.trace_empty]; exact empty_subset _
    · simp [PolygonalTrace.mass, PolygonalTrace.trace_empty]
  set Y' := G.trace \ obox v r₀ with hY'
  -- the retained components
  let 𝒞 : Set (Set (Space d)) := {C | ∃ x ∈ Y', C = connectedComponentIn Y' x ∧ ¬ C ⊆ obox v r₁}
  let piece : Fin G.edgeCount × Fin d × Bool → Set (Space d) := exteriorEdgePiece G v r₀
  have hunion : Y' = ⋃ u, piece u := (union_exteriorEdgePiece G v r₀).symm
  have hfin : 𝒞.Finite := by
    apply (finite_range (fun u => if h : (piece u).Nonempty then
      connectedComponentIn Y' h.some else ∅)).subset
    rintro C ⟨x, hx, rfl, _⟩
    have hx' : x ∈ ⋃ u, piece u := hunion ▸ hx
    obtain ⟨u, hu⟩ := mem_iUnion.mp hx'
    refine ⟨u, ?_⟩
    have hne : (piece u).Nonempty := ⟨x, hu⟩
    simp only [hne, ↓reduceDIte]
    have hsub : piece u ⊆ connectedComponentIn Y' x :=
      (convex_exteriorEdgePiece G v r₀ u).isPreconnected.subset_connectedComponentIn hu
        (hunion ▸ subset_iUnion piece u)
    exact (connectedComponentIn_eq (hsub hne.some_mem)).symm
  have : Finite 𝒞 := hfin.to_subtype
  have hdata : ∀ c : 𝒞, ∃ Ctr P γ : PolygonalTrace (Space d),
      Ctr.trace = c.1 ∧ P.trace ⊆ c.1 ∧ IsBandCrossing v r₀ r₁ P ∧
      IsConnected γ.trace ∧ γ.trace ⊆ A ∧ (γ.trace ∩ P.trace).Nonempty ∧
      (γ.trace ∩ K.trace).Nonempty ∧ γ.mass w ≤ coef * P.mass w := by
    rintro ⟨C, x, hx, rfl, hout⟩
    obtain ⟨Ctr, P, hCtr, hP, hcross⟩ :=
      exists_component_trace_and_arm G hG v hr hmeet hx hout
    obtain ⟨γ, hγ⟩ := hcore.2.2 P hcross
    exact ⟨Ctr, P, γ, hCtr, hP, hcross, hγ⟩
  choose Ctr P γ hCtr hP hcross hγconn hγA hγP hγK hγmass using hdata
  have hcsub : ∀ c : 𝒞, c.1 ⊆ Y' := by
    rintro ⟨C, x, hx, rfl, _⟩
    exact connectedComponentIn_subset _ _
  have hcpre : ∀ c : 𝒞, IsPreconnected c.1 := by
    rintro ⟨C, x, hx, rfl, _⟩
    exact isPreconnected_connectedComponentIn
  have hdisj : Pairwise (Function.onFun Disjoint fun c : 𝒞 => c.1) := by
    rintro ⟨C₁, x₁, hx₁, rfl, _⟩ ⟨C₂, x₂, hx₂, rfl, _⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    apply Subtype.ext
    exact (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm
  let Γ : PolygonalTrace (Space d) := PolygonalTrace.iUnionFamily γ
  let G' : PolygonalTrace (Space d) :=
    (PolygonalTrace.iUnionFamily Ctr).append (K.append Γ)
  have hΓtr : Γ.trace = ⋃ c, (γ c).trace := PolygonalTrace.trace_iUnionFamily γ
  have hG'tr : G'.trace = (⋃ c : 𝒞, c.1) ∪ (K.trace ∪ ⋃ c, (γ c).trace) := by
    simp only [G', PolygonalTrace.trace_append, PolygonalTrace.trace_iUnionFamily, Γ, hCtr]
  obtain ⟨k₀, hk₀⟩ := hcore.1.nonempty
  refine ⟨G', Γ, ?_, ?_, ?_, Or.inr ?_, ?_, ?_⟩
  · -- connectedness: every piece is joined to the core
    let s : Option 𝒞 → Set (Space d) := fun o => match o with
      | none => K.trace
      | some c => c.1 ∪ (γ c).trace ∪ K.trace
    have hs : G'.trace = ⋃ o, s o := by
      rw [hG'tr]
      ext y
      simp only [mem_union, mem_iUnion, Option.exists, s]
      constructor
      · rintro (⟨c, hc⟩ | hK | ⟨c, hc⟩)
        · exact Or.inr ⟨c, Or.inl (Or.inl hc)⟩
        · exact Or.inl hK
        · exact Or.inr ⟨c, Or.inl (Or.inr hc)⟩
      · rintro (hK | ⟨c, (hc | hc) | hK⟩)
        · exact Or.inr (Or.inl hK)
        · exact Or.inl ⟨c, hc⟩
        · exact Or.inr (Or.inr ⟨c, hc⟩)
        · exact Or.inr (Or.inl hK)
    have hspre : ∀ o, IsPreconnected (s o) := by
      rintro (_ | c)
      · exact hcore.1.isPreconnected
      · have h1 : IsPreconnected (c.1 ∪ (γ c).trace) := by
          obtain ⟨y, hyγ, hyP⟩ := hγP c
          exact (hcpre c).union' ⟨y, hP c hyP, hyγ⟩ (hγconn c).isPreconnected
        obtain ⟨y, hyγ, hyK⟩ := hγK c
        exact h1.union' ⟨y, Or.inr hyγ, hyK⟩ hcore.1.isPreconnected
    have hinter : (⋂ o, s o).Nonempty := by
      refine ⟨k₀, mem_iInter.mpr ?_⟩
      rintro (_ | c)
      · exact hk₀
      · exact Or.inr hk₀
    rw [hs]
    exact ⟨hinter.mono (iInter_subset _ none) |>.mono (subset_iUnion s none),
      isPreconnected_iUnion hinter hspre⟩
  · -- retention of exterior pieces leaving the outer box
    intro S hSpre hSsub hSout
    obtain ⟨x, hxS, hxout⟩ := not_subset.mp hSout
    have hxY : x ∈ Y' := hSsub hxS
    have hmem : connectedComponentIn Y' x ∈ 𝒞 :=
      ⟨x, hxY, rfl, fun h => hxout (h (mem_connectedComponentIn hxY))⟩
    have hSC : S ⊆ connectedComponentIn Y' x :=
      hSpre.subset_connectedComponentIn hxS hSsub
    rw [hG'tr]
    exact hSC.trans ((subset_iUnion (fun c : 𝒞 => c.1) ⟨_, hmem⟩).trans subset_union_left)
  · rw [hG'tr, hΓtr]
    rintro y (hy | hy | hy)
    · obtain ⟨c, hc⟩ := mem_iUnion.mp hy
      exact Or.inl (Or.inl (hcsub c hc))
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hy
  · rw [hG'tr]; exact subset_union_left.trans subset_union_right
  · rw [hΓtr]; exact iUnion_subset hγA
  · -- the mass of the new attachments
    have hPmeas : ∀ c, MeasurableSet (P c).trace := fun c => (P c).measurableSet_trace
    have hPdisj : Pairwise (Function.onFun Disjoint fun c => (P c).trace) := by
      intro c₁ c₂ hne
      exact (hdisj hne).mono (hP c₁) (hP c₂)
    have hPband : (⋃ c, (P c).trace) ⊆ G.trace ∩ (cbox v r₁ \ obox v r₀) := by
      refine iUnion_subset fun c => subset_inter ?_ (hcross c).2.1
      exact (hP c).trans ((hcsub c).trans (fun _ h => h.1))
    calc Γ.mass w = ∫⁻ x in ⋃ c, (γ c).trace, w x ∂(Measure.hausdorffMeasure 1) := by
          rw [PolygonalTrace.mass, hΓtr]
      _ ≤ ∑' c, ∫⁻ x in (γ c).trace, w x ∂(Measure.hausdorffMeasure 1) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' c, coef * (P c).mass w := ENNReal.tsum_le_tsum fun c => hγmass c
      _ = coef * ∫⁻ x in ⋃ c, (P c).trace, w x ∂(Measure.hausdorffMeasure 1) := by
          rw [ENNReal.tsum_mul_left, lintegral_iUnion hPmeas hPdisj]
          rfl
      _ ≤ _ := mul_le_mul_right (lintegral_mono_set hPband) _

/-- In particular every old point outside the outer box is retained. -/
theorem global_exterior_surgery_retains {d : ℕ} {G G' : PolygonalTrace (Space d)}
    {v : Space d} {r₀ r₁ : ℝ} (hr : r₀ ≤ r₁)
    (hS : ∀ S : Set (Space d), IsPreconnected S → S ⊆ G.trace \ obox v r₀ →
      ¬ S ⊆ obox v r₁ → S ⊆ G'.trace) :
    G.trace \ obox v r₁ ⊆ G'.trace := by
  intro x hx
  exact hS {x} isPreconnected_singleton
    (singleton_subset_iff.mpr ⟨hx.1, fun h => hx.2 (obox_subset_obox_of_le v hr h)⟩)
    (fun h => hx.2 (h rfl)) rfl

end PositiveQMetric

#print axioms PositiveQMetric.PolygonalTrace.trace_ofFamily
#print axioms PositiveQMetric.PolygonalTrace.trace_iUnionFamily
#print axioms PositiveQMetric.iUnion_eq_iUnion_nontrivial
#print axioms PositiveQMetric.connectedComponentIn_diff_meets_closure
#print axioms PositiveQMetric.exists_polygonalTrace_eq_iUnion
#print axioms PositiveQMetric.exists_component_trace_and_arm
#print axioms PositiveQMetric.global_exterior_surgery
#print axioms PositiveQMetric.global_exterior_surgery_retains
