import PositiveQMetric.Appendix.B23
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Gluing embedded finite trees at their roots (SV-16.6)

The forest-joining argument of paper Lemma 13.17 (lines 3559–3597) must preserve
an actual finite tree, not only a connected rectifiable graph. The gluing theorem
below identifies the union of two rooted embedded finite trees meeting exactly
at their roots with Appendix B.3's literal `FiniteTreeShape.join` realization.
Root-preserving attachment is then proved by induction on the receiving shape,
with explicit interval subdivision. This yields arbitrary-point rerooting and
the genuine one-edge joining step for two disjoint finite forest components.
-/

set_option autoImplicit false
noncomputable section
open Set Topology

namespace PositiveQMetric
open Appendix

/-- The literal rooted-axis gluing map. Its restrictions to both axes are
retained, so adjoining an edge may also retain its free endpoint as the root. -/
private theorem s16_flow_union_embedding {X : Type*} [TopologicalSpace X] [T2Space X]
    (S T : TreeFlowSpace) [T2Space S.Carrier] [T2Space T.Carrier]
    (f : C(S.Carrier, X)) (g : C(T.Carrier, X))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hroot : f S.root = g T.root)
    (hmeet : ∀ a b, f a = g b → a = S.root ∧ b = T.root) :
    ∃ F : C((S.join T).Carrier, X), Function.Injective F ∧
      range F = range f ∪ range g ∧
      (∀ a, F ⟨(a, T.root), Or.inr rfl⟩ = f a) ∧
      (∀ b, F ⟨(S.root, b), Or.inl rfl⟩ = g b) := by
  classical
  let Z := (S.join T).Carrier
  let F : Z → X := fun p => if p.val.2 = T.root then f p.val.1 else g p.val.2
  let A : Set Z := {p | p.val.2 = T.root}
  let B : Set Z := {p | p.val.1 = S.root}
  have hA : IsClosed A := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hB : IsClosed B := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hcover : A ∪ B = univ := by
    ext p
    simp only [mem_union, mem_univ, iff_true]
    exact p.property.symm
  have hFA : ContinuousOn F A := by
    apply (f.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
    intro p hp
    exact ite_eq_left hp
  have hFB : ContinuousOn F B := by
    apply (g.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
    intro p hp
    change (if p.val.2 = T.root then f p.val.1 else g p.val.2) = g p.val.2
    split_ifs with h
    · rw [hp, h, hroot]
    · rfl
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← hcover]
    exact hFA.union_of_isClosed hFB hA hB
  have hFi : Function.Injective F := by
    intro p q hpq
    apply Subtype.ext
    by_cases hp : p.val.2 = T.root
    · by_cases hq : q.val.2 = T.root
      · have heq : f p.val.1 = f q.val.1 := by simpa only [F, hp, hq, ite_true] using hpq
        exact Prod.ext (hf heq) (hp.trans hq.symm)
      · have heq : f p.val.1 = g q.val.2 := by simpa only [F, hp, hq, ite_true, ite_false] using hpq
        exact False.elim (hq (hmeet _ _ heq).2)
    · by_cases hq : q.val.2 = T.root
      · have heq : f q.val.1 = g p.val.2 := by
          simpa only [F, hp, hq, ite_true, ite_false] using hpq.symm
        exact False.elim (hp (hmeet _ _ heq).2)
      · have heq : g p.val.2 = g q.val.2 := by
          simpa only [F, hp, hq, ite_false] using hpq
        exact Prod.ext ((p.property.resolve_right hp).trans (q.property.resolve_right hq).symm)
          (hg heq)
  have hrange : range F = range f ∪ range g := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : p.val.2 = T.root
      · exact Or.inl ⟨p.val.1, (ite_eq_left hp).symm⟩
      · exact Or.inr ⟨p.val.2, (ite_eq_right hp).symm⟩
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨⟨(a, T.root), Or.inr rfl⟩, ite_eq_left rfl⟩
      · refine ⟨⟨(S.root, b), Or.inl rfl⟩, ?_⟩
        change (if b = T.root then f S.root else g b) = g b
        split_ifs with hb
        · rw [hb, hroot]
        · rfl
  refine ⟨⟨F, hFc⟩, hFi, hrange, ?_, ?_⟩
  · intro a
    change (if T.root = T.root then f a else _) = _
    simp only [ite_true]
  · intro b
    change (if b = T.root then f S.root else g b) = g b
    split_ifs with hb
    · rw [hb, hroot]
    · rfl

/-- SV-16.6 local topological gluing, retaining a rooted realization map. -/
theorem s16_rooted_tree_union_embedding {X : Type*} [TopologicalSpace X] [T2Space X]
    (s t : FiniteTreeShape) (f : C(s.Realization, X)) (g : C(t.Realization, X))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hroot : f s.flowSpace.root = g t.flowSpace.root)
    (hmeet : ∀ a b, f a = g b → a = s.flowSpace.root ∧ b = t.flowSpace.root) :
    ∃ F : C((s.join t).Realization, X), Function.Injective F ∧
      range F = range f ∪ range g ∧ F (s.join t).flowSpace.root = f s.flowSpace.root := by
  obtain ⟨F, hFi, hFrange, hleft, _⟩ := s16_flow_union_embedding
    s.flowSpace t.flowSpace f g hf hg hroot hmeet
  exact ⟨F, hFi, hFrange, hleft s.flowSpace.root⟩

/-- Attach an interval at the presented root and retain its free endpoint as
the root, exactly as in the literal `.edge` constructor. -/
private theorem s16_edge_embedding {X : Type*} [TopologicalSpace X] [T2Space X]
    (s : FiniteTreeShape) (f : C(s.Realization, X)) (γ : C(unitInterval, X))
    (hf : Function.Injective f) (hγ : Function.Injective γ)
    (hroot : f s.flowSpace.root = γ 0)
    (hmeet : ∀ a b, f a = γ b → a = s.flowSpace.root ∧ b = 0) :
    ∃ F : C(s.edge.Realization, X), Function.Injective F ∧
      range F = range f ∪ range γ ∧ F s.edge.flowSpace.root = γ 1 := by
  obtain ⟨F, hFi, hFrange, _, hright⟩ := s16_flow_union_embedding
    s.flowSpace TreeFlowSpace.interval f γ hf hγ hroot hmeet
  exact ⟨F, hFi, hFrange, hright 1⟩

/-- SV-16.6: two embedded rooted finite trees meeting exactly at their common
root have an actual finite topological tree as their union. -/
theorem s16_rooted_tree_union {X : Type*} [TopologicalSpace X] [T2Space X]
    (s t : FiniteTreeShape) (f : C(s.Realization, X)) (g : C(t.Realization, X))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hroot : f s.flowSpace.root = g t.flowSpace.root)
    (hmeet : ∀ a b, f a = g b → a = s.flowSpace.root ∧ b = t.flowSpace.root) :
    IsFiniteTopologicalTree ↥(range f ∪ range g) := by
  obtain ⟨F, hFi, hrange, _⟩ := s16_rooted_tree_union_embedding s t f g hf hg hroot hmeet
  have hEmb : IsClosedEmbedding F := F.continuous.isClosedEmbedding hFi
  exact ⟨s.join t, ⟨(hEmb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm⟩⟩

/-- SV-16.6, single-edge attachment at a presented root. An injective arc
meeting the old tree only at its initial endpoint adjoins one genuine leaf edge.
The rooted presentation of the old tree is retained explicitly; the theorem does
not assume that an arbitrary point is already its presented root. -/
theorem s16_attach_arc_at_root {X : Type*} [TopologicalSpace X] [T2Space X]
    (s : FiniteTreeShape) (f : C(s.Realization, X)) (γ : C(unitInterval, X))
    (hf : Function.Injective f) (hγ : Function.Injective γ)
    (hroot : f s.flowSpace.root = γ 0)
    (hmeet : ∀ u, γ u ∈ range f → u = 0) :
    IsFiniteTopologicalTree ↥(range f ∪ range γ) := by
  let t : FiniteTreeShape := .edge .point
  let u : C(t.Realization, unitInterval) :=
    ⟨fun p => unitInterval.symm p.val.2, by fun_prop⟩
  have hu : Function.Injective u := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · change (p.val.1 : Unit) = q.val.1
      exact @Subsingleton.elim Unit inferInstance p.val.1 q.val.1
    · exact unitInterval.symmHomeomorph.injective hpq
  have hus : Function.Surjective u := by
    intro v
    exact ⟨⟨((), unitInterval.symm v), Or.inl rfl⟩, unitInterval.symm_symm v⟩
  have huroot : u t.flowSpace.root = 0 := by
    apply Subtype.ext
    change 1 - (1 : ℝ) = 0
    ring
  let g : C(t.Realization, X) := γ.comp u
  have hg : Function.Injective g := hγ.comp hu
  have hroots : f s.flowSpace.root = g t.flowSpace.root := by
    change f s.flowSpace.root = γ (u t.flowSpace.root)
    rw [huroot]
    exact hroot
  have hcross : ∀ a b, f a = g b → a = s.flowSpace.root ∧ b = t.flowSpace.root := by
    intro a b hab
    have hzero : u b = 0 := hmeet (u b) ⟨a, hab⟩
    have hb : b = t.flowSpace.root := hu (hzero.trans huroot.symm)
    exact ⟨hf (hab.trans ((congrArg g hb).trans hroots.symm)), hb⟩
  have hgrange : range g = range γ := by
    change range (γ ∘ u) = range γ
    rw [Set.range_comp, hus.range_eq, image_univ]
  have htree := s16_rooted_tree_union s t f g hf hg hroots hcross
  exact (congrArg (fun A : Set X => IsFiniteTopologicalTree ↥(range f ∪ A)) hgrange).mp htree

/-! The following private statements form the root-preserving attachment
induction. They are proved locally rather than assumed as tree vocabulary. -/

private def s16_leftAxis (S T : TreeFlowSpace) : C(S.Carrier, (S.join T).Carrier) :=
  ⟨fun a => ⟨(a, T.root), Or.inr rfl⟩, by fun_prop⟩

private def s16_rightAxis (S T : TreeFlowSpace) : C(T.Carrier, (S.join T).Carrier) :=
  ⟨fun b => ⟨(S.root, b), Or.inl rfl⟩, by fun_prop⟩

private theorem s16_axis_range {X : Type*} [TopologicalSpace X]
    (S T : TreeFlowSpace) (f : C((S.join T).Carrier, X)) :
    range f = range (f.comp (s16_leftAxis S T)) ∪ range (f.comp (s16_rightAxis S T)) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    rcases p.property with hp | hp
    · right
      refine ⟨p.val.2, congrArg f ?_⟩
      exact Subtype.ext (Prod.ext hp.symm rfl)
    · left
      refine ⟨p.val.1, congrArg f ?_⟩
      exact Subtype.ext (Prod.ext rfl hp.symm)
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

private def S16RootAttachment {X : Type*} [TopologicalSpace X]
    (s : FiniteTreeShape) : Prop :=
  ∀ (t : FiniteTreeShape) (f : C(s.Realization, X)) (g : C(t.Realization, X))
    (a : s.Realization), Function.Injective f → Function.Injective g →
    f a = g t.flowSpace.root →
    (∀ b c, f b = g c → b = a ∧ c = t.flowSpace.root) →
    ∃ u : FiniteTreeShape, ∃ F : C(u.Realization, X), Function.Injective F ∧
      range F = range f ∪ range g ∧ F u.flowSpace.root = f s.flowSpace.root

private theorem s16_join_attachment_left {X : Type*} [TopologicalSpace X] [T2Space X]
    (s t : FiniteTreeShape) (hs : S16RootAttachment (X := X) s)
    (v : FiniteTreeShape) (f : C((s.join t).Realization, X)) (g : C(v.Realization, X))
    (a : s.Realization) (hf : Function.Injective f) (hg : Function.Injective g)
    (hroot : f (s16_leftAxis s.flowSpace t.flowSpace a) = g v.flowSpace.root)
    (hmeet : ∀ b c, f b = g c →
      b = s16_leftAxis s.flowSpace t.flowSpace a ∧ c = v.flowSpace.root) :
    ∃ u : FiniteTreeShape, ∃ F : C(u.Realization, X), Function.Injective F ∧
      range F = range f ∪ range g ∧ F u.flowSpace.root = f (s.join t).flowSpace.root := by
  let l := s16_leftAxis s.flowSpace t.flowSpace
  let r := s16_rightAxis s.flowSpace t.flowSpace
  let fL := f.comp l
  let fR := f.comp r
  have hl : Function.Injective l := fun a b h => congrArg (fun p => p.val.1) h
  have hr : Function.Injective r := fun a b h => congrArg (fun p => p.val.2) h
  have hmeetL : ∀ b c, fL b = g c → b = a ∧ c = v.flowSpace.root := by
    intro b c hbc
    obtain ⟨hb, hc⟩ := hmeet (l b) c hbc
    exact ⟨hl hb, hc⟩
  obtain ⟨u, H, hHi, hHrange, hHroot⟩ := hs v fL g a (hf.comp hl) hg hroot hmeetL
  have hroots : H u.flowSpace.root = fR t.flowSpace.root := hHroot
  have hcross : ∀ b c, H b = fR c → b = u.flowSpace.root ∧ c = t.flowSpace.root := by
    intro b c hbc
    have hHb : H b ∈ range fL ∪ range g := hHrange ▸ mem_range_self b
    have hc : c = t.flowSpace.root := by
      rcases hHb with ⟨z, hz⟩ | ⟨z, hz⟩
      · have heq : l z = r c := hf (hz.trans hbc)
        exact (congrArg (fun p => p.val.2) heq).symm
      · have heq : r c = l a := (hmeet (r c) z (hbc.symm.trans hz.symm)).1
        exact congrArg (fun p => p.val.2) heq
    exact ⟨hHi (hbc.trans ((congrArg fR hc).trans hroots.symm)), hc⟩
  obtain ⟨F, hFi, hFrange, hFroot⟩ := s16_rooted_tree_union_embedding
    u t H fR hHi (hf.comp hr) hroots hcross
  refine ⟨u.join t, F, hFi, ?_, hFroot.trans hHroot⟩
  rw [hFrange, hHrange]
  have haxis : range f = range fL ∪ range fR := s16_axis_range s.flowSpace t.flowSpace f
  exact (union_right_comm _ _ _).trans
    (congrArg (fun A : Set X => A ∪ range g) haxis.symm)

private def s16_swapAxes (S T : TreeFlowSpace) :
    (S.join T).Carrier ≃ₜ (T.join S).Carrier where
  toFun p := ⟨(p.val.2, p.val.1), p.property.symm⟩
  invFun p := ⟨(p.val.2, p.val.1), p.property.symm⟩
  left_inv p := rfl
  right_inv p := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem s16_join_attachment {X : Type*} [TopologicalSpace X] [T2Space X]
    (s t : FiniteTreeShape) (hs : S16RootAttachment (X := X) s)
    (ht : S16RootAttachment (X := X) t) : S16RootAttachment (X := X) (s.join t) := by
  intro v f g a hf hg hroot hmeet
  rcases a.property with ha | ha
  · let e := s16_swapAxes t.flowSpace s.flowSpace
    let f' := f.comp ⟨e, e.continuous⟩
    have hpoint : e (s16_leftAxis t.flowSpace s.flowSpace a.val.2) = a := by
      exact Subtype.ext (Prod.ext ha.symm rfl)
    have hroot' : f' (s16_leftAxis t.flowSpace s.flowSpace a.val.2) = g v.flowSpace.root :=
      (congrArg f hpoint).trans hroot
    have hmeet' : ∀ b c, f' b = g c →
        b = s16_leftAxis t.flowSpace s.flowSpace a.val.2 ∧ c = v.flowSpace.root := by
      intro b c hbc
      obtain ⟨hb, hc⟩ := hmeet (e b) c hbc
      exact ⟨e.injective (hb.trans hpoint.symm), hc⟩
    obtain ⟨u, F, hFi, hFrange, hFroot⟩ := s16_join_attachment_left t s ht
      v f' g a.val.2 (hf.comp e.injective) hg hroot' hmeet'
    have hfrange : range f' = range f := by
      ext z
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨e b, rfl⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨c, hc⟩ := e.surjective b
        exact ⟨c, congrArg f hc⟩
    refine ⟨u, F, hFi, ?_, hFroot⟩
    exact hFrange.trans (congrArg (fun A : Set X => A ∪ range g) hfrange)
  · have hpoint : s16_leftAxis s.flowSpace t.flowSpace a.val.1 = a := by
      exact Subtype.ext (Prod.ext rfl ha.symm)
    exact s16_join_attachment_left s t hs v f g a.val.1 hf hg
      ((congrArg f hpoint).trans hroot)
      (fun b c hbc => ⟨(hmeet b c hbc).1.trans hpoint.symm, (hmeet b c hbc).2⟩)

private theorem s16_edge_attachment_left {X : Type*} [TopologicalSpace X] [T2Space X]
    (s : FiniteTreeShape) (hs : S16RootAttachment (X := X) s)
    (v : FiniteTreeShape) (f : C(s.edge.Realization, X)) (g : C(v.Realization, X))
    (a : s.Realization) (hf : Function.Injective f) (hg : Function.Injective g)
    (hroot : f (s16_leftAxis s.flowSpace TreeFlowSpace.interval a) = g v.flowSpace.root)
    (hmeet : ∀ b c, f b = g c →
      b = s16_leftAxis s.flowSpace TreeFlowSpace.interval a ∧ c = v.flowSpace.root) :
    ∃ u : FiniteTreeShape, ∃ F : C(u.Realization, X), Function.Injective F ∧
      range F = range f ∪ range g ∧ F u.flowSpace.root = f s.edge.flowSpace.root := by
  let l := s16_leftAxis s.flowSpace TreeFlowSpace.interval
  let r := s16_rightAxis s.flowSpace TreeFlowSpace.interval
  let fL := f.comp l
  let γ := f.comp r
  have hl : Function.Injective l := fun a b h => congrArg (fun p => p.val.1) h
  have hr : Function.Injective r := fun a b h => congrArg (fun p => p.val.2) h
  have hmeetL : ∀ b c, fL b = g c → b = a ∧ c = v.flowSpace.root := by
    intro b c hbc
    obtain ⟨hb, hc⟩ := hmeet (l b) c hbc
    exact ⟨hl hb, hc⟩
  obtain ⟨u, H, hHi, hHrange, hHroot⟩ := hs v fL g a (hf.comp hl) hg hroot hmeetL
  have hroots : H u.flowSpace.root = γ 0 := hHroot
  have hcross : ∀ b c, H b = γ c → b = u.flowSpace.root ∧ c = 0 := by
    intro b c hbc
    have hHb : H b ∈ range fL ∪ range g := hHrange ▸ mem_range_self b
    have hc : c = 0 := by
      rcases hHb with ⟨z, hz⟩ | ⟨z, hz⟩
      · have heq : l z = r c := hf (hz.trans hbc)
        exact (congrArg (fun p => p.val.2) heq).symm
      · have heq : r c = l a := (hmeet (r c) z (hbc.symm.trans hz.symm)).1
        exact congrArg (fun p => p.val.2) heq
    exact ⟨hHi (hbc.trans ((congrArg γ hc).trans hroots.symm)), hc⟩
  obtain ⟨F, hFi, hFrange, hFroot⟩ := s16_edge_embedding u H γ hHi (hf.comp hr) hroots hcross
  refine ⟨u.edge, F, hFi, ?_, hFroot⟩
  rw [hFrange, hHrange]
  have haxis : range f = range fL ∪ range γ := s16_axis_range s.flowSpace TreeFlowSpace.interval f
  exact (union_right_comm _ _ _).trans
    (congrArg (fun A : Set X => A ∪ range g) haxis.symm)

private def s16_lowerEdge (s : FiniteTreeShape) (v : unitInterval) :
    C(s.edge.Realization, s.edge.Realization) :=
  ⟨fun p => ⟨(p.val.1, Set.Icc.convexComb 0 v p.val.2), by
    rcases p.property with hp | hp
    · exact Or.inl hp
    · right
      simp only [hp, Set.Icc.convexComb_zero]⟩, by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((Set.Icc.continuous_convexComb 0 v).comp
        (continuous_snd.comp continuous_subtype_val))⟩

private def s16_upperEdge (s : FiniteTreeShape) (v : unitInterval) :
    C(unitInterval, s.edge.Realization) :=
  (s16_rightAxis s.flowSpace TreeFlowSpace.interval).comp
    ⟨Set.Icc.convexComb v 1, Set.Icc.continuous_convexComb v 1⟩

private theorem s16_lowerEdge_injective (s : FiniteTreeShape) (v : unitInterval)
    (hv : 0 < (v : ℝ)) : Function.Injective (s16_lowerEdge s v) := by
  intro p q hpq
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun z => z.val.1) hpq
  apply Subtype.ext
  have h := congrArg (fun z => (z.val.2 : ℝ)) hpq
  change (1 - (p.val.2 : ℝ)) * 0 + (p.val.2 : ℝ) * v =
    (1 - (q.val.2 : ℝ)) * 0 + (q.val.2 : ℝ) * v at h
  nlinarith

private theorem s16_upperEdge_injective (s : FiniteTreeShape) (v : unitInterval)
    (hv : (v : ℝ) < 1) : Function.Injective (s16_upperEdge s v) := by
  intro p q hpq
  apply Subtype.ext
  have h := congrArg (fun z => (z.val.2 : ℝ)) hpq
  change (1 - (p : ℝ)) * v + (p : ℝ) * 1 =
    (1 - (q : ℝ)) * v + (q : ℝ) * 1 at h
  nlinarith

private theorem s16_split_edge_meet (s : FiniteTreeShape) (v : unitInterval)
    (hv : 0 < (v : ℝ)) (hv1 : (v : ℝ) < 1)
    (p : s.edge.Realization) (q : unitInterval)
    (heq : s16_lowerEdge s v p = s16_upperEdge s v q) :
    p = s.edge.flowSpace.root ∧ q = 0 := by
  have hfirst : p.val.1 = s.flowSpace.root := congrArg (fun z => z.val.1) heq
  have hcoord := congrArg (fun z => (z.val.2 : ℝ)) heq
  change (1 - (p.val.2 : ℝ)) * 0 + (p.val.2 : ℝ) * v =
    (1 - (q : ℝ)) * v + (q : ℝ) * 1 at hcoord
  have hqzero : (q : ℝ) = 0 := by
    have hbound := mul_le_mul_of_nonneg_right p.val.2.property.2 hv.le
    nlinarith [q.property.1]
  have hpone : (p.val.2 : ℝ) = 1 := by nlinarith
  refine ⟨Subtype.ext (Prod.ext hfirst (Subtype.ext hpone)), Subtype.ext hqzero⟩

private theorem s16_split_edge_range (s : FiniteTreeShape) (v : unitInterval)
    (hv : 0 < (v : ℝ)) (hv1 : (v : ℝ) < 1) :
    range (s16_lowerEdge s v) ∪ range (s16_upperEdge s v) = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases hp : (p.val.2 : ℝ) ≤ v
  · left
    let w : unitInterval := ⟨(p.val.2 : ℝ) / v,
      unitInterval.div_mem p.val.2.property.1 hv.le hp⟩
    let q : s.edge.Realization := ⟨(p.val.1, w), by
      rcases p.property with h | h
      · exact Or.inl h
      · right
        apply Subtype.ext
        change (p.val.2 : ℝ) / v = 0
        rw [h]
        change (0 : ℝ) / v = 0
        exact zero_div _⟩
    refine ⟨q, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change (1 - ((p.val.2 : ℝ) / v)) * 0 + ((p.val.2 : ℝ) / v) * v = (p.val.2 : ℝ)
    simpa only [mul_zero, zero_add] using div_mul_cancel₀ (p.val.2 : ℝ) hv.ne'
  · right
    have hpv : (v : ℝ) < p.val.2 := lt_of_not_ge hp
    have hfirst : p.val.1 = s.flowSpace.root := by
      rcases p.property with h | h
      · exact h
      · have hzero : (p.val.2 : ℝ) = 0 := congrArg Subtype.val h
        linarith
    let w : unitInterval := ⟨((p.val.2 : ℝ) - v) / (1 - v),
      unitInterval.div_mem (sub_nonneg.mpr hpv.le) (sub_nonneg.mpr hv1.le)
        (by linarith [p.val.2.property.2])⟩
    refine ⟨w, ?_⟩
    apply Subtype.ext
    apply Prod.ext hfirst.symm
    apply Subtype.ext
    change (1 - (((p.val.2 : ℝ) - v) / (1 - v))) * v +
      (((p.val.2 : ℝ) - v) / (1 - v)) * 1 = (p.val.2 : ℝ)
    field_simp [ne_of_gt (sub_pos.mpr hv1)]
    ring

private theorem s16_edge_attachment_interior {X : Type*} [TopologicalSpace X] [T2Space X]
    (s t : FiniteTreeShape) (f : C(s.edge.Realization, X)) (g : C(t.Realization, X))
    (v : unitInterval) (hv : 0 < (v : ℝ)) (hv1 : (v : ℝ) < 1)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hroot : f (s16_rightAxis s.flowSpace TreeFlowSpace.interval v) = g t.flowSpace.root)
    (hmeet : ∀ b c, f b = g c →
      b = s16_rightAxis s.flowSpace TreeFlowSpace.interval v ∧ c = t.flowSpace.root) :
    ∃ u : FiniteTreeShape, ∃ F : C(u.Realization, X), Function.Injective F ∧
      range F = range f ∪ range g ∧ F u.flowSpace.root = f s.edge.flowSpace.root := by
  let L := f.comp (s16_lowerEdge s v)
  let γ := f.comp (s16_upperEdge s v)
  have hLi : Function.Injective L := hf.comp (s16_lowerEdge_injective s v hv)
  have hγi : Function.Injective γ := hf.comp (s16_upperEdge_injective s v hv1)
  have htip : s16_lowerEdge s v s.edge.flowSpace.root =
      s16_rightAxis s.flowSpace TreeFlowSpace.interval v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact Set.Icc.convexComb_one 0 v
  have hstart : s16_upperEdge s v 0 = s16_rightAxis s.flowSpace TreeFlowSpace.interval v := by
    exact congrArg (s16_rightAxis s.flowSpace TreeFlowSpace.interval) (Set.Icc.convexComb_zero v 1)
  have hcrossL : ∀ b c, L b = g c → b = s.edge.flowSpace.root ∧ c = t.flowSpace.root := by
    intro b c hbc
    obtain ⟨hb, hc⟩ := hmeet (s16_lowerEdge s v b) c hbc
    exact ⟨s16_lowerEdge_injective s v hv (hb.trans htip.symm), hc⟩
  have hrootL : L s.edge.flowSpace.root = g t.flowSpace.root := (congrArg f htip).trans hroot
  obtain ⟨H, hHi, hHrange, hHroot⟩ := s16_rooted_tree_union_embedding
    s.edge t L g hLi hg hrootL hcrossL
  have hroots : H (s.edge.join t).flowSpace.root = γ 0 :=
    hHroot.trans (congrArg f (htip.trans hstart.symm))
  have hcross : ∀ b c, H b = γ c → b = (s.edge.join t).flowSpace.root ∧ c = 0 := by
    intro b c hbc
    have hHb : H b ∈ range L ∪ range g := hHrange ▸ mem_range_self b
    have hc : c = 0 := by
      rcases hHb with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact (s16_split_edge_meet s v hv hv1 z c (hf (hz.trans hbc))).2
      · have heq : s16_upperEdge s v c = s16_rightAxis s.flowSpace TreeFlowSpace.interval v :=
          (hmeet (s16_upperEdge s v c) z (hbc.symm.trans hz.symm)).1
        exact s16_upperEdge_injective s v hv1 (heq.trans hstart.symm)
    exact ⟨hHi (hbc.trans ((congrArg γ hc).trans hroots.symm)), hc⟩
  obtain ⟨F, hFi, hFrange, hFroot⟩ := s16_edge_embedding (s.edge.join t) H γ hHi hγi hroots hcross
  have hfinish : γ 1 = f s.edge.flowSpace.root := by
    change f (s16_rightAxis s.flowSpace TreeFlowSpace.interval (Set.Icc.convexComb v 1 1)) = _
    rw [Set.Icc.convexComb_one]
    rfl
  have hcover : range f = range L ∪ range γ := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      have hp : p ∈ range (s16_lowerEdge s v) ∪ range (s16_upperEdge s v) := by
        rw [s16_split_edge_range s v hv hv1]
        exact mem_univ p
      rcases hp with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact Or.inl ⟨z, congrArg f hz⟩
      · exact Or.inr ⟨z, congrArg f hz⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · exact ⟨s16_lowerEdge s v z, rfl⟩
      · exact ⟨s16_upperEdge s v z, rfl⟩
  refine ⟨(s.edge.join t).edge, F, hFi, ?_, hFroot.trans hfinish⟩
  rw [hFrange, hHrange]
  exact (union_right_comm _ _ _).trans
    (congrArg (fun A : Set X => A ∪ range g) hcover.symm)

private theorem s16_edge_attachment {X : Type*} [TopologicalSpace X] [T2Space X]
    (s : FiniteTreeShape) (hs : S16RootAttachment (X := X) s) :
    S16RootAttachment (X := X) s.edge := by
  intro t f g a hf hg hroot hmeet
  by_cases ha0 : a.val.2 = 0
  · have hpoint : s16_leftAxis s.flowSpace TreeFlowSpace.interval a.val.1 = a :=
      Subtype.ext (Prod.ext rfl ha0.symm)
    exact s16_edge_attachment_left s hs t f g a.val.1 hf hg
      ((congrArg f hpoint).trans hroot)
      (fun b c hbc => ⟨(hmeet b c hbc).1.trans hpoint.symm, (hmeet b c hbc).2⟩)
  have hfirst : a.val.1 = s.flowSpace.root := a.property.resolve_right ha0
  by_cases ha1 : a.val.2 = 1
  · have haroot : a = s.edge.flowSpace.root := Subtype.ext (Prod.ext hfirst ha1)
    obtain ⟨F, hFi, hFrange, hFroot⟩ := s16_rooted_tree_union_embedding s.edge t f g hf hg
      ((congrArg f haroot.symm).trans hroot)
      (fun b c hbc => ⟨(hmeet b c hbc).1.trans haroot, (hmeet b c hbc).2⟩)
    exact ⟨s.edge.join t, F, hFi, hFrange, hFroot⟩
  have hv : 0 < (a.val.2 : ℝ) := lt_of_le_of_ne a.val.2.property.1 (by
    intro h
    exact ha0 (Subtype.ext h.symm))
  have hv1 : (a.val.2 : ℝ) < 1 := lt_of_le_of_ne a.val.2.property.2 (by
    intro h
    exact ha1 (Subtype.ext h))
  have hpoint : s16_rightAxis s.flowSpace TreeFlowSpace.interval a.val.2 = a :=
    Subtype.ext (Prod.ext hfirst.symm rfl)
  exact s16_edge_attachment_interior s t f g a.val.2 hv hv1 hf hg
    ((congrArg f hpoint).trans hroot)
    (fun b c hbc => ⟨(hmeet b c hbc).1.trans hpoint.symm, (hmeet b c hbc).2⟩)

private theorem s16_root_attachment_all {X : Type*} [TopologicalSpace X] [T2Space X]
    (s : FiniteTreeShape) : S16RootAttachment (X := X) s := by
  induction s with
  | point =>
    intro t f g a hf hg hroot hmeet
    have hfa : ∀ b, f b = g t.flowSpace.root := by
      intro b
      exact (congrArg f (@Subsingleton.elim Unit inferInstance b a)).trans hroot
    have hsubset : range f ⊆ range g := by
      rintro z ⟨b, rfl⟩
      exact ⟨t.flowSpace.root, (hfa b).symm⟩
    exact ⟨t, g, hg, (union_eq_right.mpr hsubset).symm, (hfa _).symm⟩
  | edge s ih => exact s16_edge_attachment s ih
  | join s t ihs iht => exact s16_join_attachment s t ihs iht

/-- SV-16.6, arbitrary-point attachment and subdivision. Attach a rooted finite
tree at any point of a presented finite tree, with exactly one common point.
The resulting literal finite-tree realization retains the original receiving
root. Interior points of an edge are handled by explicit interval subdivision. -/
theorem s16_attach_tree_at_any_point {X : Type*} [TopologicalSpace X] [T2Space X]
    (s t : FiniteTreeShape) (f : C(s.Realization, X)) (g : C(t.Realization, X))
    (a : s.Realization) (hf : Function.Injective f) (hg : Function.Injective g)
    (hroot : f a = g t.flowSpace.root)
    (hmeet : ∀ b c, f b = g c → b = a ∧ c = t.flowSpace.root) :
    ∃ u : FiniteTreeShape, ∃ F : C(u.Realization, X), Function.Injective F ∧
      range F = range f ∪ range g ∧ F u.flowSpace.root = f s.flowSpace.root :=
  s16_root_attachment_all s t f g a hf hg hroot hmeet

/-- SV-16.6, adjoin a single leaf arc at an arbitrary point of a finite tree.
This consumes an actual presented tree and exact one-point incidence. -/
theorem s16_attach_arc_at_any_point {X : Type*} [TopologicalSpace X] [T2Space X]
    (s : FiniteTreeShape) (f : C(s.Realization, X)) (γ : C(unitInterval, X))
    (a : s.Realization) (hf : Function.Injective f) (hγ : Function.Injective γ)
    (hroot : f a = γ 0) (hmeet : ∀ v, γ v ∈ range f → v = 0) :
    IsFiniteTopologicalTree ↥(range f ∪ range γ) := by
  let t : FiniteTreeShape := .edge .point
  let u : C(t.Realization, unitInterval) :=
    ⟨fun p => unitInterval.symm p.val.2, by fun_prop⟩
  have hu : Function.Injective u := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · exact @Subsingleton.elim Unit inferInstance p.val.1 q.val.1
    · exact unitInterval.symmHomeomorph.injective hpq
  have hus : Function.Surjective u := by
    intro v
    exact ⟨⟨((), unitInterval.symm v), Or.inl rfl⟩, unitInterval.symm_symm v⟩
  have huroot : u t.flowSpace.root = 0 := by
    apply Subtype.ext
    change 1 - (1 : ℝ) = 0
    ring
  let g : C(t.Realization, X) := γ.comp u
  have hroots : f a = g t.flowSpace.root := by
    change f a = γ (u t.flowSpace.root)
    rw [huroot]
    exact hroot
  have hcross : ∀ b c, f b = g c → b = a ∧ c = t.flowSpace.root := by
    intro b c hbc
    have hzero : u c = 0 := hmeet (u c) ⟨b, hbc⟩
    have hc : c = t.flowSpace.root := hu (hzero.trans huroot.symm)
    exact ⟨hf (hbc.trans ((congrArg g hc).trans hroots.symm)), hc⟩
  obtain ⟨v, F, hFi, hFrange, _⟩ := s16_attach_tree_at_any_point s t f g a hf (hγ.comp hu) hroots hcross
  have hgrange : range g = range γ := by
    change range (γ ∘ u) = range γ
    rw [Set.range_comp, hus.range_eq, image_univ]
  have hset : range F = range f ∪ range γ :=
    hFrange.trans (congrArg (fun A : Set X => range f ∪ A) hgrange)
  have hEmb : IsClosedEmbedding F := F.continuous.isClosedEmbedding hFi
  exact ⟨v, ⟨(hEmb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hset)).symm⟩⟩

/-- SV-16.6 set-level attachment: a compact embedded finite tree together
with an injective arc meeting it exactly at the initial endpoint is again an
actual finite topological tree. Arbitrary attachment points are included. -/
theorem s16_finiteTree_attach_arc {X : Type*} [TopologicalSpace X] [T2Space X]
    (K : Set X) (hK : IsFiniteTopologicalTree K) (γ : C(unitInterval, X))
    (hγ : Function.Injective γ) (hstart : γ 0 ∈ K)
    (hmeet : ∀ v, γ v ∈ K → v = 0) :
    IsFiniteTopologicalTree ↥(K ∪ range γ) := by
  obtain ⟨s, ⟨e⟩⟩ := hK
  let f : C(s.Realization, X) := ⟨fun a => (e.symm a).val,
    continuous_subtype_val.comp e.symm.continuous⟩
  let a : s.Realization := e ⟨γ 0, hstart⟩
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hfa : f a = γ 0 := congrArg Subtype.val (e.symm_apply_apply ⟨γ 0, hstart⟩)
  have hfrange : range f = K := by
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      exact (e.symm b).property
    · intro hz
      refine ⟨e ⟨z, hz⟩, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
  have hcontact : ∀ v, γ v ∈ range f → v = 0 := by
    intro v hv
    exact hmeet v (hfrange ▸ hv)
  have htree := s16_attach_arc_at_any_point s f γ a hf hγ hfa hcontact
  exact (congrArg (fun A : Set X => IsFiniteTopologicalTree ↥(A ∪ range γ)) hfrange).mp htree

private theorem s16_interval_presentation :
    ∃ t : FiniteTreeShape, ∃ F : C(t.Realization, unitInterval),
      Function.Injective F ∧ Function.Surjective F ∧ F t.flowSpace.root = 0 := by
  let t : FiniteTreeShape := .edge .point
  let F : C(t.Realization, unitInterval) := ⟨fun p => unitInterval.symm p.val.2, by fun_prop⟩
  refine ⟨t, F, ?_, ?_, ?_⟩
  · intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · exact @Subsingleton.elim Unit inferInstance p.val.1 q.val.1
    · exact unitInterval.symmHomeomorph.injective hpq
  · intro v
    exact ⟨⟨((), unitInterval.symm v), Or.inl rfl⟩, unitInterval.symm_symm v⟩
  · apply Subtype.ext
    change 1 - (1 : ℝ) = 0
    ring

private theorem s16_present_axes_at_left (S T : TreeFlowSpace)
    [T2Space S.Carrier] [T2Space T.Carrier]
    (s t : FiniteTreeShape) (L : C(s.Realization, S.Carrier)) (R : C(t.Realization, T.Carrier))
    (hLi : Function.Injective L) (hLs : Function.Surjective L)
    (hRi : Function.Injective R) (hRs : Function.Surjective R)
    (hRroot : R t.flowSpace.root = T.root) :
    ∃ u : FiniteTreeShape, ∃ F : C(u.Realization, (S.join T).Carrier),
      Function.Injective F ∧ Function.Surjective F ∧
      F u.flowSpace.root = s16_leftAxis S T (L s.flowSpace.root) := by
  let : T2Space (S.join T).Carrier := by
    change T2Space {p : S.Carrier × T.Carrier // p.1 = S.root ∨ p.2 = T.root}
    infer_instance
  let l := s16_leftAxis S T
  let r := s16_rightAxis S T
  let f := l.comp L
  let g := r.comp R
  have hli : Function.Injective l := fun a b h => congrArg (fun p => p.val.1) h
  have hri : Function.Injective r := fun a b h => congrArg (fun p => p.val.2) h
  obtain ⟨a, ha⟩ := hLs S.root
  have hroot : f a = g t.flowSpace.root := by
    change l (L a) = r (R t.flowSpace.root)
    rw [ha, hRroot]
    rfl
  have hcross : ∀ b c, f b = g c → b = a ∧ c = t.flowSpace.root := by
    intro b c hbc
    have hleft : L b = S.root := congrArg (fun p => p.val.1) hbc
    have hright : T.root = R c := congrArg (fun p => p.val.2) hbc
    exact ⟨hLi (hleft.trans ha.symm), hRi (hright.symm.trans hRroot.symm)⟩
  obtain ⟨u, F, hFi, hFrange, hFroot⟩ := s16_attach_tree_at_any_point
    s t f g a (hli.comp hLi) (hri.comp hRi) hroot hcross
  refine ⟨u, F, hFi, ?_, hFroot⟩
  intro p
  have hp : p ∈ range f ∪ range g := by
    rcases p.property with hp | hp
    · obtain ⟨b, hb⟩ := hRs p.val.2
      right
      refine ⟨b, ?_⟩
      exact Subtype.ext (Prod.ext hp.symm hb)
    · obtain ⟨b, hb⟩ := hLs p.val.1
      left
      refine ⟨b, ?_⟩
      exact Subtype.ext (Prod.ext hb hp.symm)
  have hpF : p ∈ range F := hFrange.symm ▸ hp
  exact hpF

private def S16RootedPresentation (s : FiniteTreeShape) (a : s.Realization) : Prop :=
  ∃ t : FiniteTreeShape, ∃ F : C(t.Realization, s.Realization),
    Function.Injective F ∧ Function.Surjective F ∧ F t.flowSpace.root = a

private theorem s16_reroot_join {s t : FiniteTreeShape}
    (hs : ∀ a, S16RootedPresentation s a) (ht : ∀ a, S16RootedPresentation t a)
    (a : (s.join t).Realization) : S16RootedPresentation (s.join t) a := by
  rcases a.property with ha | ha
  · obtain ⟨u, L, hLi, hLs, hLroot⟩ := ht a.val.2
    obtain ⟨v, F, hFi, hFs, hFroot⟩ := s16_present_axes_at_left
      t.flowSpace s.flowSpace u s L (ContinuousMap.id _)
      hLi hLs Function.injective_id Function.surjective_id rfl
    let e := s16_swapAxes t.flowSpace s.flowSpace
    refine ⟨v, (⟨e, e.continuous⟩ : C(_, _)).comp F, e.injective.comp hFi,
      e.surjective.comp hFs, ?_⟩
    change e (F v.flowSpace.root) = a
    rw [hFroot, hLroot]
    exact Subtype.ext (Prod.ext ha.symm rfl)
  · obtain ⟨u, L, hLi, hLs, hLroot⟩ := hs a.val.1
    obtain ⟨v, F, hFi, hFs, hFroot⟩ := s16_present_axes_at_left
      s.flowSpace t.flowSpace u t L (ContinuousMap.id _)
      hLi hLs Function.injective_id Function.surjective_id rfl
    refine ⟨v, F, hFi, hFs, ?_⟩
    exact hFroot.trans ((congrArg (s16_leftAxis s.flowSpace t.flowSpace) hLroot).trans
      (Subtype.ext (Prod.ext rfl ha.symm)))

private theorem s16_reroot_edge {s : FiniteTreeShape}
    (hs : ∀ a, S16RootedPresentation s a) (a : s.edge.Realization) :
    S16RootedPresentation s.edge a := by
  obtain ⟨t, R, hRi, hRs, hRroot⟩ := s16_interval_presentation
  by_cases ha0 : a.val.2 = 0
  · obtain ⟨u, L, hLi, hLs, hLroot⟩ := hs a.val.1
    obtain ⟨v, F, hFi, hFs, hFroot⟩ := s16_present_axes_at_left
      s.flowSpace TreeFlowSpace.interval u t L R hLi hLs hRi hRs hRroot
    refine ⟨v, F, hFi, hFs, ?_⟩
    exact hFroot.trans ((congrArg (s16_leftAxis s.flowSpace TreeFlowSpace.interval) hLroot).trans
      (Subtype.ext (Prod.ext rfl ha0.symm)))
  have hfirst : a.val.1 = s.flowSpace.root := a.property.resolve_right ha0
  by_cases ha1 : a.val.2 = 1
  · refine ⟨s.edge, ContinuousMap.id _, Function.injective_id, Function.surjective_id, ?_⟩
    exact Subtype.ext (Prod.ext hfirst.symm ha1.symm)
  have hv : 0 < (a.val.2 : ℝ) := lt_of_le_of_ne a.val.2.property.1 (by
    intro h
    exact ha0 (Subtype.ext h.symm))
  have hv1 : (a.val.2 : ℝ) < 1 := lt_of_le_of_ne a.val.2.property.2 (by
    intro h
    exact ha1 (Subtype.ext h))
  let L := s16_lowerEdge s a.val.2
  let U := s16_upperEdge s a.val.2
  let g := U.comp R
  have hLi : Function.Injective L := s16_lowerEdge_injective s a.val.2 hv
  have hUi : Function.Injective U := s16_upperEdge_injective s a.val.2 hv1
  have htip : L s.edge.flowSpace.root = s16_rightAxis s.flowSpace TreeFlowSpace.interval a.val.2 := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact Set.Icc.convexComb_one 0 a.val.2
  have hstart : U 0 = s16_rightAxis s.flowSpace TreeFlowSpace.interval a.val.2 :=
    congrArg (s16_rightAxis s.flowSpace TreeFlowSpace.interval) (Set.Icc.convexComb_zero a.val.2 1)
  have hroots : L s.edge.flowSpace.root = g t.flowSpace.root := by
    change L s.edge.flowSpace.root = U (R t.flowSpace.root)
    rw [hRroot]
    exact htip.trans hstart.symm
  have hcross : ∀ b c, L b = g c → b = s.edge.flowSpace.root ∧ c = t.flowSpace.root := by
    intro b c hbc
    obtain ⟨hb, hc⟩ := s16_split_edge_meet s a.val.2 hv hv1 b (R c) hbc
    exact ⟨hb, hRi (hc.trans hRroot.symm)⟩
  obtain ⟨F, hFi, hFrange, hFroot⟩ := s16_rooted_tree_union_embedding
    s.edge t L g hLi (hUi.comp hRi) hroots hcross
  refine ⟨s.edge.join t, F, hFi, ?_, ?_⟩
  · intro p
    have hp : p ∈ range L ∪ range U := by
      exact s16_split_edge_range s a.val.2 hv hv1 ▸ mem_univ p
    have hp' : p ∈ range L ∪ range g := by
      rcases hp with h | ⟨u, hu⟩
      · exact Or.inl h
      · obtain ⟨v, hv⟩ := hRs u
        exact Or.inr ⟨v, (congrArg U hv).trans hu⟩
    have hpF : p ∈ range F := hFrange.symm ▸ hp'
    exact hpF
  · exact hFroot.trans (htip.trans (Subtype.ext (Prod.ext hfirst.symm rfl)))

private theorem s16_rooted_presentation_all (s : FiniteTreeShape) :
    ∀ a, S16RootedPresentation s a := by
  induction s with
  | point =>
    intro a
    exact ⟨.point, ContinuousMap.id _, Function.injective_id, Function.surjective_id,
      @Subsingleton.elim Unit inferInstance _ a⟩
  | edge s ih => exact s16_reroot_edge ih
  | join s t ihs iht => exact s16_reroot_join ihs iht

/-- SV-16.6 subdivision/rerooting theorem. Every point of a literal finite-tree
realization may be made the root of another literal finite-tree presentation.
The proof subdivides an edge when the new root is in its interior. -/
theorem s16_finiteTree_reroot (s : FiniteTreeShape) (a : s.Realization) :
    ∃ t : FiniteTreeShape, ∃ e : s.Realization ≃ₜ t.Realization,
      e a = t.flowSpace.root := by
  obtain ⟨t, F, hFi, hFs, hFroot⟩ := s16_rooted_presentation_all s a
  let e : t.Realization ≃ₜ s.Realization :=
    (F.continuous.isClosedEmbedding hFi).isEmbedding.toHomeomorphOfSurjective hFs
  refine ⟨t, e.symm, ?_⟩
  calc
    e.symm a = e.symm (F t.flowSpace.root) := congrArg e.symm hFroot.symm
    _ = t.flowSpace.root := e.symm_apply_apply _

private theorem s16_set_rooted_presentation {X : Type*} [TopologicalSpace X] [T2Space X]
    (K : Set X) (hK : IsFiniteTopologicalTree K) (a : K) :
    ∃ s : FiniteTreeShape, ∃ f : C(s.Realization, X), Function.Injective f ∧
      range f = K ∧ f s.flowSpace.root = a.val := by
  obtain ⟨s, ⟨e⟩⟩ := hK
  obtain ⟨t, r, hr⟩ := s16_finiteTree_reroot s (e a)
  let e' : K ≃ₜ t.Realization := e.trans r
  let f : C(t.Realization, X) := ⟨fun b => (e'.symm b).val,
    continuous_subtype_val.comp e'.symm.continuous⟩
  have hroot : e'.symm t.flowSpace.root = a :=
    (congrArg e'.symm hr).symm.trans (e'.symm_apply_apply a)
  refine ⟨t, f, Subtype.val_injective.comp e'.symm.injective, ?_, congrArg Subtype.val hroot⟩
  ext z
  constructor
  · rintro ⟨b, rfl⟩
    exact (e'.symm b).property
  · intro hz
    exact ⟨e' ⟨z, hz⟩, congrArg Subtype.val (e'.symm_apply_apply ⟨z, hz⟩)⟩

/-- SV-16.6, glue two finite embedded trees at an arbitrary common point.
The literal one-point intersection prevents cycles; both trees are rerooted
using the proved subdivision theorem before their rooted join is taken. -/
theorem s16_finiteTree_union_at_point {X : Type*} [TopologicalSpace X] [T2Space X]
    (K L : Set X) (hK : IsFiniteTopologicalTree K) (hL : IsFiniteTopologicalTree L)
    (p : X) (hpK : p ∈ K) (hpL : p ∈ L)
    (hmeet : ∀ x, x ∈ K → x ∈ L → x = p) :
    IsFiniteTopologicalTree ↥(K ∪ L) := by
  obtain ⟨s, f, hfi, hfrange, hfroot⟩ := s16_set_rooted_presentation K hK ⟨p, hpK⟩
  obtain ⟨t, g, hgi, hgrange, hgroot⟩ := s16_set_rooted_presentation L hL ⟨p, hpL⟩
  have hcross : ∀ a b, f a = g b → a = s.flowSpace.root ∧ b = t.flowSpace.root := by
    intro a b hab
    have hfaK : f a ∈ K := hfrange ▸ mem_range_self a
    have hfaL : f a ∈ L := hab.symm ▸ (show g b ∈ L from hgrange ▸ mem_range_self b)
    have hfa : f a = p := hmeet (f a) hfaK hfaL
    exact ⟨hfi (hfa.trans hfroot.symm), hgi (hab.symm.trans (hfa.trans hgroot.symm))⟩
  have htree := s16_rooted_tree_union s t f g hfi hgi (hfroot.trans hgroot.symm) hcross
  have hset : range f ∪ range g = K ∪ L := congrArg₂ (fun A B : Set X => A ∪ B) hfrange hgrange
  exact (congrArg (fun A : Set X => IsFiniteTopologicalTree A) hset).mp htree

/-- SV-16.6, one forest-joining edge. Joining two disjoint finite embedded
trees by an injective arc whose only contacts are its two endpoints produces
an actual finite tree. In particular this step adds no cycle even for wild arcs. -/
theorem s16_finiteTree_join_by_arc {X : Type*} [TopologicalSpace X] [T2Space X]
    (K L : Set X) (hK : IsFiniteTopologicalTree K) (hL : IsFiniteTopologicalTree L)
    (hdisjoint : Disjoint K L) (γ : C(unitInterval, X)) (hγ : Function.Injective γ)
    (hstart : γ 0 ∈ K) (hfinish : γ 1 ∈ L)
    (hleft : ∀ v, γ v ∈ K → v = 0) (hright : ∀ v, γ v ∈ L → v = 1) :
    IsFiniteTopologicalTree ↥((K ∪ range γ) ∪ L) := by
  have hKγ := s16_finiteTree_attach_arc K hK γ hγ hstart hleft
  apply s16_finiteTree_union_at_point (K ∪ range γ) L hKγ hL (γ 1)
    (Or.inr (mem_range_self 1)) hfinish
  intro x hx hxL
  rcases hx with hxK | ⟨v, hv⟩
  · exact False.elim (Set.disjoint_left.mp hdisjoint hxK hxL)
  · have hv1 : v = 1 := hright v (hv.symm ▸ hxL)
    exact hv.symm.trans (congrArg γ hv1)

#print axioms s16_rooted_tree_union_embedding
#print axioms s16_rooted_tree_union
#print axioms s16_attach_arc_at_root
#print axioms s16_attach_tree_at_any_point
#print axioms s16_attach_arc_at_any_point
#print axioms s16_finiteTree_attach_arc
#print axioms s16_finiteTree_reroot
#print axioms s16_finiteTree_union_at_point
#print axioms s16_finiteTree_join_by_arc

end PositiveQMetric
