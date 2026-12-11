import Mathlib.Analysis.Complex.Tietze

/-!
# Scalar extension and finite trees

Lemmas B.2 and B.3 of *Existence and uniqueness of positive-Q log-correlated
metrics in dimension d ≥ 3*, 16 November 2026, pp. 105–106.
-/

namespace PositiveQMetric.Appendix

open scoped NNReal

/-- Lemma B.2 (paper, p. 105): a continuous map from a closed subset into
`[0,1]` extends to the ambient space. The normal-space version includes every
metric space and allows the closed subset to be empty. -/
theorem scalar_extension {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {A : Set X} (hA : IsClosed A) (f : C(A, unitInterval)) :
    ∃ F : C(X, unitInterval), F.restrict A = f :=
  f.exists_restrict_eq hA

/-! The following constructions give literal finite graph-tree realizations. -/

/-- A rooted space with a continuous motion towards its root, stopped after a
continuous nonnegative time. This auxiliary data will be constructed explicitly
for finite trees; it is not a hypothesis of either extension theorem. -/
structure TreeFlowSpace where
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  root : Carrier
  height : C(Carrier, ℝ)
  height_nonneg : ∀ x, 0 ≤ height x
  height_root : height root = 0
  flow : C(Carrier × ℝ≥0, Carrier)
  flow_zero : ∀ x, flow (x, 0) = x
  flow_stop : ∀ x (t : ℝ≥0), height x ≤ t → flow (x, t) = root

attribute [instance] TreeFlowSpace.topology

namespace TreeFlowSpace

/-- The rooted one-point tree. -/
def point : TreeFlowSpace where
  Carrier := Unit
  root := ()
  height := .const _ 0
  height_nonneg _ := le_rfl
  height_root := rfl
  flow := .const _ ()
  flow_zero _ := Subsingleton.elim _ _
  flow_stop _ _ _ := rfl

/-- The unit edge, rooted at zero. -/
abbrev interval : TreeFlowSpace where
  Carrier := unitInterval
  root := 0
  height := ⟨fun x => x, continuous_subtype_val⟩
  height_nonneg x := x.property.1
  height_root := rfl
  flow := ⟨fun p => ⟨max 0 ((p.1 : ℝ) - p.2),
    le_max_left _ _, (max_le_iff.mpr ⟨zero_le_one,
      (sub_le_self _ p.2.property).trans p.1.property.2⟩)⟩,
    by fun_prop⟩
  flow_zero x := by ext; simp [max_eq_right x.property.1]
  flow_stop x t h := by ext; exact max_eq_left (sub_nonpos.mpr h)

/-- Nonnegative height, as a continuous map. -/
def nnHeight (S : TreeFlowSpace) : C(S.Carrier, ℝ≥0) :=
  ⟨fun x => ⟨S.height x, S.height_nonneg x⟩, by fun_prop⟩

theorem flow_root (S : TreeFlowSpace) (t : ℝ≥0) :
    S.flow (S.root, t) = S.root := by
  apply S.flow_stop
  rw [S.height_root]
  exact t.property

/-- Identify the roots of two rooted spaces. For the Hausdorff spaces used
below, this closed union of axes has the usual topology of gluing at the roots. -/
def join (S T : TreeFlowSpace) : TreeFlowSpace where
  Carrier := {p : S.Carrier × T.Carrier // p.1 = S.root ∨ p.2 = T.root}
  root := ⟨(S.root, T.root), Or.inl rfl⟩
  height := ⟨fun p => S.height p.val.1 + T.height p.val.2, by fun_prop⟩
  height_nonneg p := add_nonneg (S.height_nonneg _) (T.height_nonneg _)
  height_root := by
    change S.height S.root + T.height T.root = 0
    rw [S.height_root, T.height_root, add_zero]
  flow := ⟨fun p => ⟨(S.flow (p.1.val.1, p.2), T.flow (p.1.val.2, p.2)), by
    rcases p.1.property with h | h
    · left; rw [h]; exact S.flow_root _
    · right; rw [h]; exact T.flow_root _⟩, by fun_prop⟩
  flow_zero p := by
    apply Subtype.ext
    exact Prod.ext (S.flow_zero _) (T.flow_zero _)
  flow_stop p t h := by
    apply Subtype.ext
    exact Prod.ext
      (S.flow_stop _ _ ((le_add_of_nonneg_right (T.height_nonneg _)).trans h))
      (T.flow_stop _ _ ((le_add_of_nonneg_left (S.height_nonneg _)).trans h))

/-- A retraction of the product onto its two rooted axes. -/
def joinRetract (S T : TreeFlowSpace) :
    C(S.Carrier × T.Carrier, (S.join T).Carrier) :=
  ⟨fun p => ⟨(S.flow (p.1, T.nnHeight p.2), T.flow (p.2, S.nnHeight p.1)), by
    rcases le_total (S.height p.1) (T.height p.2) with h | h
    · exact Or.inl (S.flow_stop _ _ h)
    · exact Or.inr (T.flow_stop _ _ h)⟩, by fun_prop⟩

theorem joinRetract_eq (S T : TreeFlowSpace) (p : (S.join T).Carrier) :
    S.joinRetract T p.val = p := by
  apply Subtype.ext
  rcases p.property with h | h
  · apply Prod.ext
    · change S.flow (p.val.1, T.nnHeight p.val.2) = p.val.1
      rw [h, S.flow_root]
    · change T.flow (p.val.2, S.nnHeight p.val.1) = p.val.2
      have hz : S.nnHeight p.val.1 = 0 := by
        apply Subtype.ext
        change S.height p.val.1 = 0
        rw [h, S.height_root]
      rw [hz, T.flow_zero]
  · apply Prod.ext
    · change S.flow (p.val.1, T.nnHeight p.val.2) = p.val.1
      have hz : T.nnHeight p.val.2 = 0 := by
        apply Subtype.ext
        change T.height p.val.2 = 0
        rw [h, T.height_root]
      rw [hz, S.flow_zero]
    · change T.flow (p.val.2, S.nnHeight p.val.1) = p.val.2
      rw [h, T.flow_root]

/-- Root identification preserves the extension property. -/
theorem join_tietze (S T : TreeFlowSpace)
    [TietzeExtension.{u} S.Carrier] [TietzeExtension.{u} T.Carrier] :
    TietzeExtension.{u} (S.join T).Carrier := by
  apply TietzeExtension.of_retract (ContinuousMap.subtypeVal _) (S.joinRetract T)
  apply ContinuousMap.ext
  intro p
  exact S.joinRetract_eq T p

/-- Coordinate on a newly adjoined edge during motion towards its new tip. -/
def edgeCoordinate (S : TreeFlowSpace) :
    C((S.join interval).Carrier × ℝ≥0, unitInterval) :=
  ⟨fun p => ⟨min 1 ((p.1.val.2 : ℝ) + max 0 ((p.2 : ℝ) - S.height p.1.val.1)),
    le_min zero_le_one (add_nonneg p.1.val.2.property.1 (le_max_left _ _)),
    min_le_left _ _⟩, by fun_prop⟩

theorem edgeCoordinate_zero (S : TreeFlowSpace) (p : (S.join interval).Carrier) :
    S.edgeCoordinate (p, 0) = p.val.2 := by
  apply Subtype.ext
  change min 1 ((p.val.2 : ℝ) + max 0 (0 - S.height p.val.1)) = p.val.2
  rw [max_eq_left (by linarith [S.height_nonneg p.val.1]), add_zero,
    min_eq_right p.val.2.property.2]

/-- Adjoin a unit edge at the old root, rooted at the new leaf. -/
def edge (S : TreeFlowSpace) : TreeFlowSpace where
  Carrier := (S.join interval).Carrier
  root := ⟨(S.root, 1), Or.inl rfl⟩
  height := ⟨fun p => S.height p.val.1 + 1 - (p.val.2 : ℝ), by fun_prop⟩
  height_nonneg p := by
    change 0 ≤ S.height p.val.1 + 1 - (p.val.2 : ℝ)
    linarith [S.height_nonneg p.val.1, p.val.2.property.2]
  height_root := by
    change S.height S.root + 1 - (1 : unitInterval).val = 0
    rw [S.height_root]
    norm_num
  flow := ⟨fun p => ⟨(S.flow (p.1.val.1, p.2), S.edgeCoordinate p), by
    rcases p.1.property with h | h
    · left; rw [h]; exact S.flow_root _
    · rcases le_total (S.height p.1.val.1) (p.2 : ℝ) with ht | ht
      · exact Or.inl (S.flow_stop _ _ ht)
      · right
        apply Subtype.ext
        change min 1 ((p.1.val.2 : ℝ) + max 0 ((p.2 : ℝ) - S.height p.1.val.1)) = 0
        have hu : (p.1.val.2 : ℝ) = 0 := congrArg Subtype.val h
        rw [hu, max_eq_left (sub_nonpos.mpr ht), add_zero, min_eq_right zero_le_one]⟩,
    by fun_prop⟩
  flow_zero p := by
    apply Subtype.ext
    exact Prod.ext (S.flow_zero _) (S.edgeCoordinate_zero p)
  flow_stop p t h := by
    apply Subtype.ext
    have ht : S.height p.val.1 ≤ (t : ℝ) := by
      change S.height p.val.1 + 1 - (p.val.2 : ℝ) ≤ (t : ℝ) at h
      linarith [p.val.2.property.2]
    apply Prod.ext (S.flow_stop _ _ ht)
    apply Subtype.ext
    change min 1 ((p.val.2 : ℝ) + max 0 ((t : ℝ) - S.height p.val.1)) = 1
    rw [max_eq_right (sub_nonneg.mpr ht), min_eq_left]
    change S.height p.val.1 + 1 - (p.val.2 : ℝ) ≤ (t : ℝ) at h
    linarith

theorem join_compact (S T : TreeFlowSpace)
    [T2Space S.Carrier] [T2Space T.Carrier]
    [CompactSpace S.Carrier] [CompactSpace T.Carrier] :
    CompactSpace (S.join T).Carrier := by
  apply isCompact_iff_compactSpace.mp
  exact ((isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)).isCompact

end TreeFlowSpace

/-- Finite rooted graph trees: a vertex, adjoining an edge with a new root at
its free endpoint, and joining two trees at their roots. Every finite rooted
tree has this presentation by splitting into the branches at its root. -/
inductive FiniteTreeShape
  | point
  | edge (tree : FiniteTreeShape)
  | join (left right : FiniteTreeShape)

namespace FiniteTreeShape

/-- Realize the vertices and closed unit edges with their usual gluing topology,
together with the explicit rooted flow used in the proof of Lemma B.3. -/
def flowSpace : FiniteTreeShape → TreeFlowSpace
  | .point => .point
  | .edge t => t.flowSpace.edge
  | .join s t => s.flowSpace.join t.flowSpace

/-- The underlying topological realization of a finite rooted tree. -/
abbrev Realization (t : FiniteTreeShape) : Type := t.flowSpace.Carrier

instance realization_t2 (t : FiniteTreeShape) : T2Space t.Realization := by
  induction t with
  | point => change T2Space Unit; infer_instance
  | edge t ih =>
    change T2Space {p : t.Realization × unitInterval // p.1 = t.flowSpace.root ∨ p.2 = 0}
    infer_instance
  | join s t ihs iht =>
    change T2Space {p : s.Realization × t.Realization //
      p.1 = s.flowSpace.root ∨ p.2 = t.flowSpace.root}
    infer_instance

instance realization_compact (t : FiniteTreeShape) : CompactSpace t.Realization := by
  induction t with
  | point => change CompactSpace Unit; infer_instance
  | edge t ih => exact t.flowSpace.join_compact TreeFlowSpace.interval
  | join s t ihs iht => exact s.flowSpace.join_compact t.flowSpace

/-- The extension property of finite tree realizations, proved by geometric
induction using retractions of products onto their rooted axes. -/
theorem realization_tietze (t : FiniteTreeShape) : TietzeExtension.{u} t.Realization := by
  induction t with
  | point => change TietzeExtension Unit; infer_instance
  | edge t ih => exact t.flowSpace.join_tietze TreeFlowSpace.interval
  | join s t ihs iht => exact s.flowSpace.join_tietze t.flowSpace

end FiniteTreeShape

/-- A finite tree with its graph topology, independently of any embedding or
choice of root: it is homeomorphic to the realization of finitely many closed
edges joined without cycles. This definition imposes no extension property. -/
def IsFiniteTopologicalTree (T : Type*) [TopologicalSpace T] : Prop :=
  ∃ t : FiniteTreeShape, Nonempty (T ≃ₜ t.Realization)

/-- Finite graph trees are compact, including a tree with just one vertex. -/
theorem IsFiniteTopologicalTree.compactSpace {T : Type*} [TopologicalSpace T]
    (hT : IsFiniteTopologicalTree T) : CompactSpace T := by
  obtain ⟨t, ⟨e⟩⟩ := hT
  exact e.symm.compactSpace

/-- Lemma B.3 (paper, p. 106): continuous maps from closed subsets into finite
trees extend continuously. The statement for normal spaces includes the
metric-space statement of the paper. -/
theorem finiteTree_extension {X T : Type*} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace T] (hT : IsFiniteTopologicalTree T)
    {A : Set X} (hA : IsClosed A) (f : C(A, T)) :
    ∃ F : C(X, T), F.restrict A = f := by
  obtain ⟨t, ⟨e⟩⟩ := hT
  have := t.realization_tietze
  have := TietzeExtension.of_homeo e
  exact f.exists_restrict_eq hA

/-- The retraction clause of Lemma B.3 (paper, p. 106), used as Lemma 13.18
(p. 67): an embedded finite tree has a continuous ambient retraction. Normal
Hausdorff ambient spaces include Euclidean spaces in every dimension. -/
theorem finiteTree_retraction {X : Type*} [TopologicalSpace X] [NormalSpace X] [T2Space X]
    (T : Set X) (hT : IsFiniteTopologicalTree T) :
    ∃ r : C(X, T), ∀ t : T, r t = t := by
  have := hT.compactSpace
  have hTc : IsClosed T := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  obtain ⟨r, hr⟩ := finiteTree_extension hT hTc (ContinuousMap.id T)
  exact ⟨r, fun t => DFunLike.congr_fun hr t⟩

#print axioms scalar_extension
#print axioms finiteTree_extension
#print axioms finiteTree_retraction

end PositiveQMetric.Appendix
