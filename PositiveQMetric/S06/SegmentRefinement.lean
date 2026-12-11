import PositiveQMetric.S06.NetworkMass
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Fintype.EquivFin

/-!
# Exact common refinement of finite straight-edge presentations

We split at the endpoint levels of a linear functional which is nonconstant on
every input edge. Identical elementary segments are retained only once.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric
namespace SegmentRefinement

/-- Two consecutive levels in a finite set of cutting levels. -/
def Adjacent (S : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ c ∈ S, ¬ (a < c ∧ c < b)

theorem exists_adjacent_bracket (S : Finset ℝ) {a b x : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hx : x ∈ Icc a b) :
    ∃ s t, Adjacent S s t ∧ a ≤ s ∧ t ≤ b ∧ x ∈ Icc s t := by
  classical
  by_cases hxb : x < b
  · let L := S.filter (· ≤ x)
    let R := S.filter (x < ·)
    have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hx.1⟩⟩
    have hR : R.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hxb⟩⟩
    let s := L.max' hL
    let t := R.min' hR
    have hs := Finset.mem_filter.mp (L.max'_mem hL)
    have ht := Finset.mem_filter.mp (R.min'_mem hR)
    refine ⟨s, t, ⟨hs.1, ht.1, hs.2.trans_lt ht.2, ?_⟩,
      L.le_max' a (Finset.mem_filter.mpr ⟨ha, hx.1⟩),
      R.min'_le b (Finset.mem_filter.mpr ⟨hb, hxb⟩), hs.2, ht.2.le⟩
    intro c hc hsc
    by_cases hcx : c ≤ x
    · exact (not_lt_of_ge (L.le_max' c (Finset.mem_filter.mpr ⟨hc, hcx⟩))) hsc.1
    · exact (not_lt_of_ge (R.min'_le c
        (Finset.mem_filter.mpr ⟨hc, lt_of_not_ge hcx⟩))) hsc.2
  · have hxe : x = b := le_antisymm hx.2 (le_of_not_gt hxb)
    subst x
    let L := S.filter (· < b)
    have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
    let s := L.max' hL
    have hs := Finset.mem_filter.mp (L.max'_mem hL)
    refine ⟨s, b, ⟨hs.1, hb, hs.2, ?_⟩,
      L.le_max' a (Finset.mem_filter.mpr ⟨ha, hab⟩), le_rfl, hs.2.le, le_rfl⟩
    intro c hc hsc
    exact (not_lt_of_ge (L.le_max' c (Finset.mem_filter.mpr ⟨hc, hsc.2⟩))) hsc.1

/-- Two adjacent intervals containing two distinct common levels have equal endpoints. -/
theorem adjacent_eq_of_two_common {S : Finset ℝ} {a b c d x y : ℝ}
    (hab : Adjacent S a b) (hcd : Adjacent S c d)
    (hx : x ∈ Icc a b ∩ Icc c d) (hy : y ∈ Icc a b ∩ Icc c d)
    (hxy : x ≠ y) : a = c ∧ b = d := by
  have hac : a = c := by
    rcases lt_trichotomy a c with hac | hac | hac
    · have hbc : b ≤ c := by
        by_contra h
        exact hab.2.2.2 c hcd.1 ⟨hac, lt_of_not_ge h⟩
      have hx' : x = c := le_antisymm (hx.1.2.trans hbc) hx.2.1
      have hy' : y = c := le_antisymm (hy.1.2.trans hbc) hy.2.1
      exact False.elim (hxy (hx'.trans hy'.symm))
    · exact hac
    · have hda : d ≤ a := by
        by_contra h
        exact hcd.2.2.2 a hab.1 ⟨hac, lt_of_not_ge h⟩
      have hx' : x = a := le_antisymm (hx.2.2.trans hda) hx.1.1
      have hy' : y = a := le_antisymm (hy.2.2.trans hda) hy.1.1
      exact False.elim (hxy (hx'.trans hy'.symm))
  refine ⟨hac, ?_⟩
  subst c
  rcases lt_trichotomy b d with hbd | hbd | hbd
  · exact False.elim (hcd.2.2.2 b hab.2.1 ⟨hab.2.2.1, hbd⟩)
  · exact hbd
  · exact False.elim (hab.2.2.2 d hcd.2.1 ⟨hcd.2.2.1, hbd⟩)

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An affine map on the real line is determined by two distinct values. -/
theorem affine_eq_of_two_values (f g : ℝ →ᵃ[ℝ] E) {x y : ℝ}
    (hxy : x ≠ y) (hx : f x = g x) (hy : f y = g y) : f = g := by
  ext z
  have hz : AffineMap.lineMap x y ((z - x) / (y - x)) = z := by
    rw [AffineMap.lineMap_apply_ring']
    field_simp
    ring
  rw [← hz, AffineMap.apply_lineMap, AffineMap.apply_lineMap, hx, hy]

private def reparam (a b : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.lineMap (-a / (b - a)) ((1 - a) / (b - a))

private theorem reparam_apply (a b t : ℝ) : reparam a b t = (t - a) / (b - a) := by
  simp only [reparam, AffineMap.lineMap_apply_ring, div_eq_mul_inv]
  ring

/-- The supporting line parametrized by the value of `ℓ`. -/
def normalizedLine (ℓ : E →ₗ[ℝ] ℝ) (a b : E) : ℝ →ᵃ[ℝ] E :=
  (AffineMap.lineMap a b).comp (reparam (ℓ a) (ℓ b))

theorem normalizedLine_apply (ℓ : E →ₗ[ℝ] ℝ) (a b : E) (t : ℝ) :
    normalizedLine ℓ a b t = AffineMap.lineMap a b ((t - ℓ a) / (ℓ b - ℓ a)) := by
  simp only [normalizedLine, AffineMap.comp_apply, reparam_apply]

@[simp] theorem normalizedLine_left (ℓ : E →ₗ[ℝ] ℝ) (a b : E) :
    normalizedLine ℓ a b (ℓ a) = a := by
  simp [normalizedLine_apply]

@[simp] theorem normalizedLine_right (ℓ : E →ₗ[ℝ] ℝ) (a b : E)
    (hab : ℓ a ≠ ℓ b) : normalizedLine ℓ a b (ℓ b) = b := by
  simp [normalizedLine_apply, sub_ne_zero.mpr hab.symm]

@[simp] theorem projection_normalizedLine (ℓ : E →ₗ[ℝ] ℝ) (a b : E)
    (hab : ℓ a ≠ ℓ b) (t : ℝ) : ℓ (normalizedLine ℓ a b t) = t := by
  rw [normalizedLine_apply]
  change ℓ.toAffineMap (AffineMap.lineMap a b _) = t
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
  change (t - ℓ a) / (ℓ b - ℓ a) * (ℓ b - ℓ a) + ℓ a = t
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)]
  ring

theorem segment_eq_image_normalizedLine (ℓ : E →ₗ[ℝ] ℝ) (a b : E)
    (hab : ℓ a ≠ ℓ b) :
    segment ℝ a b = normalizedLine ℓ a b '' uIcc (ℓ a) (ℓ b) := by
  rw [← segment_eq_uIcc, image_segment, normalizedLine_left,
    normalizedLine_right ℓ a b hab]

/-- Splitting a line at adjacent levels gives an elementary geometric edge. -/
def Piece (ℓ : E →ₗ[ℝ] ℝ) (S : Finset ℝ) (e : E × E) : Prop :=
  ∃ (f : ℝ →ᵃ[ℝ] E) (a b : ℝ),
    (∀ t, ℓ (f t) = t) ∧ Adjacent S a b ∧ e = (f a, f b)

theorem piece_nondegenerate {ℓ : E →ₗ[ℝ] ℝ} {S : Finset ℝ} {e : E × E}
    (he : Piece ℓ S e) : e.1 ≠ e.2 := by
  obtain ⟨f, a, b, hf, hab, rfl⟩ := he
  intro h
  have := congrArg ℓ h
  rw [hf, hf] at this
  exact hab.2.2.1.ne this

/-- Distinct elementary pieces have at most one common geometric point. -/
theorem piece_inter_subsingleton {ℓ : E →ₗ[ℝ] ℝ} {S : Finset ℝ} {e e' : E × E}
    (he : Piece ℓ S e) (he' : Piece ℓ S e') (hne : e ≠ e') :
    (segment ℝ e.1 e.2 ∩ segment ℝ e'.1 e'.2).Subsingleton := by
  obtain ⟨f, a, b, hf, hab, rfl⟩ := he
  obtain ⟨g, c, d, hg, hcd, rfl⟩ := he'
  rw [← image_segment, ← image_segment, segment_eq_Icc hab.2.2.1.le,
    segment_eq_Icc hcd.2.2.1.le]
  intro x hx y hy
  by_contra hxy
  obtain ⟨u, hu, rfl⟩ := hx.1
  obtain ⟨v, hv, hgv⟩ := hx.2
  obtain ⟨u', hu', rfl⟩ := hy.1
  obtain ⟨v', hv', hgv'⟩ := hy.2
  have huv : v = u := by
    have := congrArg ℓ hgv
    simpa only [hf, hg] using this
  have huv' : v' = u' := by
    have := congrArg ℓ hgv'
    simpa only [hf, hg] using this
  subst v
  subst v'
  have huu' : u ≠ u' := fun h => hxy (congrArg f h)
  obtain ⟨rfl, rfl⟩ := adjacent_eq_of_two_common hab hcd ⟨hu, hv⟩ ⟨hu', hv'⟩ huu'
  have hfg : f = g := affine_eq_of_two_values f g huu' hgv.symm hgv'.symm
  exact hne (by rw [hfg])

/-- The finite list of elementary pieces cut from one input segment. -/
def edgePieces (ℓ : E →ₗ[ℝ] ℝ) (S : Finset ℝ) (a b : E) : Finset (E × E) := by
  classical
  exact ((S.product S).filter fun p =>
    Adjacent S p.1 p.2 ∧ Icc p.1 p.2 ⊆ uIcc (ℓ a) (ℓ b)).image
      (fun p => (normalizedLine ℓ a b p.1, normalizedLine ℓ a b p.2))

theorem mem_edgePieces {ℓ : E →ₗ[ℝ] ℝ} {S : Finset ℝ} {a b : E} {e : E × E} :
    e ∈ edgePieces ℓ S a b ↔ ∃ s t,
      Adjacent S s t ∧ Icc s t ⊆ uIcc (ℓ a) (ℓ b) ∧
        e = (normalizedLine ℓ a b s, normalizedLine ℓ a b t) := by
  classical
  simp only [edgePieces, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨s, t⟩, ⟨_, hst, hsub⟩, he⟩
    exact ⟨s, t, hst, hsub, he.symm⟩
  · rintro ⟨s, t, hst, hsub, rfl⟩
    exact ⟨(s, t), ⟨Finset.mem_product.mpr ⟨hst.1, hst.2.1⟩, hst, hsub⟩, rfl⟩


theorem edgePieces_piece {ℓ : E →ₗ[ℝ] ℝ} {S : Finset ℝ} {a b : E} {e : E × E}
    (hab : ℓ a ≠ ℓ b) (he : e ∈ edgePieces ℓ S a b) : Piece ℓ S e := by
  obtain ⟨s, t, hst, _, rfl⟩ := mem_edgePieces.mp he
  exact ⟨normalizedLine ℓ a b, s, t, projection_normalizedLine ℓ a b hab, hst, rfl⟩

theorem edgePieces_trace {ℓ : E →ₗ[ℝ] ℝ} {S : Finset ℝ} {a b : E}
    (hab : ℓ a ≠ ℓ b) (ha : ℓ a ∈ S) (hb : ℓ b ∈ S) :
    (⋃ e ∈ edgePieces ℓ S a b, segment ℝ e.1 e.2) = segment ℝ a b := by
  rw [segment_eq_image_normalizedLine ℓ a b hab]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨s, t, hst, hsub, rfl⟩ := mem_edgePieces.mp he
    rw [← image_segment, segment_eq_Icc hst.2.2.1.le] at hx
    exact image_mono hsub hx
  · rintro x ⟨r, hr, rfl⟩
    have hmin : min (ℓ a) (ℓ b) ∈ S := by
      rcases le_total (ℓ a) (ℓ b) with h | h
      · simpa only [min_eq_left h] using ha
      · simpa only [min_eq_right h] using hb
    have hmax : max (ℓ a) (ℓ b) ∈ S := by
      rcases le_total (ℓ a) (ℓ b) with h | h
      · simpa only [max_eq_right h] using hb
      · simpa only [max_eq_left h] using ha
    obtain ⟨s, t, hst, hmins, htmax, hrst⟩ :=
      exists_adjacent_bracket S hmin hmax (min_lt_max.mpr hab) hr
    apply mem_iUnion₂.mpr
    refine ⟨(normalizedLine ℓ a b s, normalizedLine ℓ a b t),
      mem_edgePieces.mpr ⟨s, t, hst, ?_, rfl⟩, ?_⟩
    · exact Icc_subset_Icc hmins htmax
    · rw [← image_segment, segment_eq_Icc hst.2.2.1.le]
      exact mem_image_of_mem _ hrst

end Algebra

variable {E : Type*}

/-- A finite set of nondegenerate ordered endpoints, with repetitions removed. -/
def ofEdges (F : Finset (E × E)) (hF : ∀ e ∈ F, e.1 ≠ e.2) : PolygonalTrace E where
  edgeCount := F.card
  start i := (F.equivFin.symm i).val.1
  finish i := (F.equivFin.symm i).val.2
  nondegenerate i := hF _ (F.equivFin.symm i).property

theorem ofEdges_pair (F : Finset (E × E)) (hF : ∀ e ∈ F, e.1 ≠ e.2)
    (i : Fin (ofEdges F hF).edgeCount) :
    ((ofEdges F hF).start i, (ofEdges F hF).finish i) = (F.equivFin.symm i).val := rfl

theorem ofEdges_pair_mem (F : Finset (E × E)) (hF : ∀ e ∈ F, e.1 ≠ e.2)
    (i : Fin (ofEdges F hF).edgeCount) :
    ((ofEdges F hF).start i, (ofEdges F hF).finish i) ∈ F :=
  (F.equivFin.symm i).property

theorem ofEdges_pair_injective (F : Finset (E × E)) (hF : ∀ e ∈ F, e.1 ≠ e.2) :
    Function.Injective (fun i => ((ofEdges F hF).start i, (ofEdges F hF).finish i)) := by
  intro i j hij
  apply F.equivFin.symm.injective
  exact Subtype.ext hij

/-- The finite endpoint-pair set of a supplied presentation. -/
def presentationEdges (A : PolygonalTrace E) : Finset (E × E) := by
  classical
  exact Finset.univ.image (fun i => (A.start i, A.finish i))

theorem mem_presentationEdges {A : PolygonalTrace E} {e : E × E} :
    e ∈ presentationEdges A ↔ ∃ i, e = (A.start i, A.finish i) := by
  classical
  simp only [presentationEdges, Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun _ => eq_comm

theorem presentationEdges_nondegenerate (A : PolygonalTrace E) :
    ∀ e ∈ presentationEdges A, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨i, rfl⟩ := mem_presentationEdges.mp he
  exact A.nondegenerate i

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ofEdges_trace (F : Finset (E × E)) (hF : ∀ e ∈ F, e.1 ≠ e.2) :
    (ofEdges F hF).trace = ⋃ e ∈ F, segment ℝ e.1 e.2 := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨(F.equivFin.symm i).val, (F.equivFin.symm i).property, hi⟩
  · intro hx
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
    apply mem_iUnion.mpr
    refine ⟨F.equivFin ⟨e, he⟩, ?_⟩
    simpa only [ofEdges, Equiv.symm_apply_apply] using hx

theorem presentationEdges_trace (A : PolygonalTrace E) :
    (⋃ e ∈ presentationEdges A, segment ℝ e.1 e.2) = A.trace := by
  ext x
  simp only [mem_iUnion, mem_presentationEdges, PolygonalTrace.trace]
  constructor
  · rintro ⟨e, ⟨i, rfl⟩, hx⟩
    exact ⟨i, hx⟩
  · rintro ⟨i, hx⟩
    exact ⟨(A.start i, A.finish i), ⟨i, rfl⟩, hx⟩

/-- A finite family can be subdivided using the same cutting levels and the same
deduplication of elementary geometric segments. Every trace is preserved exactly.
The last clause also controls intersections between different members of the family. -/
theorem exists_common_refinement {ι : Type*} [Fintype ι]
    (A : ι → PolygonalTrace E) :
    ∃ B : ι → PolygonalTrace E,
      (∀ i, (B i).trace = (A i).trace) ∧
      (∀ i, Function.Injective (fun k => ((B i).start k, (B i).finish k))) ∧
      (∀ i j (k : Fin (B i).edgeCount) (l : Fin (B j).edgeCount),
        ((B i).start k, (B i).finish k) ≠ ((B j).start l, (B j).finish l) →
          (segment ℝ ((B i).start k) ((B i).finish k) ∩
            segment ℝ ((B j).start l) ((B j).finish l)).Subsingleton) := by
  classical
  let F := Finset.univ.biUnion (fun i => presentationEdges (A i))
  have hmem (i : ι) {e : E × E} (he : e ∈ presentationEdges (A i)) : e ∈ F :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩
  have hF : ∀ e ∈ F, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
    exact presentationEdges_nondegenerate (A i) e he
  obtain ⟨ℓ, hℓ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun e : F => e.val.2 - e.val.1)
    (fun e => sub_ne_zero.mpr (hF e.val e.property).symm)
  have hℓ' (e : E × E) (he : e ∈ F) : ℓ e.1 ≠ ℓ e.2 := by
    intro h
    apply hℓ ⟨e, he⟩
    simp only [map_sub, h, sub_self]
  let S := F.image (fun e => ℓ e.1) ∪ F.image (fun e => ℓ e.2)
  have hleft (e : E × E) (he : e ∈ F) : ℓ e.1 ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  have hright (e : E × E) (he : e ∈ F) : ℓ e.2 ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  let D (i : ι) := (presentationEdges (A i)).biUnion
    (fun e => edgePieces ℓ S e.1 e.2)
  have hpiece (i : ι) (d : E × E) (hd : d ∈ D i) : Piece ℓ S d := by
    obtain ⟨e, he, hd⟩ := Finset.mem_biUnion.mp hd
    exact edgePieces_piece (hℓ' e (hmem i he)) hd
  have hD (i : ι) : ∀ d ∈ D i, d.1 ≠ d.2 :=
    fun d hd => piece_nondegenerate (hpiece i d hd)
  refine ⟨fun i => ofEdges (D i) (hD i), ?_,
    fun i => ofEdges_pair_injective (D i) (hD i), ?_⟩
  · intro i
    rw [ofEdges_trace, ← presentationEdges_trace (A i)]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨d, hd, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨e, he, hd⟩ := Finset.mem_biUnion.mp hd
      apply mem_iUnion₂.mpr
      refine ⟨e, he, ?_⟩
      rw [← edgePieces_trace (hℓ' e (hmem i he))
        (hleft e (hmem i he)) (hright e (hmem i he))]
      exact mem_iUnion₂.mpr ⟨d, hd, hx⟩
    · intro x hx
      obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
      rw [← edgePieces_trace (hℓ' e (hmem i he))
        (hleft e (hmem i he)) (hright e (hmem i he))] at hx
      obtain ⟨d, hd, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨d, Finset.mem_biUnion.mpr ⟨e, he, hd⟩, hx⟩
  · intro i j k l hne
    exact piece_inter_subsingleton
      (hpiece i _ (ofEdges_pair_mem (D i) (hD i) k))
      (hpiece j _ (ofEdges_pair_mem (D j) (hD j) l)) hne

variable [MeasurableSpace E] [BorelSpace E]

/-- Exact common refinement, including the literal Hausdorff union-mass identity.
Taking the index type to be `Fin 3` preserves the network and its two marks in one
shared subdivision. No disjointness or refinement hypothesis is imposed on the input. -/
theorem exists_common_exact_refinement {ι : Type*} [Fintype ι]
    (A : ι → PolygonalTrace E) :
    ∃ B : ι → PolygonalTrace E,
      (∀ i, (B i).trace = (A i).trace) ∧
      (∀ i (k l : Fin (B i).edgeCount), k ≠ l →
        (segment ℝ ((B i).start k) ((B i).finish k) ∩
          segment ℝ ((B i).start l) ((B i).finish l)).Finite) ∧
      (∀ i (w : E → ℝ≥0∞), (A i).mass w =
        ∑ k, ∫⁻ x in segment ℝ ((B i).start k) ((B i).finish k),
          w x ∂(MeasureTheory.Measure.hausdorffMeasure 1)) ∧
      (∀ i j (k : Fin (B i).edgeCount) (l : Fin (B j).edgeCount),
        ((B i).start k, (B i).finish k) ≠ ((B j).start l, (B j).finish l) →
          (segment ℝ ((B i).start k) ((B i).finish k) ∩
            segment ℝ ((B j).start l) ((B j).finish l)).Subsingleton) := by
  obtain ⟨B, htrace, hinj, hcross⟩ := exists_common_refinement A
  have hinter (i) (k l : Fin (B i).edgeCount) (hkl : k ≠ l) :
      (segment ℝ ((B i).start k) ((B i).finish k) ∩
        segment ℝ ((B i).start l) ((B i).finish l)).Finite :=
    (hcross i i k l (fun h => hkl (hinj i h))).finite
  refine ⟨B, htrace, hinter, ?_, hcross⟩
  intro i w
  calc
    (A i).mass w = (B i).mass w := PolygonalTrace.mass_congr_trace (htrace i).symm w
    _ = _ := (B i).mass_eq_sum_of_finite_intersections w (hinter i)

end SegmentRefinement

namespace PolygonalTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every finite polygonal trace has an exact nondegenerate straight-edge refinement.
Its pairwise edge intersections are finite and its edge integrals count union mass
exactly, for every density. -/
theorem exists_exact_refinement (A : PolygonalTrace E) :
    ∃ B : PolygonalTrace E,
      B.trace = A.trace ∧
      (∀ i j, i ≠ j →
        (segment ℝ (B.start i) (B.finish i) ∩
          segment ℝ (B.start j) (B.finish j)).Finite) ∧
      (∀ w : E → ℝ≥0∞, A.mass w =
        ∑ i, ∫⁻ x in segment ℝ (B.start i) (B.finish i),
          w x ∂(MeasureTheory.Measure.hausdorffMeasure 1)) := by
  obtain ⟨B, htrace, hinter, hmass, _⟩ :=
    SegmentRefinement.exists_common_exact_refinement (fun _ : Unit => A)
  exact ⟨B (), htrace (), hinter (), hmass ()⟩

/-- The exact refinement formula written as the usual weighted line integrals. -/
theorem exists_exact_lineIntegral_refinement (A : PolygonalTrace E) :
    ∃ B : PolygonalTrace E,
      B.trace = A.trace ∧
      (∀ i j, i ≠ j →
        (segment ℝ (B.start i) (B.finish i) ∩
          segment ℝ (B.start j) (B.finish j)).Finite) ∧
      (∀ (w : E → ℝ≥0∞), Measurable w → A.mass w =
        ∑ i, (nndist (B.start i) (B.finish i) : ℝ≥0∞) *
          ∫⁻ t in Icc (0 : ℝ) 1, w (AffineMap.lineMap (B.start i) (B.finish i) t)) := by
  obtain ⟨B, htrace, hinter, hmass⟩ := A.exists_exact_refinement
  refine ⟨B, htrace, hinter, ?_⟩
  intro w hw
  rw [hmass w]
  apply Finset.sum_congr rfl
  intro i _
  exact lintegral_hausdorff_segment (B.start i) (B.finish i) hw

end PolygonalTrace
end PositiveQMetric
