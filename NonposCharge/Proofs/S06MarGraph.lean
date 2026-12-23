import NonposCharge.Proofs.S07LipLen
import PositiveQMetric.S03.DistanceLaws

/-!
# Proposition 7.7 (`prop:marktoinsert`), part 1: the distance of two points of a graph

`distance_le_graphLen`: if `x, y` are in `G ∈ 𝔊`, then `D_f(x,y;U) ≤ len_{f,Φ}(G)` for `G ⊆ U`. Induction on the number of segments: go in one segment to the
nearest point of the component of `y` in the union of the other ones.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S06Mar

variable {d : ℕ}

theorem graphLen_mono (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) {G G' : Set (Space d)} (h : G ⊆ G') : graphLen ξ a f G ≤ graphLen ξ a f G' :=
  lintegral_mono_set h

/-- The distance of the ends of a segment. -/
theorem distance_le_segment (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) {U : Set (Space d)} {p q : Space d} (h : segment ℝ p q ⊆ U) :
    weightedDistanceIn ξ f U p q ≤ graphLen ξ a f (segment ℝ p q) := by
  have he : ∀ t, HigherDimLFPP.segPath p q t = (AffineMap.lineMap p q t : Space d) := fun t => by
    rw [HigherDimLFPP.segPath, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  refine (fieldDistIn_le_lfppLen (HigherDimLFPP.isPcwC1Path_segPath p q) fun t ht => h ?_).trans ?_
  · rw [he, segment_eq_image_lineMap]; exact mem_image_of_mem _ ht
  rw [graphLen_segment]
  refine setLIntegral_mono' measurableSet_Icc fun t _ => ENNReal.ofReal_le_ofReal ?_
  rw [HigherDimLFPP.deriv_segPath, he, dist_comm, dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)) (norm_nonneg _)

/-- The union of the segments of `F`. -/
def segU (F : Finset (Space d × Space d)) : Set (Space d) := ⋃ e ∈ F, segment ℝ e.1 e.2

theorem mem_segU {F : Finset (Space d × Space d)} {x : Space d} : x ∈ segU F ↔ ∃ e ∈ F, x ∈ segment ℝ e.1 e.2 := by
  simp only [segU, mem_iUnion, exists_prop]

theorem isCompact_segU (F : Finset (Space d × Space d)) : IsCompact (segU F) := F.isCompact_biUnion fun _ _ => isCompact_segment' _ _

theorem segU_mono {F F' : Finset (Space d × Space d)} (h : F ⊆ F') : segU F ⊆ segU F' := biUnion_subset_biUnion_left h

/-- One segment from `x` to the nearest point of a compact set `K` in a segment `s`, and `K`: the lengths add up. -/
theorem exists_nearest (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) {s K : Set (Space d)} (hs : Convex ℝ s) (hsc : IsCompact s) (hK : IsCompact K)
    (hne : (K ∩ s).Nonempty) {x : Space d} (hx : x ∈ s) :
    ∃ x' ∈ K ∩ s, graphLen ξ a f (segment ℝ x x') + graphLen ξ a f K ≤ graphLen ξ a f (s ∪ K) := by
  obtain ⟨x', hx', hmin⟩ := (hK.inter hsc).exists_isMinOn hne (f := fun z => dist x z) (by fun_prop)
  have hsub : segment ℝ x x' ⊆ s := hs.segment_subset hx hx'.2
  refine ⟨x', hx', ?_⟩
  have hinter : segment ℝ x x' ∩ K ⊆ {x'} := fun z hz => by
    have h1 := dist_add_dist_of_mem_segment hz.1
    have h2 : dist x x' ≤ dist x z := hmin ⟨hz.2, hsub hz.1⟩
    exact dist_le_zero.1 (by linarith)
  have := Measure.nullSingletonClass_hausdorff (Space d) one_pos
  have hd : AEDisjoint (Measure.hausdorffMeasure 1 : Measure (Space d)) (segment ℝ x x') K :=
    measure_mono_null hinter (measure_singleton _)
  have h3 : graphLen ξ a f (segment ℝ x x' ∪ K) = graphLen ξ a f (segment ℝ x x') + graphLen ξ a f K := by
    rw [graphLen, Measure.restrict_union₀ hd hK.measurableSet.nullMeasurableSet, lintegral_add_measure]; rfl
  rw [← h3]
  exact graphLen_mono _ _ _ (union_subset_union_left _ hsub)

/-- The component of `y` in a finite union of segments is the union of some of them, and it meets a segment `s` which makes the union connected. -/
theorem exists_component (F : Finset (Space d × Space d)) {s : Set (Space d)} (hs : IsClosed s) (hsne : s.Nonempty)
    (hc : IsPreconnected (s ∪ segU F)) {y : Space d} (hy : y ∈ segU F) :
    ∃ F' ⊆ F, IsPreconnected (segU F') ∧ y ∈ segU F' ∧ (segU F' ∩ s).Nonempty := by
  classical
  set K := connectedComponentIn (segU F) y with hK
  have hmeet : ∀ e ∈ F, ∀ z ∈ segment ℝ e.1 e.2, z ∈ K → segment ℝ e.1 e.2 ⊆ K := fun e he z hz hzK => by
    rw [hK, connectedComponentIn_eq hzK]
    exact (convex_segment e.1 e.2).isPreconnected.subset_connectedComponentIn hz fun w hw => mem_segU.2 ⟨e, he, hw⟩
  set F' := F.filter fun e => segment ℝ e.1 e.2 ⊆ K with hF'
  have hKF : segU F' = K := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨e, he, hze⟩ := mem_segU.1 hz
      exact (Finset.mem_filter.1 he).2 hze
    · obtain ⟨e, he, hze⟩ := mem_segU.1 (connectedComponentIn_subset _ _ hz)
      exact mem_segU.2 ⟨e, Finset.mem_filter.2 ⟨he, hmeet e he z hze hz⟩, hze⟩
  have hyK : y ∈ K := mem_connectedComponentIn hy
  refine ⟨F', Finset.filter_subset _ _, hKF ▸ isPreconnected_connectedComponentIn, hKF ▸ hyK, ?_⟩
  obtain ⟨w, hw⟩ := hsne
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hc (segU F') (s ∪ segU (F \ F')) (isCompact_segU _).isClosed
    (hs.union (isCompact_segU _).isClosed) (by
      rintro z (hz | hz)
      · exact Or.inr (Or.inl hz)
      · obtain ⟨e, he, hze⟩ := mem_segU.1 hz
        by_cases h : e ∈ F'
        · exact Or.inl (mem_segU.2 ⟨e, h, hze⟩)
        · exact Or.inr (Or.inr (mem_segU.2 ⟨e, Finset.mem_sdiff.2 ⟨he, h⟩, hze⟩)))
    ⟨y, Or.inr hy, hKF ▸ hyK⟩ ⟨w, Or.inl hw, Or.inl hw⟩
  rcases hz2 with hz2 | hz2
  · exact ⟨z, hz1, hz2⟩
  · obtain ⟨e, he, hze⟩ := mem_segU.1 hz2
    obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
    exact absurd (Finset.mem_filter.2 ⟨he1, hmeet e he1 z hze (hKF ▸ hz1)⟩) he2

theorem distance_le_segU (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {U : Set (Space d)} (F : Finset (Space d × Space d)) :
    IsPreconnected (segU F) → segU F ⊆ U → ∀ x ∈ segU F, ∀ y ∈ segU F, weightedDistanceIn ξ f U x y ≤ graphLen ξ a f (segU F) := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
  intro hc hU x hx y hy
  obtain ⟨e, he, hxe⟩ := mem_segU.1 hx
  have heF : segment ℝ e.1 e.2 ⊆ segU F := fun z hz => mem_segU.2 ⟨e, he, hz⟩
  by_cases hye : y ∈ segment ℝ e.1 e.2
  · have h := (convex_segment (𝕜 := ℝ) e.1 e.2).segment_subset hxe hye
    exact (distance_le_segment ξ a f ((h.trans heF).trans hU)).trans (graphLen_mono _ _ _ (h.trans heF))
  have hun : segment ℝ e.1 e.2 ∪ segU (F.erase e) = segU F := by
    ext z
    simp only [mem_union, mem_segU, Finset.mem_erase]
    constructor
    · rintro (h | ⟨e', h, h'⟩)
      · exact ⟨e, he, h⟩
      · exact ⟨e', h.2, h'⟩
    · rintro ⟨e', h, h'⟩
      by_cases hee : e' = e
      · exact Or.inl (hee ▸ h')
      · exact Or.inr ⟨e', ⟨hee, h⟩, h'⟩
  have hy' : y ∈ segU (F.erase e) := by
    rw [← hun] at hy
    exact hy.resolve_left hye
  obtain ⟨F', hF', hc', hyF, hne⟩ := exists_component (F.erase e) (isCompact_segment' e.1 e.2).isClosed ⟨x, hxe⟩ (hun ▸ hc) hy'
  obtain ⟨x', hx', hlen⟩ := exists_nearest ξ a f (convex_segment e.1 e.2) (isCompact_segment' _ _) (isCompact_segU F') hne hxe
  have hFF : segU F' ⊆ segU F := segU_mono (hF'.trans (Finset.erase_subset _ _))
  have h1 := distance_le_segment ξ a f (((convex_segment (𝕜 := ℝ) e.1 e.2).segment_subset hxe hx'.2).trans (heF.trans hU))
  have h2 := ih F' (hF'.trans_ssubset (Finset.erase_ssubset he)) hc' (hFF.trans hU) x' hx'.1 y hyF
  exact ((weightedDistanceIn_triangle ξ hf U x x' y).trans (add_le_add h1 h2)).trans
    (hlen.trans (graphLen_mono _ _ _ (union_subset heF hFF)))

/-- The distance of two points of `G ∈ 𝔊` is at most `len_{f,Φ}(G)`. -/
theorem distance_le_graphLen (ξ : ℝ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {U G : Set (Space d)} (hG : G ∈ segGraphs d) (hU : G ⊆ U)
    {x y : Space d} (hx : x ∈ G) (hy : y ∈ G) : weightedDistanceIn ξ f U x y ≤ graphLen ξ a f G := by
  obtain ⟨hc, -, F, rfl⟩ := hG
  exact distance_le_segU ξ a hf F hc.isPreconnected hU x hx y hy

end NonposCharge.Proofs.S06Mar
