import PositiveQMetric.S08.SmoothFallback
import PositiveQMetric.S08.CoreUnion

/-!
# SV-08.13 on the fallback branches: one lattice core for every finite arm family

Proposition 8.2 and (8.2), paper text lines 1674–1690 and 1720–1735 (PDF pp. 31–32). On the
branches `N < L` and terminal failure the core is the smooth fallback lattice of SV-08.9, fixed
before the arms. For any finite family of arms, each meeting the middle band at a point `p_j`, the
straight attachments of `smoothFallback_core` are adjoined to that one core. When `p_j` is already a
core point no segment is added. The resulting exact polygonal network is connected, contains the
core, meets every arm, and its mass is at most the core mass plus `∑_j` (segment cost), each segment
costing at most `M_w √d (K+½) h`; with the arm lower bound `w₀ e^{ξI}` and
`fallback_attachment_le` this is the relative bound `C 2^{-bL} len(P_j)` of (8.2).
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The segment presentation `p → v`, empty when `p = v`. -/
def segmentTrace (p v : E) : PolygonalTrace E := by
  classical
  exact if h : p = v then PolygonalTrace.s08Empty else PolygonalTrace.single p v h

theorem segmentTrace_trace_subset (p v : E) : (segmentTrace p v).trace ⊆ segment ℝ p v := by
  classical
  unfold segmentTrace
  split_ifs with h
  · simp
  · rw [PolygonalTrace.trace_single]

theorem segmentTrace_mass_le (p v : E) (w : E → ℝ≥0∞) :
    (segmentTrace p v).mass w ≤ ∫⁻ x in segment ℝ p v, w x ∂(Measure.hausdorffMeasure 1) := by
  unfold PolygonalTrace.mass
  exact lintegral_mono_set (segmentTrace_trace_subset p v)

/-- Adjoining the (possibly empty) segment presentations `p_j → v_j` to a connected core containing
every `v_j` keeps it connected, keeps the core, and meets every arm through `p_j`. -/
theorem segments_network {k : ℕ} (G : PolygonalTrace E) (p v : Fin k → E)
    (hG : IsConnected G.trace) (hv : ∀ j, v j ∈ G.trace) :
    let net := G.append (PolygonalTrace.unionFinset Finset.univ (fun j => segmentTrace (p j) (v j)))
    IsConnected net.trace ∧ G.trace ⊆ net.trace ∧ (∀ j, p j ∈ net.trace) := by
  classical
  intro net
  have htr : net.trace = G.trace ∪ ⋃ j, (segmentTrace (p j) (v j)).trace := by
    simp only [net, PolygonalTrace.trace_append, PolygonalTrace.trace_unionFinset,
      Finset.mem_univ, iUnion_true]
  have hseg : ∀ j, (segmentTrace (p j) (v j)).trace = ∅ ∨
      (segmentTrace (p j) (v j)).trace = segment ℝ (p j) (v j) := by
    intro j
    unfold segmentTrace
    split_ifs with h
    · left; simp
    · right; rw [PolygonalTrace.trace_single]
  -- every attached piece is a segment through a core point, or empty
  have hunion : G.trace ∪ ⋃ j, (segmentTrace (p j) (v j)).trace =
      G.trace ∪ ⋃ j, segment ℝ (p j) (v j) := by
    apply Subset.antisymm
    · apply union_subset_union_right
      exact iUnion_mono fun j => segmentTrace_trace_subset _ _
    · apply union_subset subset_union_left
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      rcases hseg j with h | h
      · -- `p j = v j`, so the segment is the core point `v j`
        have hpv : p j = v j := by
          by_contra hne
          have := h
          unfold segmentTrace at this
          rw [dif_neg hne, PolygonalTrace.trace_single] at this
          exact (this ▸ left_mem_segment ℝ (p j) (v j) : p j ∈ (∅ : Set E))
        rw [hpv, segment_same, mem_singleton_iff] at hj
        exact Or.inl (hj ▸ hv j)
      · exact Or.inr (mem_iUnion.mpr ⟨j, h ▸ hj⟩)
  rw [htr, hunion]
  refine ⟨?_, subset_union_left, fun j => Or.inr (mem_iUnion.mpr ⟨j, left_mem_segment ℝ _ _⟩)⟩
  exact isConnected_core_union_paths' G.trace (fun j => segment ℝ (p j) (v j)) hG
    (fun j => (convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩)
    (fun j => ⟨v j, hv j, right_mem_segment ℝ _ _⟩)
where
  isConnected_core_union_paths' {k : ℕ} (C : Set E) (S : Fin k → Set E) (hC : IsConnected C)
      (hS : ∀ j, IsConnected (S j)) (hm : ∀ j, (C ∩ S j).Nonempty) :
      IsConnected (C ∪ ⋃ j, S j) := by
    classical
    have hfin (T : Finset (Fin k)) : IsConnected (C ∪ ⋃ j ∈ T, S j) := by
      induction T using Finset.induction_on with
      | empty => simpa using hC
      | @insert j T hj ih =>
        have hm' : ((C ∪ ⋃ i ∈ T, S i) ∩ S j).Nonempty := by
          obtain ⟨x, hxC, hxS⟩ := hm j
          exact ⟨x, Or.inl hxC, hxS⟩
        have heq : C ∪ (⋃ i ∈ insert j T, S i) = (C ∪ ⋃ i ∈ T, S i) ∪ S j := by
          ext x
          simp only [mem_union, mem_iUnion, Finset.mem_insert]
          aesop
        rw [heq]
        exact IsConnected.union hm' ih (hS j)
    simpa using hfin Finset.univ

/-- **SV-08.13, fallback branch (deterministic).** With the hypotheses of `smoothFallback_core`
and arms `j` meeting the middle band at `p j`, one network contains the fixed lattice core, is
connected, meets every arm, and has mass at most
`2d(2R+1)^d h M_w + k · M_w √d (K+½) h`; the core is charged once. -/
theorem fallback_branch_network {d : ℕ} (hd : 2 ≤ d) (c : Space d) {h : ℝ} (hh : 0 < h)
    (lower upper anchor : Zd d) (inner : ℤ) (hinner : 1 ≤ inner)
    (hanchor : ∀ i, lower i ≤ anchor i ∧ anchor i ≤ upper i)
    (houter : ∀ i, inner ≤ |anchor i|) {z₀ : Zd d}
    (hz₀ : z₀ ∈ armAnnularGrid lower upper inner) (hne : z₀ ≠ anchor)
    (R : ℕ) (hR : ∀ i, -(R : ℤ) ≤ lower i ∧ upper i ≤ R) {K : ℝ} (hK : 0 ≤ K)
    (w : Space d → ℝ≥0∞) (Mw : ℝ≥0∞)
    (hwband : ∀ x : Space d, (∀ i, h * lower i ≤ x i - c i ∧ x i - c i ≤ h * upper i) →
      (∃ i, h * inner ≤ |x i - c i|) → w x ≤ Mw)
    (Mid : Set (Space d))
    (hMid : ∀ p ∈ Mid, (∀ i, (lower i : ℝ) - K ≤ (p i - c i) / h ∧ (p i - c i) / h ≤ upper i + K) ∧
      ∃ j, (inner : ℝ) + K + 1 / 2 ≤ |(p j - c j) / h|)
    (hwatt : ∀ p ∈ Mid, ∀ x ∈ cbox p ((K + 1 / 2) * h), w x ≤ Mw)
    {k : ℕ} (p : Fin k → Space d) (hp : ∀ j, p j ∈ Mid) :
    ∃ net : PolygonalTrace (Space d),
      IsConnected net.trace ∧ (fbLattice c hh lower upper inner).trace ⊆ net.trace ∧
      (∀ j, p j ∈ net.trace) ∧
      net.mass w ≤ ((2 * d * (2 * R + 1) ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal h * Mw +
        ∑ _j : Fin k, Mw * ENNReal.ofReal (Real.sqrt d * ((K + 1 / 2) * h)) := by
  obtain ⟨hconn, -, hmass, hatt⟩ := smoothFallback_core hd c hh lower upper anchor inner hinner
    hanchor houter hz₀ hne R hR hK w Mw hwband Mid hMid hwatt
  choose v hvG hvseg hvcost using fun j => hatt (p j) (hp j)
  set G := fbLattice c hh lower upper inner
  obtain ⟨hnc, hsub, hmeet⟩ := segments_network G p v hconn hvG
  refine ⟨_, hnc, hsub, hmeet, ?_⟩
  calc (G.append (PolygonalTrace.unionFinset Finset.univ
        (fun j => segmentTrace (p j) (v j)))).mass w
      ≤ G.mass w + (PolygonalTrace.unionFinset Finset.univ
        (fun j => segmentTrace (p j) (v j))).mass w := PolygonalTrace.mass_append_le _ _ w
    _ ≤ G.mass w + ∑ j, (segmentTrace (p j) (v j)).mass w :=
        add_le_add le_rfl (PolygonalTrace.mass_unionFinset_le _ _ w)
    _ ≤ _ := add_le_add hmass (Finset.sum_le_sum fun j _ =>
        (segmentTrace_mass_le _ _ w).trans (hvcost j))

end PositiveQMetric

#print axioms PositiveQMetric.fallback_branch_network
