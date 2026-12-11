import PositiveQMetric.S11.BoundaryEnvelope
import PositiveQMetric.Metric.Length
import HigherDimLQGMetric.Metric.ContMetric
import LQGMetric.Metric.SetDist
import LQGMetric.Metric.InternalOps

/-!
# Boundary distances and trimming

SV-11.5 and the prelimit comparison used in SV-11.7, paper §12.2,
text lines 2224–2230 and 2249–2257. The nesting inequality follows from
paths hitting the two outer frontiers; it is not monotonicity of boundary
sets. The set distance and path length are the existing library infima.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- Any two points on a metric-continuous path cost at most its total length. -/
theorem edist_path_apply_le_length {X : Type*} [PseudoEMetricSpace X]
    {x y : X} (P : Path x y) (s t : unitInterval) :
    edist (P s) (P t) ≤ pathLength P := by
  have h := eVariationOn.edist_le P.extend s.property t.property
  simpa only [Path.extend_extends', pathLength, curveLength] using h

/-- A path between disjoint open neighborhoods meets both frontiers. -/
theorem frontier_setEDist_le_pathLength {X : Type*} [PseudoEMetricSpace X]
    {V W : Set X} (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W)
    {x y : X} (hx : x ∈ V) (hy : y ∈ W) (P : Path x y) :
    setEDist (frontier V) (frontier W) ≤ pathLength P := by
  obtain ⟨s, hs⟩ := exists_mem_frontier_of_path hV P hx
    (fun hyV => Set.disjoint_left.mp hVW hyV hy)
  obtain ⟨t, ht⟩ := exists_mem_frontier_of_path hW P.symm hy
    (fun hxW => Set.disjoint_left.mp hVW hx hxW)
  exact (setEDist_le_edist hs ht).trans (edist_path_apply_le_length P s (unitInterval.symm t))

/-- First-exit comparison in a genuine length metric, with arbitrary accuracy. -/
theorem frontier_setEDist_le_edist {X : Type*} [PseudoEMetricSpace X]
    (hX : IsLengthSpace X) {V W : Set X}
    (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W)
    {x y : X} (hx : x ∈ V) (hy : y ∈ W) :
    setEDist (frontier V) (frontier W) ≤ edist x y := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨P, hP⟩ := hX x y ε (by exact_mod_cast hε)
  exact (frontier_setEDist_le_pathLength hV hW hVW hx hy P).trans
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hP)

/-- The exact nesting comparison used for the retained array in SV-11.5. -/
theorem frontier_setEDist_nested_le {X : Type*} [PseudoEMetricSpace X]
    (hX : IsLengthSpace X) {V W V' W' : Set X}
    (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W)
    (hV' : closure V' ⊆ V) (hW' : closure W' ⊆ W) :
    setEDist (frontier V) (frontier W) ≤ setEDist (frontier V') (frontier W') := by
  apply le_setEDist.mpr
  intro x hx y hy
  exact frontier_setEDist_le_edist hX hV hW hVW
    (hV' (frontier_subset_closure hx)) (hW' (frontier_subset_closure hy))

/-- The ambient-frontier infimum is precisely the metric-carrier set distance. -/
theorem contMetric_frontier_setEDist {d : ℕ} (D : HigherDimLQGMetric.ContMetric d)
    (V W : Set (HigherDimLFPP.Rd d)) :
    setEDist (D.pt '' frontier V) (D.pt '' frontier W) =
      ⨅ x ∈ frontier V, ⨅ y ∈ frontier W, ENNReal.ofReal (D.1 (x, y)) := by
  simp only [setEDist_eq_iInf, iInf_image, D.edist_pt]

/-- The prelimit first-exit inequality in the original Euclidean carrier. -/
theorem contMetric_boundary_le {d : ℕ} (D : HigherDimLQGMetric.ContMetric d)
    (hD : D.IsLength) {V W : Set (HigherDimLFPP.Rd d)}
    (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W)
    {x y : HigherDimLFPP.Rd d} (hx : x ∈ V) (hy : y ∈ W) :
    (⨅ u ∈ frontier V, ⨅ v ∈ frontier W, ENNReal.ofReal (D.1 (u, v))) ≤
      ENNReal.ofReal (D.1 (x, y)) := by
  rw [← contMetric_frontier_setEDist]
  rw [D.image_pt_frontier, D.image_pt_frontier]
  rw [← D.edist_pt x y]
  apply frontier_setEDist_le_edist hD (D.isOpen_image_pt hV) (D.isOpen_image_pt hW)
  · exact Set.disjoint_left.mpr fun z hzV hzW => by
      obtain ⟨v, hv, he⟩ := hzV
      obtain ⟨w, hw, he'⟩ := hzW
      have hvw : v = w := D.ptHomeomorph.injective (he.trans he'.symm)
      exact Set.disjoint_left.mp hVW (hvw ▸ hv) hw
  · exact ⟨x, hx, rfl⟩
  · exact ⟨y, hy, rfl⟩

/-- The path-boundary comparison proves (12.5) for every converging endpoint
sequence, before the envelope's triangle inequality is known. -/
theorem boundaryEnvelope_epiLower {d : ℕ}
    (Dn : ℕ → HigherDimLQGMetric.ContMetric d) (hDn : ∀ n, (Dn n).IsLength)
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (hboundary : ∀ V W : RationalCube d,
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 (b V W)))
    (z : ℕ → Space d × Space d) (p : Space d × Space d)
    (hz : Tendsto z atTop (𝓝 p)) :
    boundaryEnvelope b p.1 p.2 ≤
      liminf (fun n => ENNReal.ofReal ((Dn n).1 (z n))) atTop := by
  refine iSup_le fun V => iSup_le fun W => iSup_le fun hVW =>
    iSup_le fun hx => iSup_le fun hy => ?_
  have hev : ∀ᶠ n in atTop,
      (⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) ≤ ENNReal.ofReal ((Dn n).1 (z n)) := by
    filter_upwards [hz.fst_nhds.eventually (V.isOpen.mem_nhds hx),
      hz.snd_nhds.eventually (W.isOpen.mem_nhds hy)] with n hn hm
    exact contMetric_boundary_le (Dn n) (hDn n) V.isOpen W.isOpen hVW hn hm
  have h := Filter.liminf_le_liminf hev
  rw [(hboundary V W).liminf_eq] at h
  exact h

end PositiveQMetric

#print axioms PositiveQMetric.frontier_setEDist_nested_le
#print axioms PositiveQMetric.contMetric_boundary_le

#print axioms PositiveQMetric.boundaryEnvelope_epiLower
