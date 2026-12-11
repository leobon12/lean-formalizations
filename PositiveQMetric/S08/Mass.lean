import PositiveQMetric.S06.NetworkMass
import Mathlib.Topology.Connected.Basic

/-!+# One common union mass

SV-08.1 and the finite-family mass calculation in SV-08.13;
paper (6.2), (8.2), text lines 1367–1374 and 1674–1690.
The mass is the literal restricted Hausdorff integral from §6.
Edge integrals are used only as upper bounds for the union mass.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Adjoining finitely many polygonal path traces charges the original core once. -/
theorem coreMass_union_traces_le {k : ℕ} (G : PolygonalTrace E)
    (P : Fin k → PolygonalTrace E) (w : E → ℝ≥0∞) :
    (∫⁻ x in G.trace ∪ ⋃ j, (P j).trace, w x ∂(Measure.hausdorffMeasure 1)) ≤
      G.mass w + ∑ j, (P j).mass w := by
  calc
    _ ≤ G.mass w + ∫⁻ x in ⋃ j, (P j).trace, w x ∂(Measure.hausdorffMeasure 1) :=
      lintegral_union_le w _ _
    _ ≤ G.mass w + ∑ j, (P j).mass w := by
      apply add_le_add le_rfl
      simpa only [PolygonalTrace.mass, tsum_fintype] using
        (lintegral_iUnion_le (μ := Measure.hausdorffMeasure 1) (fun j => (P j).trace) w)

/-- The source-facing edge-sum upper bound, without replacing Hausdorff union
mass by an edge count or by a diameter. Each edge may be a subdivided part of
one of the realized polygonal near-minimizers. -/
theorem coreMass_union_paths_le {k : ℕ} (G : PolygonalTrace E)
    (P : Fin k → PolygonalTrace E) (w : E → ℝ≥0∞) :
    (∫⁻ x in G.trace ∪ ⋃ j, (P j).trace, w x ∂(Measure.hausdorffMeasure 1)) ≤
      G.mass w + ∑ j, ∑ e : Fin (P j).edgeCount,
        ∫⁻ x in segment ℝ ((P j).start e) ((P j).finish e),
          w x ∂(Measure.hausdorffMeasure 1) :=
  (coreMass_union_traces_le G P w).trans
    (add_le_add le_rfl (Finset.sum_le_sum (fun j _ => (P j).mass_le_sum w)))

theorem isCompact_core_union_paths {k : ℕ} (G : PolygonalTrace E)
    (P : Fin k → PolygonalTrace E) : IsCompact (G.trace ∪ ⋃ j, (P j).trace) :=
  G.isCompact_trace.union (isCompact_iUnion (fun j => (P j).isCompact_trace))

/-- Attaching connected paths to the one connected core preserves connectedness,
including for an empty arm family. -/
theorem isConnected_core_union_paths {k : ℕ} (G : PolygonalTrace E)
    (P : Fin k → PolygonalTrace E) (hG : IsConnected G.trace)
    (hP : ∀ j, IsConnected (P j).trace)
    (hmeet : ∀ j, (G.trace ∩ (P j).trace).Nonempty) :
    IsConnected (G.trace ∪ ⋃ j, (P j).trace) := by
  classical
  have hfinite (S : Finset (Fin k)) :
      IsConnected (G.trace ∪ ⋃ j ∈ S, (P j).trace) := by
    induction S using Finset.induction_on with
    | empty => simpa using hG
    | @insert j S hj ih =>
      have hm : ((G.trace ∪ ⋃ i ∈ S, (P i).trace) ∩ (P j).trace).Nonempty := by
        obtain ⟨x, hxG, hxP⟩ := hmeet j
        exact ⟨x, Or.inl hxG, hxP⟩
      have hc := IsConnected.union hm ih (hP j)
      have heq : G.trace ∪ (⋃ i ∈ insert j S, (P i).trace) =
          (G.trace ∪ ⋃ i ∈ S, (P i).trace) ∪ (P j).trace := by
        ext x
        simp only [mem_union, mem_iUnion, Finset.mem_insert]
        aesop
      rw [heq]
      exact hc
  simpa using hfinite Finset.univ

/-- Once each attachment and the core have their own budgets, finite families
have exactly one core allowance, including the empty family. -/
theorem finiteFamily_coreMass_le {k : ℕ} (G : PolygonalTrace E)
    (P : Fin k → PolygonalTrace E) (w : E → ℝ≥0∞)
    (relative coreBudget : ℝ≥0∞) (oldLength : Fin k → ℝ≥0∞)
    (hcore : G.mass w ≤ coreBudget)
    (hattach : ∀ j, (P j).mass w ≤ relative * oldLength j) :
    (∫⁻ x in G.trace ∪ ⋃ j, (P j).trace, w x ∂(Measure.hausdorffMeasure 1)) ≤
      relative * ∑ j, oldLength j + coreBudget := by
  calc
    _ ≤ G.mass w + ∑ j, (P j).mass w := coreMass_union_traces_le G P w
    _ ≤ coreBudget + ∑ j, relative * oldLength j :=
      add_le_add hcore (Finset.sum_le_sum fun j _ => hattach j)
    _ = _ := by rw [← Finset.mul_sum, add_comm]

end PositiveQMetric

#print axioms PositiveQMetric.coreMass_union_paths_le
#print axioms PositiveQMetric.finiteFamily_coreMass_le
