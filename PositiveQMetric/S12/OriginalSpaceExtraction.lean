import PositiveQMetric.S12.Inputs
import PositiveQMetric.S11.CompactPaths
import LQGMetric.Metric.InternalOps

/-!
# Compact path extraction on the original probability space

SV-12.18, Proposition 12.18, paper p. 50, text lines 2668–2681.
The compact extraction input is recovered from the original-space epigraph
limit itself. No convergence of the remaining enhanced coordinate array is
used. All path continuity and lengths use the shared metric carrier.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology unitInterval
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- Original-space epigraph convergence suffices for all fixed-compact
bounded-speed extraction statements. The smooth prelimit metrics control
the ambient topology; this is a property of LFPP, not of the singular limit. -/
theorem compactPathExtractionInput_of_epigraph {d : ℕ}
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hvaln : ∀ n, Continuous (Dn n).val)
    (hepi : EpigraphConvergenceInput Dn D.toExtMetric) :
    CompactPathExtractionInput Dn D.toExtMetric := by
  intro φ hφ K hK M Pn hPn hPK hlip
  let Cn : ℕ → C(I, Space d) := fun n =>
    ⟨fun t => Pn n t, ((hvaln (φ n)).comp_continuousOn (hPn n).2).domRestrict⟩
  have hspeed (n : ℕ) (s t : I) :
      Dn (φ n) (Cn n s, Cn n t) ≤ ENNReal.ofReal ((M : ℝ) * dist s t) := by
    have h := hlip n s.property t.property
    change Dn (φ n) (Pn n s, Pn n t) ≤ (M : ℝ≥0∞) * edist (s : ℝ) (t : ℝ) at h
    have heq : ENNReal.ofReal ((M : ℝ) * dist s t) =
        (M : ℝ≥0∞) * edist s t := by
      simpa only [edist_dist, ENNReal.ofReal_coe_nnreal] using
        (ENNReal.ofReal_mul (p := (M : ℝ)) (q := dist s t) M.property)
    exact h.trans_eq heq.symm
  obtain ⟨ψ, hψ, Q, hconv, hQK, hQdist⟩ := compact_prelimit_path_subsequence
    D (fun n => Dn (φ n)) (hepi.comp_strictMono hφ) hK Cn M
    (fun n t => hPK n t.property) hspeed
  have hQD : LipschitzWith M (fun t : I => D.toExtMetric.pt (Q t)) := by
    intro s t
    change D (Q s, Q t) ≤ (M : ℝ≥0∞) * edist s t
    have heq : ENNReal.ofReal ((M : ℝ) * dist s t) =
        (M : ℝ≥0∞) * edist s t := by
      simpa only [edist_dist, ENNReal.ofReal_coe_nnreal] using
        (ENNReal.ofReal_mul (p := (M : ℝ)) (q := dist s t) M.property)
    exact (hQdist s t).1.trans ((hQdist s t).2.trans_eq heq)
  let γ : Path (D.toExtMetric.pt (Q 0)) (D.toExtMetric.pt (Q 1)) :=
    ⟨⟨fun t => D.toExtMetric.pt (Q t), hQD.continuous⟩, rfl, rfl⟩
  let P : ℝ → Space d := D.toExtMetric.val ∘ γ.extend
  have hPeq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : P t = Q ⟨t, ht⟩ := by
    exact congrArg D.toExtMetric.val (γ.extend_apply ht)
  have hconv' : TendstoUniformlyOn (fun n => Pn (ψ n)) P atTop (Icc 0 1) := by
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    change TendstoUniformly (fun n (t : I) => Pn (ψ n) t) (fun t : I => P t) atTop
    have heq : (fun t : I => P t) = Q := funext fun t => hPeq t t.property
    rw [heq]
    exact hconv
  refine ⟨ψ, hψ, P, ⟨zero_le_one, γ.continuous_extend.continuousOn⟩,
    (fun t ht => hPeq t ht ▸ hQK ⟨t, ht⟩), hconv', ?_⟩
  exact length_le_liminf_of_epigraph D.toExtMetric (fun n => Dn (φ (ψ n)))
    (hepi.comp_strictMono (hφ.comp hψ)) (fun t ht => hconv'.tendsto_at ht)

end PositiveQMetric

#print axioms PositiveQMetric.compactPathExtractionInput_of_epigraph
