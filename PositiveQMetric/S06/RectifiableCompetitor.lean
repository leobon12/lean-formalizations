import PositiveQMetric.S06.PolygonalInterpolation
import PositiveQMetric.S06.Objective

/-!
# Rectifiable presented competitors bound the literal infimum

SV-06.6, second assertion ("every rectifiable presented competitor as in SV-06.5 bounds
F above by its presented mass plus its two penalties"); Lemma 6.1, paper p. 26,
text lines 1386–1409, and definition (6.2), text lines 1363–1370.

The right side is the additive cost of the *supplied* presentation (overlaps counted
with multiplicity), never its Hausdorff union mass: XR-1 finding XR-F11. The proof applies
the polygonal approximation of SV-06.5 (`exists_polygonal_approximation`) and passes to the
limit in the objective, using that the approximating marks stay in the closed ambient region.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

namespace RectifiableMarkedPresentation

variable {d : ℕ} {T : NetworkGeometry d} {ι : Type*} [Fintype ι]

/-- The section penalty (6.1) of the `i`-th mark of a rectifiable presentation. -/
def penalty (A : RectifiableMarkedPresentation T ι) (Z : NetworkBarrier d) (i : Fin 2) : ℝ :=
  sectionPenalty (A.markTrace i) (T.coord i) Z.val (T.left i) (T.right i) (A.covers i)

/-- A rectifiable presentation has finite additive cost for every continuous density. -/
theorem cost_ne_top (A : RectifiableMarkedPresentation T ι) (w : NetworkDensity d) :
    A.cost w.val ≠ ⊤ := by
  obtain ⟨M, hM⟩ := T.ambient_bounded.isCompact_closure.bddAbove_image
    w.val.continuous.continuousOn
  unfold cost
  refine (ENNReal.sum_lt_top.mpr fun e _ => ?_).ne
  refine lt_of_le_of_lt (HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
    (M := M) fun s hs => hM (mem_image_of_mem _ (subset_closure (A.edge_subset e hs)))) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (A.rectifiable_edge e))

/-- **SV-06.6, rectifiable competitors.** For every positive continuous density, every
nonnegative continuous barrier pair, every positive normalization and every `λ ≥ 1`, the
literal infimum (6.2) is at most the presented additive cost plus the two penalty terms of the
presentation. -/
theorem networkF_le_cost_add_penalties (A : RectifiableMarkedPresentation T ι)
    (w : NetworkDensity d) (Z : Fin 2 → NetworkBarrier d) (C : Scale)
    (lam : NetworkPenaltyParameter) :
    networkF T w Z C lam ≤ (A.cost w.val).toReal +
      C.val * Real.exp (lam.val * A.penalty (Z 0) 0) +
      C.val * Real.exp (lam.val * A.penalty (Z 1) 1) := by
  obtain ⟨_, _, G, _, _, _, hmass, hpen⟩ := A.exists_polygonal_approximation
  have hcost := A.cost_ne_top w
  -- every approximant penalty is bounded by the supremum of `Z` on the closed ambient region
  have hbdd (i : Fin 2) : ∃ M, ∀ n, (G n).penalty (Z i) i ≤ M := by
    obtain ⟨M, hM⟩ := T.ambient_bounded.isCompact_closure.bddAbove_image
      (Z i).val.continuous.continuousOn
    refine ⟨M, fun n => ?_⟩
    apply sectionPenalty_le_bound (T.interval_pos i) ((G n).mark i).isCompact_trace
      (T.continuous_coord i) (Z i).val.continuous
    intro x hx
    exact hM (mem_image_of_mem _ (subset_closure
      (T.target_subset i ((G n).mark_subset_target i hx))))
  have hlam : 0 ≤ lam.val := zero_le_one.trans lam.property
  -- for every margin `δ > 0` the infimum is below the perturbed bound
  have hmargin : ∀ δ : ℝ, 0 < δ → networkF T w Z C lam ≤ ((A.cost w.val).toReal + δ) +
      C.val * Real.exp (lam.val * (A.penalty (Z 0) 0 + δ)) +
      C.val * Real.exp (lam.val * (A.penalty (Z 1) 1 + δ)) := by
    intro δ hδ
    have hm : limsup (fun n => (G n).graph.mass (fun x => ENNReal.ofReal (w.val x))) atTop <
        A.cost w.val + ENNReal.ofReal δ :=
      (hmass w.val w.val.continuous.continuousOn (fun x _ => w.property x)).trans_lt
        (ENNReal.lt_add_right hcost (by simpa using hδ))
    have hev_m := eventually_lt_of_limsup_lt hm
    have hev_p (i : Fin 2) : ∀ᶠ n in atTop, (G n).penalty (Z i) i < A.penalty (Z i) i + δ := by
      obtain ⟨M, hM⟩ := hbdd i
      have hl := hpen i (Z i).val (Z i).val.continuous.continuousOn (fun x _ => (Z i).property x)
      exact eventually_lt_of_limsup_lt (hl.trans_lt (lt_add_of_pos_right _ hδ))
        ⟨M, eventually_map.mpr (Eventually.of_forall hM)⟩
    obtain ⟨n, hn1, hn2, hn3⟩ := (hev_m.and ((hev_p 0).and (hev_p 1))).exists
    refine (networkF_le_objective T w Z C lam (G n)).trans ?_
    unfold MarkedPolygonalNetwork.objective
    have hmreal : ((G n).graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal ≤
        (A.cost w.val).toReal + δ := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hcost, ENNReal.ofReal_ne_top⟩)
        hn1.le
      rwa [ENNReal.toReal_add hcost ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at this
    have he (i : Fin 2) (h : (G n).penalty (Z i) i < A.penalty (Z i) i + δ) :
        C.val * Real.exp (lam.val * (G n).penalty (Z i) i) ≤
          C.val * Real.exp (lam.val * (A.penalty (Z i) i + δ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left h.le hlam)) C.property.le
    have h0 := he 0 hn2
    have h1 := he 1 hn3
    exact add_le_add (add_le_add hmreal h0) h1
  -- let the margin tend to zero
  let f : ℝ → ℝ := fun δ => ((A.cost w.val).toReal + δ) +
      C.val * Real.exp (lam.val * (A.penalty (Z 0) 0 + δ)) +
      C.val * Real.exp (lam.val * (A.penalty (Z 1) 1 + δ))
  have hf : Continuous f := by fun_prop
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt.tendsto
  have hle := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hmargin δ hδ)
  simpa [f] using hle

end RectifiableMarkedPresentation

end PositiveQMetric

#print axioms PositiveQMetric.RectifiableMarkedPresentation.cost_ne_top
#print axioms PositiveQMetric.RectifiableMarkedPresentation.networkF_le_cost_add_penalties
